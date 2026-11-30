// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Step 7 (part 1): stale and empty `--prebuilt-dir` manifest checks.

use super::*;

/// Verifies that a mismatched `--prebuilt-dir` inspector fails closed and
/// an empty `--prebuilt-dir` manifest defers to the shared cache.
pub(super) fn check_stale_and_empty_prebuilt(
    staged: &anneal_testkit::StagedWorkspace,
    proof_dir: &Path,
    manifest_path: &Path,
    plan_path: &Path,
    populated_cache: &Path,
    cache_dir: &Path,
) {
    // 7. An explicit `--prebuilt-dir` must match the run. A bundle whose
    //    `TrustedBoundary` inspector entry was built from other inputs fails
    //    verification instead of recompiling the inspector, while a bundle
    //    that lists nothing defers to the shared cache, which stays unchanged.
    let bundle = staged.root_dir().join("prebuilt");
    fs::create_dir_all(&bundle).unwrap();
    let zeros = "0".repeat(64);
    let stale_manifest = json!({
        "schema_version": 2,
        "entries": [{
            "kind": "inspector",
            "module": "TrustedBoundary",
            "lean_sha256": zeros,
            "sysroot_manifest_sha256": zeros,
            "source_sha256": zeros,
            "is_module": false,
            "flags": [],
            "imports": [],
            "parts": [{ "suffix": "olean", "path": "TrustedBoundary.olean", "sha256": zeros }]
        }]
    });
    let prebuilt_inv = || {
        with_host_cargo_env(
            staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                manifest_path.as_os_str(),
                OsStr::new("--proof-dir"),
                proof_dir.as_os_str(),
                OsStr::new("--shard-min-bodies"),
                OsStr::new("2"),
                OsStr::new("--shard-max-bodies"),
                OsStr::new("2"),
                OsStr::new("--verify-shard-plan"),
                plan_path.as_os_str(),
                OsStr::new("--olean-cache-dir"),
                populated_cache.as_os_str(),
                OsStr::new("--prebuilt-dir"),
                bundle.as_os_str(),
            ]),
        )
    };
    fs::write(bundle.join("manifest.json"), serde_json::to_vec(&stale_manifest).unwrap()).unwrap();
    let stale_run = run_verify_inv(staged, &prebuilt_inv());
    expect_failed(&stale_run, 2, "tool_failed", Some("audit"), "built from different inputs");
    fs::write(bundle.join("manifest.json"), br#"{"schema_version":2,"entries":[]}"#).unwrap();
    let empty_bundle_run = run_verify_inv(staged, &prebuilt_inv());
    expect_verified(&empty_bundle_run, "crate_verified", true);
    // On runners whose Lean toolchain ships `share/anneal/prebuilt`, steps 1-6
    // read bundled modules from that toolchain bundle rather than populating
    // `cache_dir`; `empty_bundle_run` above replaces it and warms `cache_dir`,
    // so a repeat run with the empty bundle must leave `cache_dir` untouched.
    let mut cache_after_empty = BTreeMap::new();
    collect_oleans(cache_dir, &mut cache_after_empty);
    assert!(!cache_after_empty.is_empty(), "empty bundle run must populate the shared cache");
    let empty_bundle_rerun = run_verify_inv(staged, &prebuilt_inv());
    expect_verified(&empty_bundle_rerun, "crate_verified", true);
    let mut cache_prebuilt = BTreeMap::new();
    collect_oleans(cache_dir, &mut cache_prebuilt);
    assert_eq!(
        cache_prebuilt, cache_after_empty,
        "an empty bundle must defer to the shared cache on repeat runs"
    );
}
fn setup_mini_pkg(w: &Path) -> (PathBuf, PathBuf) {
    let (cr, pd) = (w.join("crate"), w.join("proof"));
    fs::create_dir_all(cr.join("src")).and_then(|()| fs::create_dir_all(&pd)).unwrap();
    fs::write(
        cr.join("Cargo.toml"),
        "[package]\nname = \"p\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(cr.join("src/lib.rs"), "pub fn f() -> u64 { 0 }\n").unwrap();
    let sp = "@[expose] public section\nnamespace Spec\nopen Trusted.MirAst Trusted.MirSemantics\ndef specs : Specs where\n  safety := fun _ _ => True\n  property := fun _ => True\nend Spec\nend";
    let pr = "namespace Proof\nopen Trusted.MirAst Trusted.MirSemantics Anneal.MirWp\nprivate theorem wf (h : execProg (entryProgForBody Captured.program 0) 2 { args := [] } (fun _ => True)) : WellFormed (entryProgForBody Captured.program 0) { args := [] } := (wellFormed_and_spec_of_wp _ _ 2 _ (wpProg_of_execProg h)).1.1\npublic theorem verify : Expected.claim := by\n  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, True.intro⟩\n  intro id body found\n  match id with\n  | 0 => have h := Option.some.inj found; subst body; refine ⟨found, rfl, fun a v _ => ?_⟩; cases a with | nil => exact wf trivial | cons _ _ => cases v\n  | _ + 1 => cases found\nend Proof";
    fs::write(pd.join("Spec.lean"), lean_module_source("public import Trusted.MirSemantics", sp))
        .unwrap();
    fs::write(
        pd.join("Proof.lean"),
        lean_module_source("public import Expected\nimport Anneal.MirWp", pr),
    )
    .unwrap();
    (cr.join("Cargo.toml"), pd)
}

fn pbi(
    st: &anneal_testkit::StagedWorkspace,
    m: &Path,
    pd: &Path,
    c: &Path,
    pb: Option<&Path>,
) -> Invocation {
    let a = [
        OsStr::new("--manifest-path"),
        m.as_os_str(),
        OsStr::new("--proof-dir"),
        pd.as_os_str(),
        OsStr::new("--olean-cache-dir"),
        c.as_os_str(),
    ];
    let mut inv = verify_invocation(&a);
    if let Some(d) = pb {
        inv = inv.arg("--prebuilt-dir").arg(d);
    }
    with_host_cargo_env(st, inv)
}

#[test]
fn rejects_invalid_prebuilt_dir_roots_and_manifest_headers() {
    let st = new_workspace("anneal-pb-root-").stage().unwrap();
    let (m, pd) = setup_mini_pkg(st.work_dir());
    let (r, cache) = (st.root_dir(), st.root_dir().join("cache"));
    let run_pb = |pb: &Path, ph: &str, msg: &str| {
        let out = run_verify_inv(&st, &pbi(&st, &m, &pd, &cache, Some(pb)));
        expect_failed(&out, 2, "tool_failed", Some(ph), msg);
    };
    let mk = |d: PathBuf, body: Option<&[u8]>| -> PathBuf {
        fs::create_dir_all(&d).unwrap();
        if let Some(b) = body {
            fs::write(d.join("manifest.json"), b).unwrap();
        }
        d
    };
    let empty_m: &[u8] = br#"{"schema_version":2,"entries":[]}"#;
    run_pb(&r.join("missing"), "olean-cache", "does not exist");
    fs::write(r.join("f"), b"x").unwrap();
    run_pb(&r.join("f"), "olean-cache", "not a directory");
    let real = mk(r.join("real"), Some(empty_m));
    std::os::unix::fs::symlink(&real, r.join("sym")).unwrap();
    run_pb(&r.join("sym"), "olean-cache", "must not be a symlink");
    run_pb(
        &mk(st.work_dir().join("crate/pb"), Some(empty_m)),
        "olean-cache",
        "outside any checkout",
    );
    run_pb(&mk(r.join("empty"), None), "olean-cache", "does not exist");
    let sm = mk(r.join("sm"), None);
    std::os::unix::fs::symlink(real.join("manifest.json"), sm.join("manifest.json")).unwrap();
    run_pb(&sm, "olean-cache", "not a regular file");
    let bad = mk(r.join("bad"), None);
    for (body, msg) in [
        (&b"{bad"[..], "invalid prebuilt olean manifest"),
        (br#"{"schema_version":1,"entries":[]}"#, "schema_version 1"),
        (br#"{"schema_version":2,"entries":[123]}"#, "invalid prebuilt olean manifest"),
    ] {
        fs::write(bad.join("manifest.json"), body).unwrap();
        run_pb(&bad, "audit", msg);
    }
}

struct PbCtx(anneal_testkit::StagedWorkspace, PathBuf, PathBuf, PathBuf, PathBuf);

impl PbCtx {
    fn warm(prefix: &str) -> (Self, Value) {
        let st = new_workspace(prefix).stage().unwrap();
        let (m, pd) = setup_mini_pkg(st.work_dir());
        let (warm, pb) = (st.root_dir().join("warm"), st.root_dir().join("pb"));
        let out = run_verify_inv(&st, &pbi(&st, &m, &pd, &warm, None));
        expect_verified(&out, "crate_verified", true);
        fs::create_dir_all(&pb).unwrap();
        let e = fs::read_dir(warm.join("v2"))
            .unwrap()
            .flatten()
            .find_map(|d| {
                let raw = fs::read(d.path().join("metadata.json")).ok()?;
                let meta: Value = serde_json::from_slice(&raw).ok()?;
                (meta["input"]["kind"] == "inspector").then(|| {
                    for pt in meta["parts"].as_array().unwrap() {
                        let rel = pt["path"].as_str().unwrap();
                        fs::copy(d.path().join(rel), pb.join(rel)).unwrap();
                    }
                    let mut e = meta["input"].as_object().unwrap().clone();
                    e.insert("parts".into(), meta["parts"].clone());
                    Value::Object(e)
                })
            })
            .unwrap();
        (Self(st, m, pd, warm, pb), e)
    }

    fn chk(&self, entry: &Value, msg: &str) {
        let body = serde_json::to_vec(&json!({"schema_version": 2, "entries": [entry]})).unwrap();
        fs::write(self.4.join("manifest.json"), body).unwrap();
        let out = run_verify_inv(&self.0, &pbi(&self.0, &self.1, &self.2, &self.3, Some(&self.4)));
        expect_failed(&out, 2, "tool_failed", Some("audit"), msg);
    }
}

#[test]
fn rejects_tampered_prebuilt_entry_inputs() {
    let (ctx, orig) = PbCtx::warm("anneal-pb-in-");
    let zeros = "0".repeat(64);
    for field in ["lean_sha256", "sysroot_manifest_sha256", "source_sha256"] {
        let mut e = orig.clone();
        e[field] = json!(zeros);
        ctx.chk(&e, "different inputs");
    }
    let mut e = orig.clone();
    e["is_module"] = json!(!orig["is_module"].as_bool().unwrap());
    ctx.chk(&e, "different inputs");
    let mut e = orig.clone();
    e["flags"].as_array_mut().unwrap().push(json!("--extra"));
    ctx.chk(&e, "different inputs");
    let mut e = orig.clone();
    e["imports"].as_array_mut().unwrap().push(json!({"module":"X","is_exported":true,"import_all":false,"is_meta":false,"part_sha256s":[],"transitive_sha256":zeros}));
    ctx.chk(&e, "different inputs");
}

#[test]
fn rejects_tampered_prebuilt_part_artifacts() {
    let (ctx, orig) = PbCtx::warm("anneal-pb-part-");
    let rel = orig["parts"][0]["path"].as_str().unwrap();
    let mut e = orig.clone();
    e["parts"] = json!([]);
    ctx.chk(&e, "missing primary olean part");
    let mut e = orig.clone();
    let p0 = orig["parts"][0]["sha256"].clone();
    e["parts"]
        .as_array_mut()
        .unwrap()
        .push(json!({"suffix": "olean.bad", "path": rel, "sha256": p0}));
    ctx.chk(&e, "unsupported cached olean suffix");
    for (k, v, msg) in [
        ("sha256", "badhex", "invalid cached SHA-256"),
        ("path", "../escape.olean", "invalid relative cache part path"),
        ("path", "/abs/x.olean", "invalid relative cache part path"),
    ] {
        let mut e = orig.clone();
        e["parts"][0][k] = json!(v);
        ctx.chk(&e, msg);
    }
    std::os::unix::fs::symlink(ctx.4.join(rel), ctx.4.join("sym.olean")).unwrap();
    let mut e = orig.clone();
    e["parts"][0]["path"] = json!("sym.olean");
    ctx.chk(&e, "refusing symlink");
    fs::remove_file(ctx.4.join(rel)).unwrap();
    fs::write(ctx.4.join(rel), b"tampered-bytes").unwrap();
    ctx.chk(&orig, "SHA-256 mismatch");
    let mut e = orig.clone();
    e["parts"][0]["sha256"] = json!(anneal_testkit::sha256_hex(b"tampered-bytes"));
    ctx.chk(&e, "expected v2 magic");
}
