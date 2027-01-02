(*                            (       R4): the r2 model of op 13 (def_reset). 11-15                            l.522-540
   (op_def_reset: want_def; full = dsl_flag; NULL check; patch-17x refusal when full = 0; deflateReset | deflateResetKeep;
   on Z_OK clear DEF_USED; note "def_reset full=%d rc=%d adler=%08lx\n"). r2 = api-driver.dsl.c fa6ddf48 l.1176-1192
   (OP_DEF_RESET: "deflateResetKeep ... is not called"): want_def(V, &hn); s == NULL -> DSL_SKIP; rc = deflateReset(s);
   rc == Z_OK -> dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED) (api-driver.dsl.h l.1127-1137: the slot holding s gets n);
   dsl_note(V, "def_reset rc=%d adler=%08lx\n", rc, s->adler); return rc == Z_OK ? DSL_OK : DSL_LIBERR. want_def is
   api-driver.dsl.c l.643-676, unchanged from the 11-15 model ZArmsGen.want_def (l.130-161).
   The r2 op = the 11-15 text with the flag read, the refusal and the keep branch removed, and the r2 note text. The slot
   is re-filed with the reset stream at every rc (the library state changed in place; hstore as in the 11-15 op), with
   n cleared of DEF_USED on Z_OK only (the dsl_hset), as the 11-15 op does.
   Plain pin (symbol + offset): want_def call at target_run+0xcfc; NULL test at target_run+0xd00 (-> target_run+0x1758,
   s11 = 2); deflateReset call at target_run+0xd08; rc test at target_run+0xd10; the inlined dsl_hset (rc = Z_OK only) at
   target_run+0xd18 .. +0xd4c and target_run+0x2e84; dsl_note at target_run+0x2e88 .. +0x2e9c; to the accounting tail
   target_run+0x3acc.
   Written in the 11-15 op's style, over the Section variables of ZArmsGen.ArmsGen, so the owner of the r2 model
   (ZArmsGen.z_stepD_allP) can paste the body into Section ArmsGen as op_def_reset (or keep this name). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Trees DeflateLz Deflate
     DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.
Import -(notations) ZIface DeflateState Trees DeflateLz Deflate DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc
     DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST: its names win (it exports ZArmsD) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

Section Op13R2.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation want_def := (ZArmsGen.want_def dmalloc dfree get_so set_so).

  (** OP_DEF_RESET 13 (r2 fa6ddf48): want_def; NULL check; deflateReset; on Z_OK clear DEF_USED; note with strm->adler. *)
  Definition op_def_reset_r2 : ZMD Z :=
    w <- want_def ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        let '(ds', zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
        let rc := zr_rc zr in
        let z' := zr_strm zr in
        let hn' := if rc =? Z_OK then Z.land hn (Z.lnot DEF_USED) else hn in
        ZArmsGen.hstore slot K_DEF (ZO_def z' ds') hn' ;;;
        note (s"def_reset rc=" ++ sdecZ rc ++ s" adler=" ++ hex8 (zs_adler z') ++ nl) ;;;
        ret (rc_okZ rc)
    end.
End Op13R2.

(** THE instance (the arguments of ZArmsGen.z_stepD_allP) *)
Definition op_def_reset_r2P : MD PState bptr zt zobj Z := op_def_reset_r2 raw_malloc raw_free ps_so set_so_ps.
