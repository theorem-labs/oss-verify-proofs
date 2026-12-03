(*                             (       R4): the r2 model of op 10 (def_push). 11-15                            l.453-482
   (op_def_push: want_def; zget; NULL / scratch tests; stage SC_IN K_RAW; dsl_bounded SC_OUT; dsl_choice 7; hd_get; the
   patch-14x refusal `if dslp_deflate_bad gzh ds in_n out_cap flush then refuse` (l.468); deflate_gm; hstore with
   hn | DEF_USED; the push note; report; note_counters; note_msg; keep K_ZBUF produced; OK / LIBERR).
   r2 = api-driver.dsl.c fa6ddf48 l.1101-1135 (OP_DEF_PUSH): want_def(V, &hn); s == NULL || sc_in == NULL || sc_out == NULL
   -> DSL_SKIP; in_n = stage_bytes(V, sc_in, SC_IN, K_RAW); out_cap = (uInt)dsl_bounded(V, SC_OUT); flush = dsl_choice(V, 7);
   the four cursors; rc = deflate(s, flushes[flush]); dsl_hset(V, K_DEF, s, s, hn | DEF_USED); produced = out_cap -
   s->avail_out; dsl_note(V, "def_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu\n", WB_OF(hn), flushes[flush], in_n,
   out_cap, rc, s->avail_in); dsl_report(V, "def_push", rc, sc_out, produced); note_counters(V, s); note_msg(V, s);
   keep(V, K_ZBUF, sc_out, produced); the cursors cleared; return (rc == Z_OK || rc == Z_STREAM_END || rc == Z_BUF_ERROR)
   ? (rc == Z_BUF_ERROR ? DSL_LIBERR : DSL_OK) : DSL_LIBERR (= OK exactly for Z_OK / Z_STREAM_END, as the 11-15 op).
   THE ONE CHANGE: r2 dsl.c has NO patch-14x check (no dslp_deflate_bad, no refusal) between dsl_choice and deflate, in
   either pin (plain target_run+0x2410 .. +0x2418, UBSan target_run+0x1558 .. +0x156c go straight to jal deflate). So
   op_def_push_r2 = the 11-15 text with line 468's guard and its refuse leg removed; every other line word for word.
   (The 11-15 ORIGINAL-image proofs showed the guard false at every represented stream through SREP_DEF_RDI_P /
   ZdNoGuardU.rdi_deflate_bad_false; with the guard gone that premise is not needed.)
   BudKeepB / BlkKeepOps (   ): op_def_push_r2 is op_def_push minus a refusal leg, so the 11-15 kb_op10 / kk_op10 argument
   carries over leg for leg (the refusal leg was the only extra case).
   Written over the Section variables of ZArmsGen.ArmsGen, so the owner of the r2 model (         ,    ) can paste the body
   into Section ArmsGen as op_def_push or keep this name. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op10_r2 (   ). *)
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

Section Op10R2.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation report := (zreport (ptr:=ptr) get_so set_so).
  #[local] Abbreviation zget := (@tget St ptr zt zobj).
  #[local] Abbreviation stage := (stageD (St:=St) (ptr:=ptr)).
  #[local] Abbreviation keep := (keepD dmalloc dfree).
  #[local] Abbreviation want_def := (ZArmsGen.want_def dmalloc dfree get_so set_so).
  #[local] Abbreviation note_counters := (ZArmsGen.note_counters get_so set_so).
  #[local] Abbreviation note_msg := (ZArmsGen.note_msg get_so set_so).

  (** OP_DEF_PUSH 10 (r2 fa6ddf48): ZArmsGen.op_def_push without the patch-14x guard (dsl.c has no such check). *)
  Definition op_def_push_r2 : ZMD Z :=
    w <- want_def ;;
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP
        else
          inb <- stage SC_IN K_RAW ;;
          oc <- dsl_bounded Lz SC_OUT ;;
          fl <- dsl_choice 7 ;;
          let in_n := zlength inb in
          let out_cap := Z.of_N oc in
          let flush := def_flushes fl in
          gzh <- ZArmsGen.hd_get (ds_gzhead ds) ;;
          let '(ds', zr) := deflate_gm gzh ds (mkZCall inb out_cap z) flush in
          let hn' := Z.lor hn DEF_USED in
          let produced := zr_output zr in
          let left := in_n - zr_consumed zr in
          let rc := zr_rc zr in
          ZArmsGen.hstore slot K_DEF (ZO_def (zr_strm zr) ds') hn' ;;;
          note (s"def_push wb=" ++ sdecZ (WB_OF hn) ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ in_n
                ++ s" cap=" ++ udecZ out_cap ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ nl) ;;;
          report (s"def_push") rc produced ;;;
          note_counters (zr_strm zr) ;;;
          note_msg (zr_strm zr) ;;;
          keep K_ZBUF produced ;;;
          ret ((if ((rc =? Z_OK) || (rc =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR))
    end.
End Op10R2.
