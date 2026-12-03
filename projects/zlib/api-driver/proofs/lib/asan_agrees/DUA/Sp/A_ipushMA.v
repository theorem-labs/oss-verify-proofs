(*         (ASan arm 20 [inf_push], r0           ): arm 20's model on ASan (ZArmsGen.op_inf_push at zlib_targetDA's
   instance: PStateA, the ASan allocator model amallocD RESV, afreeD, the stdout lens psa_so) in named pieces, as
   A_hdrMA for arm 18: want_inf ;; zget ;; the scratch test ;; [p20A_bodyM] (the stage, the bounded cap, the flush
   choice, then [p20A_callM]: hd_get and inflate through zliftD, then [p20A_postM]: hd_put_sync, hstore, the note, the
   report, the counters, the message, the ihdr report, keep, the result). [op_inf_pushA_split] is the definitional
   unfolding (reflexivity), so the pieces are ZArmsGen's text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader
     InflateHead.
Import -(notations) ZIface DeflateState InflateState InflateApi2 GzHeader InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD ZHooksD ZArmsD ZArmsGen.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ZMDA := (MD PStateA aptrA zt zobj).

Section P20MA.
  Context {rcA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

  (** after inflate: the record back, the slot re-filed, the note, the report, the counters, the message, the ihdr
      report, keep, the result *)
  Definition p20A_postM (slot : N) (hn : Z) (st : inflate_state) (in_n out_cap flush : Z)
      (r : (inflate_state * ZRet) * gz_header) : ZMDA Z :=
    let '((st', zr), hd') := r in
    ZArmsGen.hd_put_sync (St:=PStateA) (ptr:=aptrA) (is_head st) hd' ;;;
    let produced := zr_output zr in
    let left := in_n - zr_consumed zr in
    let rc := zr_rc zr in
    ZArmsGen.hstore (St:=PStateA) (ptr:=aptrA) slot K_INF (ZO_inf (zr_strm zr) st') hn ;;;
    znote (ptr:=aptrA) psa_so set_so_psa
      (s"inf_push wb=" ++ sdecZ (WB_OF hn) ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ in_n
       ++ s" cap=" ++ udecZ out_cap ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ nl) ;;;
    zreport (ptr:=aptrA) psa_so set_so_psa (s"inf_push") rc produced ;;;
    ZArmsGen.note_counters (ptr:=aptrA) psa_so set_so_psa (zr_strm zr) ;;;
    ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa (zr_strm zr) ;;;
    ZArmsGen.report_ihdr (ptr:=aptrA) psa_so set_so_psa (s"hdr") ;;;
    keepD (amallocD RESV) afreeD K_RAW produced ;;;
    ret ((if ((rc =? Z_OK) || (rc =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR)).

  (** r1: after the re-file (the record back, the slot stored): the note, the report, the counters, the message, the
      ihdr report, keep, the result *)
  Definition p20A_tailM (hn : Z) (st : inflate_state) (in_n out_cap flush : Z) (zr : ZRet) : ZMDA Z :=
    let produced := zr_output zr in
    let left := in_n - zr_consumed zr in
    let rc := zr_rc zr in
    znote (ptr:=aptrA) psa_so set_so_psa
      (s"inf_push wb=" ++ sdecZ (WB_OF hn) ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ in_n
       ++ s" cap=" ++ udecZ out_cap ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ nl) ;;;
    zreport (ptr:=aptrA) psa_so set_so_psa (s"inf_push") rc produced ;;;
    ZArmsGen.note_counters (ptr:=aptrA) psa_so set_so_psa (zr_strm zr) ;;;
    ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa (zr_strm zr) ;;;
    ZArmsGen.report_ihdr (ptr:=aptrA) psa_so set_so_psa (s"hdr") ;;;
    keepD (amallocD RESV) afreeD K_RAW produced ;;;
    ret ((if ((rc =? Z_OK) || (rc =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR)).

  Lemma p20A_postM_split : forall slot hn st in_n out_cap flush st' zr hd',
    p20A_postM slot hn st in_n out_cap flush ((st', zr), hd') =
    (ZArmsGen.hd_put_sync (St:=PStateA) (ptr:=aptrA) (is_head st) hd' ;;;
     ZArmsGen.hstore (St:=PStateA) (ptr:=aptrA) slot K_INF (ZO_inf (zr_strm zr) st') hn ;;;
     p20A_tailM hn st in_n out_cap flush zr).
  Proof. intros. unfold p20A_postM, p20A_tailM. reflexivity. Qed.

  (** the call: the record the state's head id names, inflate through the zalloc hook *)
  Definition p20A_callM (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (inb : list Z) (oc fl : N) : ZMDA Z :=
    let in_n := zlength inb in
    let out_cap := Z.of_N oc in
    let flush := inf_flushes fl in
    hd <- ZArmsGen.hd_get (St:=PStateA) (ptr:=aptrA) (is_head st) ;;
    r <- ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD req_fa G0
           (fun hk => inflate_hm ivar_16 hk st (mkZCall inb out_cap z) flush hd) ;;
    p20A_postM slot hn st in_n out_cap flush r.

  (** the body after the scratch test: the stage, the bounded cap, the flush choice *)
  Definition p20A_bodyM (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) : ZMDA Z :=
    inb <- stageD (St:=PStateA) (ptr:=aptrA) SC_IN K_ZBUF ;;
    oc <- dsl_bounded Lz SC_OUT ;;
    fl <- dsl_choice 5 ;;
    p20A_callM slot hn z st inb oc fl.

  Lemma op_inf_pushA_split :
    @ZArmsGen.op_inf_push PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa =
    (w <- @ZArmsGen.want_inf PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa ;;
     t <- @tget PStateA aptrA zt zobj ;;
     match w with
     | None => ret DSL_SKIP
     | Some (slot, hn, z, st) =>
         if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP else p20A_bodyM slot hn z st
     end).
  Proof. unfold p20A_bodyM, p20A_callM, p20A_postM. reflexivity. Qed.
End P20MA.
