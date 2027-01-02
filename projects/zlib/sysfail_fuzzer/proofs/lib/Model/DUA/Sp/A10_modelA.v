(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate GzHeader DeflateGz.
Import -(notations) ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD DslZlibD ZHooksD ZArmsD ZArmsGen.    
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ZMDA := (MD PStateA aptrA zt zobj).

Section P10MA.
  Context {rcA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

   
  Definition p10A_tailM (hn : Z) (in_n out_cap flush : Z) (zr : ZRet) : ZMDA Z :=
    let produced := zr_output zr in
    let left := in_n - zr_consumed zr in
    let rc := zr_rc zr in
    znote (ptr:=aptrA) psa_so set_so_psa
      (s"def_push wb=" ++ sdecZ (WB_OF hn) ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ in_n
       ++ s" cap=" ++ udecZ out_cap ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ nl) ;;;
    zreport (ptr:=aptrA) psa_so set_so_psa (s"def_push") rc produced ;;;
    ZArmsGen.note_counters (ptr:=aptrA) psa_so set_so_psa (zr_strm zr) ;;;
    ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa (zr_strm zr) ;;;
    keepD (amallocD RESV) afreeD K_ZBUF produced ;;;
    ret ((if ((rc =? Z_OK) || (rc =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR)).

   
  Definition p10A_runM (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) (gzh : gz_header) (inb : list Z)
      (out_cap flush : Z) : ZMDA Z :=
    let '(ds', zr) := deflate_gm gzh ds (mkZCall inb out_cap z) flush in
    ZArmsGen.hstore (St:=PStateA) (ptr:=aptrA) slot K_DEF (ZO_def (zr_strm zr) ds') (Z.lor hn DEF_USED) ;;;
    p10A_tailM hn (zlength inb) out_cap flush zr.

   
  Definition p10A_callM (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) (inb : list Z) (oc fl : N) : ZMDA Z :=
    let in_n := zlength inb in
    let out_cap := Z.of_N oc in
    let flush := def_flushes fl in
    gzh <- ZArmsGen.hd_get (St:=PStateA) (ptr:=aptrA) (ds_gzhead ds) ;;
    if dslp_deflate_bad gzh ds in_n out_cap flush then refuseD (ptr:=aptrA) psa_so set_so_psa
    else p10A_runM slot hn z ds gzh inb out_cap flush.

   
  Definition p10A_bodyM (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) : ZMDA Z :=
    inb <- stageD (St:=PStateA) (ptr:=aptrA) SC_IN K_RAW ;;
    oc <- dsl_bounded Lz SC_OUT ;;
    fl <- dsl_choice 7 ;;
    p10A_callM slot hn z ds inb oc fl.

  Lemma op_def_pushA_split :
    @ZArmsGen.op_def_push PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa =
    (w <- @ZArmsGen.want_def PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa ;;
     t <- @tget PStateA aptrA zt zobj ;;
     match w with
     | None => ret DSL_SKIP
     | Some (slot, hn, z, ds) =>
         if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP else p10A_bodyM slot hn z ds
     end).
  Proof. unfold p10A_bodyM, p10A_callM, p10A_runM, p10A_tailM. reflexivity. Qed.
End P10MA.
