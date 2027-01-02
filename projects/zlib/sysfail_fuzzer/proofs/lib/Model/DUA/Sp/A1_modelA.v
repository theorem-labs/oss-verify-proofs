(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc DeflateState InflateState Deflate.
Import -(notations) ZIface ZApiMisc DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD DslZlibD ZHooksD ZArmsD ZArmsGen.    
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ZMDA := (MD PStateA aptrA zt zobj).

 
Definition a1A_line1 (lvl n : Z) : list Z := s"compress lvl=" ++ sdecZ lvl ++ s" in=" ++ udecZ n ++ nl.
Definition a1A_line2 (rc dl : Z) : list Z := s"  rc=" ++ sdecZ rc ++ s" dlen=" ++ udecZ dl ++ nl.

Section A1MA.
  Context {rcA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

   
  Definition a1A_tailM (lvl n rc : Z) (out : list Z) (dl : Z) : ZMDA Z :=
    znote (ptr:=aptrA) psa_so set_so_psa (a1A_line1 lvl n) ;;;
    (if ((rc =? Z_OK) && (dl <=? Z.of_N SC_OUT))%bool
     then zreport (ptr:=aptrA) psa_so set_so_psa (s"  out") rc out ;;;
          keepD (St:=PStateA) (ptr:=aptrA) (amallocD RESV) afreeD K_ZBUF out
     else znote (ptr:=aptrA) psa_so set_so_psa (a1A_line2 rc dl)) ;;;
    ret (rc_okZ rc).

   
  Definition a1A_callM (f2 : bool) (lv : N) (dlen : Z) (inb : list Z) : ZMDA Z :=
    r <- ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD req_zc G0
           (fun hk => if f2 then compress2_m hk dlen inb (-1 + Z.of_N lv) else compress_m hk dlen inb) ;;
    let '(rc, out, dlen') := r in
    a1A_tailM (if f2 then -1 + Z.of_N lv else Z_DEFAULT_COMPRESSION) (zlength inb) rc out dlen'.

   
  Definition a1A_bodyM : ZMDA Z :=
    inb <- stageD (St:=PStateA) (ptr:=aptrA) SC_IN K_RAW ;;
    let bound := compressBound_m (zlength inb) in
    let bound := if Z.of_N SC_OUT <? bound then Z.of_N SC_OUT else bound in
    f1 <- DslPrimD.dsl_flag ;;
    dlen <- (if f1 then ret bound else (b <- DslPrimD.dsl_bounded Lz SC_OUT ;; ret (Z.of_N b))) ;;
    lv <- DslPrimD.dsl_choice 11 ;;
    f2 <- DslPrimD.dsl_flag ;;
    a1A_callM f2 lv dlen inb.

  Lemma op_compressA_split :
    @ZArmsGen.op_compress PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa =
    (t <- @tget PStateA aptrA zt zobj ;;
     if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP else a1A_bodyM).
  Proof. unfold a1A_bodyM, a1A_callM, a1A_tailM, a1A_line1, a1A_line2. reflexivity. Qed.
End A1MA.
