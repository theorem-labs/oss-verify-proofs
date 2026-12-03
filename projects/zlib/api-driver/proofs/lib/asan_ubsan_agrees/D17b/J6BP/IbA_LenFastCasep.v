(* ZIB_P, LEN's fast path closed (g-residue,        's        item 3):        's IbA_LenInvp.len_fast_case_stmt (the
   case have >= 6, left >= 258 of len_arm_stmt), from IbA_LenFastp.len_fast_arm,        's IbFfokBkp.ffok_bk (FFOK_BK)
   and lf_facts read off bk_finv / bk_xinv. It is J6B/IbA_LenInv's fast branch on P. With unit-d's DIST it gives
   LEN_ARM_P through        's IbA_LenInvp.LEN_ARM_P_of. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv
  InflateInvTab InfBackMu InfBackX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IbFastShift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IfBkRunp IbA_LenFast1p IbCtx6p IbA_LenFastp IbFfokBkp
  IbA_LenInvp.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Case.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis WN32 : bc_WN v = 32768.

  Theorem len_fast_case : len_fast_case_stmt v.
  Proof.
    unfold len_fast_case_stmt.
    intros b I0 R M HM HF HV Hm FI XI Hstk Hhv Hlf.
    unfold bk_finv in FI. unfold bk_xinv in XI. cbv zeta in FI, XI.
    destruct FI as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18
                    & F19 & F20 & F21 & F22).
    destruct XI as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & _).
    clear F7 F8 F10 F11 F12 F13 F22 X10.
    assert (NLB : LEN <> BAD) by (unfold LEN, BAD; lia).
    rewrite Hm in F9, F21, X11.
    specialize (F9 eq_refl). specialize (F21 NLB). specialize (X11 NLB).
    assert (Hpend : 0 <= back_pend b).
    { unfold back_pend. destruct (fst (b_i b)); [lia | unfold zlength; lia]. }
    destruct (len_tabs _ F9) as (lext & dext & TL & HL & TD & HD & Llb & Ldb & Llc & Ldc).
    assert (Lin_b : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
                    0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256)
      by (intros j Hj; apply F6; lia).
    destruct (ffok_bk (b_w b) 32768 (ex_intro _ lext (conj TL HL)) (ex_intro _ dext (conj TD HD)) ltac:(lia) F4 X4 F5
                F6 ltac:(lia) Hlf X2 ltac:(lia) F18 F20 ltac:(lia) F16 F17 F14)
      as (Fok & Froom).
    assert (LF : lf_facts v b).
    { constructor.
      - exact X4.
      - exact F5.
      - exact Lin_b.
      - rewrite WN32. exact X2.
      - intros i _. exact (X3 i).
      - exact F18.
      - exact F20.
      - rewrite WN32. lia.
      - exact F4.
      - exact F3.
      - lia.
      - lia.
      - split; [exact Llb | exact Ldb].
      - exact X12.
      - exact Llc.
      - exact Ldc.
      - exact X11.
      - exact Fok. }
    exact (len_fast_arm v C b I0 R M HM HF HV Hm Hhv Hlf LF Froom Hstk).
  Qed.
End Case.
End FXG.
