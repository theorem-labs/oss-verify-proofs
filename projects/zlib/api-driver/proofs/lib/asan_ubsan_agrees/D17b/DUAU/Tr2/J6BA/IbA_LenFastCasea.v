(*            (shared C5               , rules                ):                                      ,                 11-15 text                                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                     2 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(* b2 (                ), seat of             ,             the both image's edition of                         (ASan text md5         , first 8): LEN's fast case closed against the contract's statement; a COMPOSITION, no machine step of its own. BARE heads. What differs from the ASan text: the Requires (the both            and the both J6BA texts) and NOTHING in the proofs: len_fast_case_stmtA / len_arm_stmtA are       's both statements (                       the entry is the five-part conjunction x27 = (S + 108) >> 3, x19 = (S + 120) >> 3, x12 = (S + 136) >> 3, x17 = NF + 32, x28 = 2 and left's cell FA + 376; the ASan text: x20, x26 = in(), cell FA + 392), so H25 names that conjunction and C400 the cell FA + 376; lf_factsA is       's both record (                                  18 fields, the template's names in the template's order); len_fast_armA is       's                       ; len_armA is       's                        bk_finv / bk_xinv, IbA_LenInvp.len_tabs and IbFfokBkp.ffok_bk are the model's, untouched. Dropped Require: none of the ASan text's. Other comments are the ASan text's and may name ASan numbers. *)
(* ZIB_A, LEN's fast path closed against the contract's statement (g-residue,           ,           (b)): IbA_LenInva's
   len_fast_case_stmtA (the case have >= 6, left >= 258 of LEN's arm) from IbA_LenFasta.len_fast_armA,        's
                          (model only) and lf_factsA read off bk_finv / bk_xinv; the twin of                       
   With it LEN's whole arm (IbA_LenArma.len_armA,        's distance half bound) holds with one Section hypothesis,
   IFB = IfBkSpec6a.inflate_fast_bk_spec6a RNG, inflate_fast's back-mode contract (       's proof,           (c)). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv
  InflateInvTab InfBackMu InfBackX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbA_LenInvp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbFfokBkp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfBkSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFasta. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenInva. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenArma.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Case.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Hypothesis WN32 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v = 32768.
  Hypothesis IFB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfBkSpec6a.inflate_fast_bk_spec6a RNG.

  Theorem len_fast_caseA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenInva.len_fast_case_stmtA v RNG.
  Proof using C FP WN32 IFB.
    unfold len_fast_case_stmtA.
    intros b I0 R M HM HF H25 HV Hm C400 FI XI Hhv Hlf.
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
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenInvp.len_tabs _ F9) as (lext & dext & TL & HL & TD & HD & Llb & Ldb & Llc & Ldc).
    assert (Lin_b : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
                    0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256)
      by (intros j Hj; apply F6; lia).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbFfokBkp.ffok_bk (b_w b) 32768 (ex_intro _ lext (conj TL HL)) (ex_intro _ dext (conj TD HD)) ltac:(lia)
                F4 X4 F5 F6 ltac:(lia) Hlf X2 ltac:(lia) F18 F20 ltac:(lia) F16 F17 F14)
      as (Fok & Froom).
    assert (LF : lf_factsA v b).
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
    exact (len_fast_armA v C RNG FP IFB b I0 R M HM HF H25 HV Hm C400 Hhv Hlf LF Froom).
  Qed.

  (** LEN's whole arm on the both image, up to inflate_fast's back-mode contract *)
  Theorem len_arm_ifbA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenInva.len_arm_stmtA v RNG.
  Proof using C FP WN32 IFB. exact (len_armA v C RNG FP WN32 len_fast_caseA). Qed.
End Case.
End FXG.
