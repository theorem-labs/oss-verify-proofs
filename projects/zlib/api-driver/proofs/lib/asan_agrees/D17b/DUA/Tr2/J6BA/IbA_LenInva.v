(* ZIB_A, arm group LEN (g-residue,           ): LEN's arm on the dsl ASan image from the loop's invariants (bk_finv,
   InfBackMu; bk_xinv, InfBackX), the twin of                   the fast path when have >= 6 and left >= 258, else
   the slow arm (IbA_Lena.len_slow_armA). The code tables' tab_ok come from bk_finv's tables_ok
   (J6BP/IbA_LenInvp.len_tabs, model only). LEN's entry is IbArmL6a's: IBMEM, IBFIX, s9 = (S + 108) >> 3, IBVARS,
   mode = LEN, left in frame 400. zlib 1.4 (unit-d           ): s4 (x20) = (S + 108) >> 3 and s10 (x26) = the in()
   pointer, left in frame 392 (IbArmL6a's conjunction, verbatim). Two Section hypotheses, each the statement its owner
   proves:
   - [len_fast_case_stmtA]: the fast case (mine, over        's ASan back-mode inflate_fast contract);
   - IbA_LenSa.dist_arm_stmtA: LEN's distance half (       's Dista). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv InflateInvTab InfBackMu InfBackX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require IbA_LenInvp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbFp6a IbA_LenSa IbA_Lena.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Inv.
  Variable v : ibcv.
  Variable RNG : footprint.
  Local Abbreviation FA := (fa_of (bc_sp v)).

  (** LEN's arm, from the loop's invariants (the twin of                              ) *)
  Definition len_arm_stmtA : Prop :=
    forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
      IBMEM v b I0 M -> IBFIX v R ->
      (getr R 20 = zw (Z.shiftr (bc_S v + 108) 3) /\ getr R 26 = zw AddrA.f_ib_in) -> IBVARS v (b_w b) R ->
      is_mode (w_s (b_w b)) = LEN -> cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
      bk_finv b -> bk_xinv b ->
      exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm LEN)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.

  (** its fast case: have >= 6, left >= 258 *)
  Definition len_fast_case_stmtA : Prop :=
    forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
      IBMEM v b I0 M -> IBFIX v R ->
      (getr R 20 = zw (Z.shiftr (bc_S v + 108) 3) /\ getr R 26 = zw AddrA.f_ib_in) -> IBVARS v (b_w b) R ->
      is_mode (w_s (b_w b)) = LEN -> cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
      bk_finv b -> bk_xinv b ->
      6 <= ir_have (w_r (b_w b)) -> 258 <= ir_left (w_r (b_w b)) ->
      exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm LEN)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.

  Hypothesis C : ibctx v.
  Hypothesis FP : IBFP v RNG.
  Hypothesis WN32 : bc_WN v = 32768.
  Hypothesis FAST : len_fast_case_stmtA.
  Hypothesis DIST : dist_arm_stmtA v RNG.

  Theorem len_arm_invA : len_arm_stmtA.
  Proof using C FP WN32 FAST DIST.
    intros b I0 R M HM HF H25 HV Hm C400 FI XI.
    destruct (Z_le_gt_dec 6 (ir_have (w_r (b_w b)))) as [Hhv|Hhv];
      [destruct (Z_le_gt_dec 258 (ir_left (w_r (b_w b)))) as [Hlf|Hlf];
       [exact (FAST b I0 R M HM HF H25 HV Hm C400 FI XI Hhv Hlf)|]|].
    all: assert (Hslow : ir_have (w_r (b_w b)) < 6 \/ ir_left (w_r (b_w b)) < 258) by lia.
    all: unfold bk_finv in FI; unfold bk_xinv in XI; cbv zeta in FI, XI.
    all: destruct FI as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18
                         & F19 & F20 & F21 & F22).
    all: destruct XI as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & _).
    all: rewrite Hm in F9.
    all: specialize (F9 eq_refl).
    all: assert (Hn : snd (ZArmsGen.ib_in (b_i b)) = [])
           by (destruct X9 as [X9 | (X9 & _)]; [exact X9 | exfalso; rewrite Hm in X9; unfold LEN, TYPE in X9; lia]).
    all: destruct (IbA_LenInvp.len_tabs _ F9) as (lext & dext & TL & HL & TD & HD & Llb & Ldb & Llc & Ldc).
    all: assert (Lin_b : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
                         0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256)
           by (intros j Hj; apply F6; lia).
    all: apply (len_slow_armA v C RNG FP DIST b I0 R M lext dext HM HF H25 HV Hm C400 Hslow).
    all: constructor;
      [ exact Lin_b | exact F4 | exact F3 | rewrite WN32; exact X2 | intros i _; exact (X3 i) | exact F18 | exact F19
      | exact F20 | rewrite WN32; lia | exact F16 | exact Llc | exact Ldc | exact TL | exact HL | exact TD | exact HD
      | exact Hn | exact X5 | split; [exact X6|]; split; [unfold DslZlib.IB_OUT_MAX in X6; lia | exact X8] | lia ].
  Qed.
End Inv.
End FXG.
