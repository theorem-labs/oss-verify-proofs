(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateGarbBase InflateGarb InflateInv InflateInvKit InflateInvLoop InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcLoop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflLoop6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputTablesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputArmsAU.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcDispatchMono InflatePadOblivInput.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInflateOrigin.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCursorAU.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.


Lemma reanchor v w0 w1 stop w' R' M' :
  same_blocksA (w_s w0) (w_s w1) -> loop_postA v w1 stop w' R' M' -> loop_postA v w0 stop w' R' M'.
Proof.
  intros blocks (mem & locals & between & regs). split; [exact mem|]. split; [exact locals|].
  split; [exact (same_blocksA_trans _ _ _ blocks between) | exact regs].
Qed.

Section Stmts.
  Variable state_ok : icvA -> iw -> Prop.
  Variable HP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> (word -> option byte) -> Prop.

   
  Definition arm_with (m : Z) : Prop :=
    forall (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte),
    state_ok v w ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 M -> HP v RNG M ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_hd v = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w) = m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ENTRYA v w R M ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvC.pinvc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NI v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_WN v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_TOT0 v) w ->
      exists R' M' pc',
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm m)) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.arm_postA v w M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_flush v) w) R' M' pc'.

  Definition loop_with : Prop :=
    forall (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte),
    state_ok v w ->
      (forall (p : Z) (M2 : word -> option byte), p <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.MFRAMEA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) p M M2 ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 M2) ->
      (forall (p : Z) (M2 : word -> option byte), p <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.MFRAMEA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) p M M2 -> HP v RNG M2) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_hd v = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ENTRYA v w R M ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvC.pinvc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NI v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_WN v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_TOT0 v) w ->
      let '(stop, w') := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_flush v) w in
      exists R' M',
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w)))) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.stop_pcA stop)) M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.loop_postA v w stop w' R' M'
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.MFRAMEA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) M M'.

End Stmts.

Section LoopTH.
  Variable state_ok : icvA -> iw -> Prop.
  Variable HP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> (word -> option byte) -> Prop.
  Hypothesis advance : forall v w w' tag, ictxA v ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w -> state_ok v w ->
    dispatch ivar_16 (ca_flush v) w = ARun tag w' -> state_ok v w'.
  Hypothesis ARMSTH : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD <= m <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.SYNC -> arm_with state_ok HP m.

  Lemma loop_simATH_n : forall n v RNG w R M,
    state_ok v w ->
    (forall (p : Z) (M2 : word -> option byte), p <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.MFRAMEA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) p M M2 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 M2) ->
    (forall (p : Z) (M2 : word -> option byte), p <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.MFRAMEA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) p M M2 -> HP v RNG M2) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_hd v = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ENTRYA v w R M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvC.pinvc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NI v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_WN v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_TOT0 v) w ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInv.PHI w < Z.of_nat n ->
    let '(stop, w') := match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.iterK_nat n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflLoop6a.mstepA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_flush v)) w with inl w' => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SLeave, w') | inr r => r end in
    exists R' M',
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w)))) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.stop_pcA stop)) M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.loop_postA v w stop w' R' M'
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.MFRAMEA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) M M'.
  Proof using ARMSTH advance.
    induction n as [|n IH]; intros v RNG w R M past KT KH H0 C FP HE HP0 Hphi.
    { exfalso. pose proof (InfcLoop.PHI_nonneg _ _ _ _ w HP0). lia. }
    cbn [iterK_nat]. unfold mstepA at 1.
    pose proof (pinv_mode_rangeA v w HP0) as Hm.
    pose proof (ia_I0 v C) as CI0. pose proof (ia_P0 v C) as CP0.
    destruct (InfcLoop.dispatch_okc ivar_16 (ca_flush v) (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) ltac:(lia) ltac:(lia)
                w HP0) as [_ A].
    destruct (ARMSTH (is_mode (w_s w)) Hm v RNG w R M past (KT _ M (pinvc_put_noA _ _ _ _ _ HP0) (MFRAMEA_refl v _ M))
                (KH _ M (pinvc_put_noA _ _ _ _ _ HP0) (MFRAMEA_refl v _ M)) H0 C FP eq_refl HE HP0)
      as (R2 & M2 & pc2 & Hms2 & HPOST).
    destruct (dispatch ivar_16 (ca_flush v) w) as [[] w2 | w2 | rc w2] eqn:step.
    - destruct HPOST as (-> & HE2 & HS2 & HF2). cbn [apostc] in A. destruct A as [HP2 Hlt].
      assert (KT2 : forall (p : Z) (M3 : word -> option byte), p <= ca_NO v -> MFRAMEA v (ir_put (w_r w2)) p M2 M3 ->
                      Ck6aStmt.ck_tabs_shz0 M3)
        by (intros p M3 Hp HF3; exact (KT p M3 Hp (MFRAMEA_trans v _ _ _ M M2 M3 HF2 HF3))).
      assert (KH2 : forall (p : Z) (M3 : word -> option byte), p <= ca_NO v -> MFRAMEA v (ir_put (w_r w2)) p M2 M3 ->
                      HP v RNG M3)
        by (intros p M3 Hp HF3; exact (KH p M3 Hp (MFRAMEA_trans v _ _ _ M M2 M3 HF2 HF3))).
      specialize (IH v RNG w2 R2 M2 (advance v w w2 tt C HP0 past step) KT2 KH2 H0 C FP HE2 HP2 ltac:(lia)). revert IH.
      destruct (iterK_nat n (mstepA (ca_flush v)) w2) as [w3|[stop w3]]; intros (R3 & M3 & Hms3 & HP3 & HF3);
        exists R3, M3; (split; [eapply mstepsF_trans; [exact Hms2 | exact Hms3]|]);
        (split; [exact (reanchor v w w2 _ w3 R3 M3 HS2 HP3) | exact (MFRAMEA_trans v _ _ _ M M2 M3 HF2 HF3)]).
    - destruct HPOST as (-> & HP2 & HF2). exists R2, M2.
      split; [exact Hms2|]. split; [exact HP2 | exact HF2].
    - destruct HPOST as (-> & HP2 & HF2). exists R2, M2.
      split; [exact Hms2|]. split; [exact HP2 | exact HF2].
  Qed.

  Theorem prove_loop : loop_with state_ok HP.
  Proof using ARMSTH advance.
    intros v RNG w R M past KT KH H0 C FP HE HP0. rewrite inf_loop_mstepA. rewrite iterZ_nat.
    apply (loop_simATH_n _ v RNG w R M past KT KH H0 C FP HE HP0).
    pose proof (InfcLoop.PHI_fuel _ _ _ _ w HP0). pose proof (InfcLoop.PHI_nonneg _ _ _ _ w HP0). lia.
  Qed.
End LoopTH.

Definition loop_stmtATH := loop_with (fun _ w => GzipOutputCursorAU.NPA w).

Theorem inf_loop_simATH hp :
  (forall m, HEAD <= m <= SYNC -> GzipOutputCursorAU.arm_stmtA0THN hp m) -> loop_stmtATH hp.
Proof.
  intros arms. apply prove_loop; [|exact arms]. intros v w w' tag ctx inv floor step.
  pose proof (ia_I0 v ctx). pose proof (ia_P0 v ctx).
  pose proof (InfcDispatchMono.dispatch_next_mono ivar_16 (ca_flush v)
    (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ltac:(lia) ltac:(lia) inv) as moves.
  rewrite step in moves. cbn [InflatePadOblivInput.ares_w] in moves.
  unfold GzipOutputCursorAU.NPA in *. lia.
Qed.

Definition origin_at v w :=
  GzipInflateOrigin.origin (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w.
Definition origin_arm := arm_with origin_at.
Definition origin_loop := loop_with origin_at.

Lemma origin_of_cursor hp m : GzipOutputCursorAU.arm_stmtA0THN hp m -> origin_arm hp m.
Proof.
  intros arm v rng w regs mem origin.
  exact (arm v rng w regs mem (GzipInflateOrigin.cursor _ _ _ _ _ origin)).
Qed.

Theorem origin_loop_proof hp :
  (forall m, HEAD <= m <= SYNC -> origin_arm hp m) -> origin_loop hp.
Proof.
  intros arms. apply prove_loop; [|exact arms]. intros v w w' tag _ _ origin step.
  exact (GzipInflateOrigin.advance _ _ _ _ _ _ _ _ _ origin step).
Qed.
End FXG.
