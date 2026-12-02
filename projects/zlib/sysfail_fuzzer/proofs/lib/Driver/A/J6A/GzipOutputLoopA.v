(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateGarbBase InflateGarb InflateInv InflateInvKit InflateInvLoop InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcLoop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA InflFr6a InflLoop6a GzipOutputTablesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputArmsA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcDispatchMono InflatePadOblivInput.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInflateOrigin.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputCursorA.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.


Lemma reanchor v w0 w1 stop w' R' M' :
  same_blocksA (w_s w0) (w_s w1) -> loop_postA v w1 stop w' R' M' -> loop_postA v w0 stop w' R' M'.
Proof.
  intros blocks (mem & locals & between & regs). split; [exact mem|]. split; [exact locals|].
  split; [exact (same_blocksA_trans _ _ _ blocks between) | exact regs].
Qed.

Section Stmts.
  Variable state_ok : icvA -> iw -> Prop.
  Variable HP : icvA -> footprint -> (word -> option byte) -> Prop.

   
  Definition arm_with (m : Z) : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    state_ok v w ->
      Ck6aStmt.ck_tabs_shz0 M -> HP v RNG M ->
      ca_hd v = 0 ->
      ictxA v -> IAFP v RNG ->
      is_mode (w_s w) = m ->
      ENTRYA v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

  Definition loop_with : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    state_ok v w ->
      (forall (p : Z) (M2 : word -> option byte), p <= ca_NO v -> MFRAMEA v (ir_put (w_r w)) p M M2 ->
         Ck6aStmt.ck_tabs_shz0 M2) ->
      (forall (p : Z) (M2 : word -> option byte), p <= ca_NO v -> MFRAMEA v (ir_put (w_r w)) p M M2 -> HP v RNG M2) ->
      ca_hd v = 0 ->
      ictxA v -> IAFP v RNG ->
      ENTRYA v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      let '(stop, w') := inf_loop ivar_16 (ca_flush v) w in
      exists R' M',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm (is_mode (w_s w)))) M s6a_rom) (mkst R' (zw (stop_pcA stop)) M' s6a_rom)
        /\ loop_postA v w stop w' R' M'
        /\ MFRAMEA v (ir_put (w_r w)) (ir_put (w_r w')) M M'.

End Stmts.

Section LoopTH.
  Variable state_ok : icvA -> iw -> Prop.
  Variable HP : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis advance : forall v w w' tag, ictxA v ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w -> state_ok v w ->
    dispatch ivar_16 (ca_flush v) w = ARun tag w' -> state_ok v w'.
  Hypothesis ARMSTH : forall m, HEAD <= m <= SYNC -> arm_with state_ok HP m.

  Lemma loop_simATH_n : forall n v RNG w R M,
    state_ok v w ->
    (forall (p : Z) (M2 : word -> option byte), p <= ca_NO v -> MFRAMEA v (ir_put (w_r w)) p M M2 ->
       Ck6aStmt.ck_tabs_shz0 M2) ->
    (forall (p : Z) (M2 : word -> option byte), p <= ca_NO v -> MFRAMEA v (ir_put (w_r w)) p M M2 -> HP v RNG M2) ->
    ca_hd v = 0 ->
    ictxA v -> IAFP v RNG -> ENTRYA v w R M -> pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    PHI w < Z.of_nat n ->
    let '(stop, w') := match iterK_nat n (mstepA (ca_flush v)) w with inl w' => (SLeave, w') | inr r => r end in
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm (is_mode (w_s w)))) M s6a_rom) (mkst R' (zw (stop_pcA stop)) M' s6a_rom)
      /\ loop_postA v w stop w' R' M'
      /\ MFRAMEA v (ir_put (w_r w)) (ir_put (w_r w')) M M'.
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

Definition loop_stmtATH := loop_with (fun _ w => GzipOutputCursorA.NPA w).

Theorem inf_loop_simATH hp :
  (forall m, HEAD <= m <= SYNC -> GzipOutputCursorA.arm_stmtA0THN hp m) -> loop_stmtATH hp.
Proof.
  intros arms. apply prove_loop; [|exact arms]. intros v w w' tag ctx inv floor step.
  pose proof (ia_I0 v ctx). pose proof (ia_P0 v ctx).
  pose proof (InfcDispatchMono.dispatch_next_mono ivar_16 (ca_flush v)
    (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ltac:(lia) ltac:(lia) inv) as moves.
  rewrite step in moves. cbn [InflatePadOblivInput.ares_w] in moves.
  unfold GzipOutputCursorA.NPA in *. lia.
Qed.

Definition origin_at v w :=
  GzipInflateOrigin.origin (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w.
Definition origin_arm := arm_with origin_at.
Definition origin_loop := loop_with origin_at.

Lemma origin_of_cursor hp m : GzipOutputCursorA.arm_stmtA0THN hp m -> origin_arm hp m.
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
