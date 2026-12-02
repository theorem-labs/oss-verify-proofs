(*                      (                             ; C5 DUA group A07, carve-out agreed by           and the A07 planner            ):
                                   = the r2 ASan edition of         (     )                         (replay-free by grep -c), made by
             's               (0 rows: no address literal) +              (From lines only, D17b.J6A.X ->
   D17b.DUA.Tr2.J6A.X, the same path rule as port_r4 +           );                 none. No statement or proof line
   changed. Users: my A11-J A_infwRtop / A_infwJRp / A_infwDispI,          's B2 InflA_CallA. The 11-15 header follows. *)
(* g-residue (inflate() on ASan, the G4 lift "rH",          ,           ): the loop over the arms with a heap fact HP
   read through, the twin of InflLoopT6a's KEEP premise. loop_stmtATH HP is InflArmT6a.loop_stmtAT plus
   `forall p M2, p <= ca_NO v -> MFRAMEA v put p M M2 -> HP v RNG M2`; an arm entered at M2 gets HP v RNG M2 from it
   (MFRAMEA_refl at the arm, MFRAMEA_trans past an ARun), exactly as the crc tables' shadow is read through. So G4's
   heap-form arms (InflA_G4Sa.arm_stmtA_H: TABLE, LENLENS, CODELENS) enter the loop next to the heap-free ones:
   arm_stmtA0TH_of_T / arm_stmtA0TH_of_H. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateGarbBase InflateGarb InflateInv InflateInvKit InflateInvLoop InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcLoop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflFr6a InflLoop6a InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_G4Sa.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Stmts.
  Variable HP : icvA -> footprint -> (word -> option byte) -> Prop.

  (** an arm in the loop's form: the crc tables' shadow and HP at its entry *)
  Definition arm_stmtA0TH (m : Z) : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      Ck6aStmt.ck_tabs_shz0 M -> HP v RNG M ->
      ca_hd v = 0 ->
      ictxA v -> IAFP v RNG ->
      is_mode (w_s w) = m ->
      ENTRYA v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

  Lemma arm_stmtA0TH_of_T : forall m, arm_stmtA0T m -> arm_stmtA0TH m.
  Proof. intros m H v RNG w R M KT _ H0. exact (H v RNG w R M KT H0). Qed.

  Lemma arm_stmtA0TH_of_H : forall m, InflA_G4Sa.arm_stmtA_H m HP -> arm_stmtA0TH m.
  Proof.
    intros m H v RNG w R M _ HH _ C FP Hm HE Hp.
    destruct (H v RNG w R M C FP Hm HE Hp HH) as (R' & M' & pc' & MS & P & _).
    exists R', M', pc'. split; [exact MS | exact P].
  Qed.

  (** the loop, HP read through every frame from its entry *)
  Definition loop_stmtATH : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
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

  Lemma loop_stmtATH_of_T : loop_stmtAT -> loop_stmtATH.
  Proof. intros H v RNG w R M KT _. exact (H v RNG w R M KT). Qed.
End Stmts.

Section LoopTH.
  Variable HP : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis ARMSTH : forall m, HEAD <= m <= SYNC -> arm_stmtA0TH HP m.

  Lemma loop_simATH_n : forall n v RNG w R M,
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
  Proof using ARMSTH.
    induction n as [|n IH]; intros v RNG w R M KT KH H0 C FP HE HP0 Hphi.
    { exfalso. pose proof (InfcLoop.PHI_nonneg _ _ _ _ w HP0). lia. }
    cbn [iterK_nat]. unfold mstepA at 1.
    pose proof (pinv_mode_rangeA v w HP0) as Hm.
    pose proof (ia_I0 v C) as CI0. pose proof (ia_P0 v C) as CP0.
    destruct (InfcLoop.dispatch_okc ivar_16 (ca_flush v) (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) ltac:(lia) ltac:(lia)
                w HP0) as [_ A].
    destruct (ARMSTH (is_mode (w_s w)) Hm v RNG w R M (KT _ M (pinvc_put_noA _ _ _ _ _ HP0) (MFRAMEA_refl v _ M))
                (KH _ M (pinvc_put_noA _ _ _ _ _ HP0) (MFRAMEA_refl v _ M)) H0 C FP eq_refl HE HP0)
      as (R2 & M2 & pc2 & Hms2 & HPOST).
    destruct (dispatch ivar_16 (ca_flush v) w) as [[] w2 | w2 | rc w2].
    - destruct HPOST as (-> & HE2 & HS2 & HF2). cbn [apostc] in A. destruct A as [HP2 Hlt].
      assert (KT2 : forall (p : Z) (M3 : word -> option byte), p <= ca_NO v -> MFRAMEA v (ir_put (w_r w2)) p M2 M3 ->
                      Ck6aStmt.ck_tabs_shz0 M3)
        by (intros p M3 Hp HF3; exact (KT p M3 Hp (MFRAMEA_trans v _ _ _ M M2 M3 HF2 HF3))).
      assert (KH2 : forall (p : Z) (M3 : word -> option byte), p <= ca_NO v -> MFRAMEA v (ir_put (w_r w2)) p M2 M3 ->
                      HP v RNG M3)
        by (intros p M3 Hp HF3; exact (KH p M3 Hp (MFRAMEA_trans v _ _ _ M M2 M3 HF2 HF3))).
      specialize (IH v RNG w2 R2 M2 KT2 KH2 H0 C FP HE2 HP2 ltac:(lia)). revert IH.
      destruct (iterK_nat n (mstepA (ca_flush v)) w2) as [w3|[stop w3]]; intros (R3 & M3 & Hms3 & HP3 & HF3);
        exists R3, M3; (split; [eapply mstepsF_trans; [exact Hms2 | exact Hms3]|]);
        (split; [exact (loop_postA_reanchor v w w2 _ w3 R3 M3 HS2 HP3) | exact (MFRAMEA_trans v _ _ _ M M2 M3 HF2 HF3)]).
    - destruct HPOST as (-> & HP2 & HF2). exists R2, M2.
      split; [exact Hms2|]. split; [exact HP2 | exact HF2].
    - destruct HPOST as (-> & HP2 & HF2). exists R2, M2.
      split; [exact Hms2|]. split; [exact HP2 | exact HF2].
  Qed.

  Theorem inf_loop_simATH : loop_stmtATH HP.
  Proof using ARMSTH.
    intros v RNG w R M KT KH H0 C FP HE HP0. rewrite inf_loop_mstepA. rewrite iterZ_nat.
    apply (loop_simATH_n _ v RNG w R M KT KH H0 C FP HE HP0).
    pose proof (InfcLoop.PHI_fuel _ _ _ _ w HP0). pose proof (InfcLoop.PHI_nonneg _ _ _ _ w HP0). lia.
  Qed.
End LoopTH.
End FXG.
