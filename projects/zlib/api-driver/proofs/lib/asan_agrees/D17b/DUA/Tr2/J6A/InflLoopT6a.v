(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* g-residue (inflate() G6,                  (1), route (a),           ): the loop over the arms in their T form
   (InflArmT6a.arm_stmtA0T: the crc tables' zero shadow at each arm's entry), InflLoop6a's induction word for word with
   the loop's KEEP premise carried along: at each arm the premise is the KEEP clause at MFRAMEA_refl; past an ARun the
   clause for the rest of the loop is the old one through MFRAMEA_trans. SYNC lifts from InflLoop6a.arm_syncA.
   r1 (            , InflArmT6a r1): the KEEP premise takes p <= ca_NO v; at each arm p is the current put, which
   pinvc's LRNGq bounds by NO. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateGarbBase InflateGarb InflateInv InflateInvKit InflateInvLoop InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcLoop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflLoop6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Theorem arm_syncAT : arm_stmtA0T SYNC.
Proof. apply arm_stmtA0T_of, arm_stmtA0_of, arm_syncA. Qed.

Section LoopT.
  Hypothesis ARMST : forall m, HEAD <= m <= SYNC -> arm_stmtA0T m.

  Lemma loop_simAT_n : forall n v RNG w R M,
    (forall (p : Z) (M2 : word -> option byte), p <= ca_NO v -> MFRAMEA v (ir_put (w_r w)) p M M2 ->
       Ck6aStmt.ck_tabs_shz0 M2) ->
    ca_hd v = 0 ->
    ictxA v -> IAFP v RNG -> ENTRYA v w R M -> pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    PHI w < Z.of_nat n ->
    let '(stop, w') := match iterK_nat n (mstepA (ca_flush v)) w with inl w' => (SLeave, w') | inr r => r end in
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm (is_mode (w_s w)))) M s6a_rom) (mkst R' (zw (stop_pcA stop)) M' s6a_rom)
      /\ loop_postA v w stop w' R' M'
      /\ MFRAMEA v (ir_put (w_r w)) (ir_put (w_r w')) M M'.
  Proof using ARMST.
    induction n as [|n IH]; intros v RNG w R M KT H0 C FP HE HP Hphi.
    { exfalso. pose proof (InfcLoop.PHI_nonneg _ _ _ _ w HP). lia. }
    cbn [iterK_nat]. unfold mstepA at 1.
    pose proof (pinv_mode_rangeA v w HP) as Hm.
    pose proof (ia_I0 v C) as CI0. pose proof (ia_P0 v C) as CP0.
    destruct (InfcLoop.dispatch_okc ivar_16 (ca_flush v) (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) ltac:(lia) ltac:(lia)
                w HP) as [_ A].
    destruct (ARMST (is_mode (w_s w)) Hm v RNG w R M (KT _ M (pinvc_put_noA _ _ _ _ _ HP) (MFRAMEA_refl v _ M)) H0 C FP
                eq_refl HE HP)
      as (R2 & M2 & pc2 & Hms2 & HPOST).
    destruct (dispatch ivar_16 (ca_flush v) w) as [[] w2 | w2 | rc w2].
    - destruct HPOST as (-> & HE2 & HS2 & HF2). cbn [apostc] in A. destruct A as [HP2 Hlt].
      assert (KT2 : forall (p : Z) (M3 : word -> option byte), p <= ca_NO v -> MFRAMEA v (ir_put (w_r w2)) p M2 M3 ->
                      Ck6aStmt.ck_tabs_shz0 M3)
        by (intros p M3 Hp HF3; exact (KT p M3 Hp (MFRAMEA_trans v _ _ _ M M2 M3 HF2 HF3))).
      specialize (IH v RNG w2 R2 M2 KT2 H0 C FP HE2 HP2 ltac:(lia)). revert IH.
      destruct (iterK_nat n (mstepA (ca_flush v)) w2) as [w3|[stop w3]]; intros (R3 & M3 & Hms3 & HP3 & HF3);
        exists R3, M3; (split; [eapply mstepsF_trans; [exact Hms2 | exact Hms3]|]);
        (split; [exact (loop_postA_reanchor v w w2 _ w3 R3 M3 HS2 HP3) | exact (MFRAMEA_trans v _ _ _ M M2 M3 HF2 HF3)]).
    - destruct HPOST as (-> & HP2 & HF2). exists R2, M2.
      split; [exact Hms2|]. split; [exact HP2 | exact HF2].
    - destruct HPOST as (-> & HP2 & HF2). exists R2, M2.
      split; [exact Hms2|]. split; [exact HP2 | exact HF2].
  Qed.

  Theorem inf_loop_simAT : loop_stmtAT.
  Proof using ARMST.
    intros v RNG w R M KT H0 C FP HE HP. rewrite inf_loop_mstepA. rewrite iterZ_nat.
    apply (loop_simAT_n _ v RNG w R M KT H0 C FP HE HP).
    pose proof (InfcLoop.PHI_fuel _ _ _ _ w HP). pose proof (InfcLoop.PHI_nonneg _ _ _ _ w HP). lia.
  Qed.
End LoopT.
End FXG.
