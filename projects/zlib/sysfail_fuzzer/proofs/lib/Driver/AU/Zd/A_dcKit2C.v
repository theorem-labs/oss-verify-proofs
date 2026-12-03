(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_copyCS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiInitCellA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcMidC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dcKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation asan_win := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
#[local] Abbreviation win_shad_rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
Definition dc_frasC : list Z :=
  [A_dcStmt.A_DC_RA_FB; A_dcStmt.A_DC_RA_FH; A_dcStmt.A_DC_RA_FP; A_dcStmt.A_DC_RA_FW; A_dcStmt.A_DC_RA_FS].
Lemma cb8_cellC : forall (m : mem) A (bs : list byte), rw_cells psegsAUS m A [CB 8 bs] ->
  rw_cells psegsAUS m A [C8 (Z_to_bv 64 (bytes_le_to_Z bs))].
Proof.
  intros m A bs H. pose proof H as [[[W _] _] _].
  eapply Stdio_pure.rw_cells_recast; [exact H| cbn; tauto| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv.
  rewrite <- W at 1. apply ZiInitCellA.le_roundtrip.
Qed.
Lemma dst_stateC : forall (m : mem) pd pdj, rw_cells psegsAUS m pd [CB 112 pdj] -> AddrAUS.img_hi <= pd ->
  exists dst0, rw_cells psegsAUS m (pd + 56) [C8 (Z_to_bv 64 dst0)].
Proof.
  intros m pd pdj H IM. pose proof (proj2 H) as W. cbn [cells_size csize] in W.
  change (Z.of_nat (112 + 0)) with 112 in W.
  destruct (cb_of_wrA m pd 112 (pd + 56) 8 W ltac:(lia) ltac:(lia) (or_intror IM)) as (bs & B).
  exists (bytes_le_to_Z bs). exact (cb8_cellC m _ bs B).
Qed.
Lemma asan_win_subC : forall (m : mem) P n P' n', asan_win m P n -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  asan_win m P' n'.
Proof.
  intros m P n P' n' (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) L1 L2 L3.
  clear - AR NB A1 A2 A3 A4 SW L1 L2 L3.
  split; [unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
  split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia | exact SW].
Qed.
Lemma win_shad_subC : forall RNG P n P' n', win_shad_rng RNG P n -> P <= P' -> P' + n' <= P + n ->
  0 <= P -> win_shad_rng RNG P' n'.
Proof.
  intros RNG P n P' n' H L1 L2 P0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in *.
  eapply rng_sub; [exact H| |];
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
    rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - L1 L2 P0; Z.div_mod_to_equations; lia.
Qed.
Lemma subrun_ofC : forall (m : mem) A N a n, wr_at psegsAUS m A N -> A <= a -> 0 <= n -> a + n <= A + N ->
  AddrAUS.img_hi <= A -> exists bs, rw_cells psegsAUS m a [CB (Z.to_nat n) bs].
Proof.
  intros m A N a n W L1 N0 L2 IM.
  eapply cb_of_wrA; [exact W | exact L1 | rewrite Z2Nat.id by lia; lia | right; exact IM].
Qed.
Lemma adc_ap_subC : forall a0 N a n b k, A_dcStmt.adc_ap a0 N b k -> a0 <= a -> a + n <= a0 + N ->
  A_dcStmt.adc_ap a n b k.
Proof. unfold A_dcStmt.adc_ap. intros. lia. Qed.
Lemma adcA_far_subC : forall a0 N a n pd NS W P HH B c, A_dcStmt.adcA_far a0 N pd NS W P HH B c -> a0 <= a ->
  a + n <= a0 + N -> A_dcStmt.adcA_far a n pd NS W P HH B c.
Proof.
  intros a0 N a n pd NS W P HH B c (F1 & F2 & F3 & F4 & F5 & F6) L1 L2. unfold A_dcStmt.adcA_far.
  split; [exact (adc_ap_subC _ _ _ _ _ _ F1 L1 L2)|]. split; [exact (adc_ap_subC _ _ _ _ _ _ F2 L1 L2)|].
  split; [exact (adc_ap_subC _ _ _ _ _ _ F3 L1 L2)|]. split; [exact (adc_ap_subC _ _ _ _ _ _ F4 L1 L2)|].
  split; [exact (adc_ap_subC _ _ _ _ _ _ F5 L1 L2)|]. exact (adc_ap_subC _ _ _ _ _ _ F6 L1 L2).
Qed.
Lemma run_ofC : forall RNG sp lo a0 N b0 Nb a b n,
  rng RNG a0 N -> win_shad_rng RNG a0 N -> amem_rng a0 N -> AddrAUS.img_hi <= a0 -> a0 + N <= lo ->
  rng RNG b0 Nb -> win_shad_rng RNG b0 Nb -> 0 <= b0 ->
  a0 <= a -> a + n <= a0 + N -> b0 <= b -> b + n <= b0 + Nb -> 0 <= n ->
  A_dcStmt.adcA_run RNG sp lo a b n.
Proof.
  intros RNG sp lo a0 N b0 Nb a b n RA WA MA IA TA RB WB B0 L1 L2 L3 L4 N0.
  unfold A_dcStmt.adcA_run, A_dcStmt.adc_off.
  split; [lia|]. split; [unfold amem_rng in *; lia|]. split; [left; lia|].
  split; [eapply rng_sub; [exact RA| lia| lia]|]. split; [eapply rng_sub; [exact RB| lia| lia]|].
  intros _. split; [eapply win_shad_subC; [exact WA| lia| lia| lia]| eapply win_shad_subC; [exact WB| lia| lia| lia]].
Qed.
Lemma runM_ofC : forall (m : mem) a0 N b0 Nb a b n,
  shz0 psegsAUS m a0 N -> asan_win m a0 N -> shz0 psegsAUS m b0 Nb -> asan_win m b0 Nb ->
  0 <= a0 -> 0 <= b0 -> a0 + N <= 2^60 -> b0 + Nb <= 2^60 ->
  a0 <= a -> a + n <= a0 + N -> b0 <= b -> b + n <= b0 + Nb ->
  A_dcStmt.adcA_runM m a b n.
Proof.
  intros m a0 N b0 Nb a b n ZA AA ZB AB A0 B0 AH BH L1 L2 L3 L4 N0.
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m a0 N a n A0 L1 N0 L2 AH ZA)|].
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m b0 Nb b n B0 L3 N0 L4 BH ZB)|].
  split; [eapply asan_win_subC; [exact AA| lia| lia| lia]| eapply asan_win_subC; [exact AB| lia| lia| lia]].
Qed.
Lemma buf_ofC : forall sp lo X n, amem_rng X n -> AddrAUS.img_hi <= X -> X + n <= lo -> A_dcStmt.adcA_buf sp lo X n.
Proof.
  intros sp lo X n M I T. unfold A_dcStmt.adcA_buf, A_dcStmt.adc_off.
  split; [lia|]. split; [exact M|]. split; [left; exact T| exact I].
Qed.
Lemma ap_flipC : forall P k Q j, P + k <= Q \/ Q + j <= P -> A_dcStmt.adc_ap Q j P k.
Proof. unfold A_dcStmt.adc_ap. intros. lia. Qed.
Lemma ap_sameC : forall P k Q j, P + k <= Q \/ Q + j <= P -> A_dcStmt.adc_ap P k Q j.
Proof. unfold A_dcStmt.adc_ap. intros. lia. Qed.
Section Keep.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI).
  Lemma run_keepC : forall LH0 (LBi : list ablk3) SPk pd (m mk : mem) A cs (k : ablk3),
    (forall a, 0 <= a < 2^64 -> aclient LH0 SPk a -> ~ A_copyCS.copyX pd a ->
       mk (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS mk (wa a) <> None)) ->
    (forall b, In b LBi -> In (to_ablock b) LH0) -> In k LBi ->
    rw_cells psegsAUS m A cs -> ab3_addr k <= A -> A + Z.of_nat (cells_size cs) <= ab3_addr k + ab3_size k ->
    (pd + 112 <= A \/ A + Z.of_nat (cells_size cs) <= pd) -> AddrAUS.img_hi <= A ->
    rw_cells psegsAUS mk A cs.
  Proof.
    intros LH0 LBi SPk pd m mk A cs k KEEP INL IK RW K1 K2 AP IH0.
    eapply (A_dcMidC.keep_rwC AI); [exact KEEP| exact RW|]. intros x Hx.
    split.
    - right; right; left. exists (to_ablock k). split; [exact (INL k IK)|].
      destruct k as [[pk Ak] nk]. unfold ab3_addr, ab3_size in K1, K2. cbn in K1, K2 |- *. lia.
    - unfold A_copyCS.copyX, LibRepA.fp_strmA, A_hookStmt.hook_XA. unfold PAEF_BLOCK. lia.
  Qed.
  Lemma cbrun_keepC : forall LH0 (LBi : list ablk3) SPk pd (m mk : mem) a n bs (k : ablk3) a0 N,
    (forall x, 0 <= x < 2^64 -> aclient LH0 SPk x -> ~ A_copyCS.copyX pd x ->
       mk (wa x) = m (wa x) /\ (wview psegsAUS m (wa x) <> None -> wview psegsAUS mk (wa x) <> None)) ->
    (forall b, In b LBi -> In (to_ablock b) LH0) -> In k LBi ->
    rw_cells psegsAUS m a [CB (Z.to_nat n) bs] -> 0 <= n ->
    ab3_addr k <= a0 -> a0 + N <= ab3_addr k + ab3_size k -> a0 <= a -> a + n <= a0 + N ->
    (pd + 112 <= a0 \/ a0 + N <= pd) -> AddrAUS.img_hi <= a0 ->
    rw_cells psegsAUS mk a [CB (Z.to_nat n) bs].
  Proof.
    intros LH0 LBi SPk pd m mk a n bs k a0 N KEEP INL IK RW N0 K1 K2 L1 L2 AP IH0.
    eapply (run_keepC LH0 LBi SPk pd m mk a _ k KEEP INL IK RW);
      cbn [cells_size csize]; rewrite ?Nat.add_0_r, ?Z2Nat.id by lia; lia.
  Qed.
End Keep.
