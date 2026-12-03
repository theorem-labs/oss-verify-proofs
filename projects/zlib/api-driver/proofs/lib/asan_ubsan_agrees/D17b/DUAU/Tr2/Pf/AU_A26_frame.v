(*                      (             ): the frame facts of the AU_A26 composition (local to the row proof, not a kit).
   Arm 26 writes target_run's REAL frame above sp (slot 360 at the entry; the eight words [s1 + 112, s1 + 176) and s1 + 232
   in the calls) besides the stack below sp; no AU kit carries pslotsA / pscratchA / presFA (winArmA) across such a window
   (ArmTopKitA's keeps are over winVA, A_okitA's minvc_rfA is the invariant only). Here, for windows [win26] (the stack
   between ATOP and sp, or one of the three scratch runs):
   - presFA_munch26 (presFA over winArmA; ASpKitB.presFA_rf's proof with the window set of the arm),
   - pslotsA_munch26 / pscratchA_munch26 (the slot runs and the scratch facts kept; the scratch runs re-given),
   - cb64_words26 / words_cb64_26 / cb8_c8_26 / c8_cb8_26 (pscratchA's CB cells as the C8 words the walk stores into),
   - shz_shz0_26 (whole granules), rw_cells_mid (    copy,                Pf/AU_V3_SUB23_proof.v l.159).
   Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKit ASpKitW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma disj_of26 : forall W A k, Forall (fun iv : Z * Z => A + k <= fst iv \/ snd iv <= A) W -> disjoint_from W A k.
Proof.
  intros W A k H. induction H as [|[lo hi] W' H1 _ IH]; cbn [disjoint_from]; [exact I|].
  split; [cbn [fst snd] in H1; lia| exact IH].
Qed.

Lemma outside_of26 : forall W x, Forall (fun iv : Z * Z => ~ (fst iv <= x < snd iv)) W -> outside W x.
Proof.
  intros W x H. induction H as [|[lo hi] W' H1 _ IH]; cbn [outside]; [exact I|].
  split; [exact H1| exact IH].
Qed.

(**     copy (              , D17b/DUAU/Tr2/Pf/AU_V3_SUB23_proof.v l.159): a middle part of a cell list *)
Lemma rw_cells_mid : forall segs m A pre mid post k, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size pre) = k ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m A (pre ++ mid ++ post) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m (A + k) mid.
Proof.
  intros segs m A pre mid post k Ek [[Hwf Hb] Hw].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf_app in Hwf. destruct Hwf as [H1 H23].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf_app in H23. destruct H23 as [H2 _].
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_app in Hb.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in Hb. destruct Hb as [_ Hb].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in Hb. destruct Hb as [Hb _].
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length pre H1), Ek in Hb.
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size_app in Hw.
  split; [split; [exact H2| exact Hb]|].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.wr_at_sub; [exact Hw| lia| lia].
Qed.

(** a CB cell in two parts (A_okitA.scr4_splitA's proof over any sizes) *)
Lemma cb_split26 : forall m A (n1 n2 : nat) (j : list byte), rw_cells psegs m A [CB (n1 + n2) j] ->
  rw_cells psegs m A [CB n1 (firstn n1 j)] /\ rw_cells psegs m (A + Z.of_nat n1) [CB n2 (skipn n1 j)].
Proof.
  intros m A n1 n2 j H.
  assert (L : length j = (n1 + n2)%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (H2 : rw_cells psegs m A ([CB n1 (firstn n1 j)] ++ [CB n2 (skipn n1 j)])).
  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast; [exact H| | |].
    - cbn. rewrite length_firstn, length_skipn. lia.
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
    - cbn. lia. }
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app in H2. destruct H2 as [H1 H3].
  split; [exact H1|]. cbn [cells_size csize] in H3. rewrite Nat.add_0_r in H3. exact H3.
Qed.

(** eight bytes of anything as the word the walk stores into, and back *)
Lemma cb8_c8_26 : forall m A (j : list byte), rw_cells psegs m A [CB 8 j] ->
  rw_cells psegs m A [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk j))].
Proof.
  intros m A j H.
  assert (L : length j = 8%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.junk8_C8 j L). cbn [cells_bytes cbytes]. rewrite app_nil_r.
  reflexivity.
Qed.

Lemma c8_cb8_26 : forall m A (w : word), rw_cells psegs m A [C8 w] -> exists j, rw_cells psegs m A [CB 8 j].
Proof.
  intros m A w H. exists (cells_bytes [C8 w]).
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitW.rw_cells_as_CB m A [C8 w] 8 H eq_refl).
Qed.

(** pscratchA's first run (64 bytes) as eight words, and back *)
Lemma cb64_words26 : forall m A (j : list byte), rw_cells psegs m A [CB 64 j] ->
  exists w0 w1 w2 w3 w4 w5 w6 w7 : word,
    rw_cells psegs m A [C8 w0] /\ rw_cells psegs m (A + 8) [C8 w1] /\ rw_cells psegs m (A + 16) [C8 w2]
    /\ rw_cells psegs m (A + 24) [C8 w3] /\ rw_cells psegs m (A + 32) [C8 w4] /\ rw_cells psegs m (A + 40) [C8 w5]
    /\ rw_cells psegs m (A + 48) [C8 w6] /\ rw_cells psegs m (A + 56) [C8 w7].
Proof.
  intros m A j H.
  change 64%nat with (8 + 56)%nat in H. destruct (cb_split26 _ _ 8 56 _ H) as [H0 R0]. clear H.
  change (Z.of_nat 8) with 8 in R0.
  change 56%nat with (8 + 48)%nat in R0. destruct (cb_split26 _ _ 8 48 _ R0) as [H1 R1]. clear R0.
  change (Z.of_nat 8) with 8 in R1. replace (A + 8 + 8) with (A + 16) in R1 by lia.
  change 48%nat with (8 + 40)%nat in R1. destruct (cb_split26 _ _ 8 40 _ R1) as [H2 R2]. clear R1.
  change (Z.of_nat 8) with 8 in R2. replace (A + 16 + 8) with (A + 24) in R2 by lia.
  change 40%nat with (8 + 32)%nat in R2. destruct (cb_split26 _ _ 8 32 _ R2) as [H3 R3]. clear R2.
  change (Z.of_nat 8) with 8 in R3. replace (A + 24 + 8) with (A + 32) in R3 by lia.
  change 32%nat with (8 + 24)%nat in R3. destruct (cb_split26 _ _ 8 24 _ R3) as [H4 R4]. clear R3.
  change (Z.of_nat 8) with 8 in R4. replace (A + 32 + 8) with (A + 40) in R4 by lia.
  change 24%nat with (8 + 16)%nat in R4. destruct (cb_split26 _ _ 8 16 _ R4) as [H5 R5]. clear R4.
  change (Z.of_nat 8) with 8 in R5. replace (A + 40 + 8) with (A + 48) in R5 by lia.
  change 16%nat with (8 + 8)%nat in R5. destruct (cb_split26 _ _ 8 8 _ R5) as [H6 H7]. clear R5.
  change (Z.of_nat 8) with 8 in H7. replace (A + 48 + 8) with (A + 56) in H7 by lia.
  apply cb8_c8_26 in H0, H1, H2, H3, H4, H5, H6, H7.
  do 8 eexists. split; [exact H0|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [exact H4|]. split; [exact H5|]. split; [exact H6| exact H7].
Qed.

Lemma words_cb64_26 : forall m A (w0 w1 w2 w3 w4 w5 w6 w7 : word),
  rw_cells psegs m A [C8 w0] -> rw_cells psegs m (A + 8) [C8 w1] -> rw_cells psegs m (A + 16) [C8 w2]
  -> rw_cells psegs m (A + 24) [C8 w3] -> rw_cells psegs m (A + 32) [C8 w4] -> rw_cells psegs m (A + 40) [C8 w5]
  -> rw_cells psegs m (A + 48) [C8 w6] -> rw_cells psegs m (A + 56) [C8 w7] ->
  exists j, rw_cells psegs m A [CB 64 j].
Proof.
  intros m A w0 w1 w2 w3 w4 w5 w6 w7 H0 H1 H2 H3 H4 H5 H6 H7.
  assert (H : rw_cells psegs m A [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7]).
  { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app psegs m A [C8 w0] _)).
    split; [exact H0|]. change (Z.of_nat (cells_size [C8 w0])) with 8.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app psegs m (A + 8) [C8 w1] _)).
    split; [exact H1|]. change (Z.of_nat (cells_size [C8 w1])) with 8. replace (A + 8 + 8) with (A + 16) by lia.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app psegs m (A + 16) [C8 w2] _)).
    split; [exact H2|]. change (Z.of_nat (cells_size [C8 w2])) with 8. replace (A + 16 + 8) with (A + 24) by lia.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app psegs m (A + 24) [C8 w3] _)).
    split; [exact H3|]. change (Z.of_nat (cells_size [C8 w3])) with 8. replace (A + 24 + 8) with (A + 32) by lia.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app psegs m (A + 32) [C8 w4] _)).
    split; [exact H4|]. change (Z.of_nat (cells_size [C8 w4])) with 8. replace (A + 32 + 8) with (A + 40) by lia.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app psegs m (A + 40) [C8 w5] _)).
    split; [exact H5|]. change (Z.of_nat (cells_size [C8 w5])) with 8. replace (A + 40 + 8) with (A + 48) by lia.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app psegs m (A + 48) [C8 w6] _)).
    split; [exact H6|]. change (Z.of_nat (cells_size [C8 w6])) with 8. replace (A + 48 + 8) with (A + 56) by lia.
    exact H7. }
  eexists. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitW.rw_cells_as_CB m A _ 64 H eq_refl).
Qed.

(** a whole-granule addressable range has zero shadow *)
Lemma shz_shz0_26 : forall m P len, 0 <= P -> 0 < len -> P mod 8 = 0 -> len mod 8 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m P len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m P len.
Proof.
  intros m P len P0 L0 P8 L8 (r & LO & U). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz_last_ok in LO.
  destruct LO as [->|(R1 & R2)].
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0.
    rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz_bytes_zero by assumption. exact U.
  - exfalso. clear U. Z.div_mod_to_equations. lia.
Qed.

Section FrameAU26.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  (** the arm's write windows: the stack between ATOP and sp, or one of the three scratch runs it stores into *)
  Definition win26 (F : actxA) (iv : Z * Z) : Prop :=
    (ATOP <= fst iv /\ snd iv <= ac_sp F)
    \/ (ac_sp F + 112 <= fst iv /\ snd iv <= ac_sp F + 176)
    \/ (ac_sp F + 232 <= fst iv /\ snd iv <= ac_sp F + 240)
    \/ (ac_sp F + 360 <= fst iv /\ snd iv <= ac_sp F + 368).

  (** presFA over winArmA across such a window (ASpKitB.presFA_rf's case split) *)
  Lemma presFA_munch26 : forall F W m m' RNG st LB,
    actx_okA F -> ac_s1 F = ac_sp F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st (map to_ablock LB ++ ac_fk F) m ->
    incl (ac_lb F) LB ->
    munch W m m' -> wmono psegs m m' -> Forall (win26 F) W ->
    presFA AI F (winArmA F) m m'.
  Proof.
    intros F W m m' RNG st LB AOK S1 HP INC MU WM HW a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOPA & FKR & FKA & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR. unfold ARM_STACK_A in ALS.
    assert (CASE : (ac_sp F <= a /\ ~ winArmA F a) \/ a < ATOP).
    { unfold aclientA in HC.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      - left. split; [lia| exact H2].
      - right.
        assert (INB' : In (to_ablock b) (map to_ablock LB ++ ac_fk F)) by (apply in_or_app; left; apply in_map; apply INC; exact Hb).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INB') as (_ & _ & BB).
        destruct b as [[p A] n]. cbn in BB. unfold ab3_addr, ab3_size in Hr. cbn in Hr. lia.
      - right. pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK. lia.
      - right. destruct Hi as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1. lia.
      - right. assert (R47 : 0 <= a' < 2^47).
        { destruct Ha' as [X|(b & Hb & Hr)]; [lia|].
          pose proof (FKA _ Hb) as FK.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK. lia. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shadow_band a' R47) as (_ & SB).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in SB. lia. }
    apply outside_of26. eapply Forall_impl; [| exact HW]. intros [lo hi] HWi. cbn [fst snd]. unfold win26 in HWi.
    cbn [fst snd] in HWi. intros [X1 X2].
    destruct CASE as [[C1 C2]|C1].
    - destruct HWi as [W1|[W2|[W3|W4]]]; [lia| | |]; apply C2; unfold winArmA;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3; rewrite S1.
      + right; left; lia.
      + right; right; left; lia.
      + right; right; right; left; lia.
    - destruct HWi as [W1|[W2|[W3|W4]]]; lia.
  Qed.

  (** the slot runs lie outside every such window *)
  Lemma pslotsA_munch26 : forall F W m m', ac_s1 F = ac_sp F ->
    munch W m m' -> wmono psegs m m' -> Forall (win26 F) W -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F W m m' S1 MU WM HW (s & SC & R1 & R2 & R3 & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    exists s. split; [exact SC|]. unfold slots_cellsA.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    rewrite S1 in *.
    split; [eapply rw_cells_transport; [exact R1| exact MU| exact WM| rewrite Z1; apply disj_of26;
            eapply Forall_impl; [| exact HW]; intros [lo hi] X; unfold win26 in X; cbn [fst snd] in X |- *;
            change (Z.of_nat 112) with 112; lia]|].
    split; [eapply rw_cells_transport; [exact R2| exact MU| exact WM| rewrite Z2; apply disj_of26;
            eapply Forall_impl; [| exact HW]; intros [lo hi] X; unfold win26 in X; cbn [fst snd] in X |- *;
            change (Z.of_nat 56) with 56; lia]|].
    split; [eapply rw_cells_transport; [exact R3| exact MU| exact WM| rewrite Z3; apply disj_of26;
            eapply Forall_impl; [| exact HW]; intros [lo hi] X; unfold win26 in X; cbn [fst snd] in X |- *;
            change (Z.of_nat 120) with 120; lia]|].
    eapply rw_cells_transport; [exact R4| exact MU| exact WM| rewrite Z4; apply disj_of26;
      eapply Forall_impl; [| exact HW]; intros [lo hi] X; unfold win26 in X; cbn [fst snd] in X |- *;
      change (Z.of_nat 112) with 112; lia].
  Qed.

  (** pscratchA across such a window: the three runs it writes re-given at m', the rest kept *)
  Lemma pscratchA_munch26 : forall F W m m' (j1 j2 j3 : list byte),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    munch W m m' -> wmono psegs m m' -> Forall (win26 F) W ->
    rw_cells psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) [CB 64 j1] ->
    rw_cells psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) [CB 8 j2] ->
    rw_cells psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) [CB 8 j3] ->
    pscratchA F m -> pscratchA F m'.
  Proof.
    intros F W m m' j1 j2 j3 AOK S1 T47 MU WM HW C1' C2' C3'
      (_ & _ & _ & (j4 & C4) & (j5 & C5) & C6 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOPA & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR. unfold ARM_STACK_A in ALS.
    pose proof (FKA _ INF) as VBK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VBK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in VBK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (HA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.win_amem W).
    { eapply Forall_impl; [| exact HW]. intros [lo hi] X. unfold win26 in X. cbn [fst snd] in X |- *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO. right. lia. }
    assert (FRS : 0 <= ac_fr F < 2^47) by lia.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shadow_band (ac_fr F) FRS) as (_ & SBF).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in SBF.
    unfold pscratchA. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in *.
    split; [exists j1; exact C1'|]. split; [exists j2; exact C2'|]. split; [exists j3; exact C3'|].
    split.
    { exists j4. eapply rw_cells_transport; [exact C4| exact MU| exact WM|]. apply disj_of26.
      eapply Forall_impl; [| exact HW]. intros [lo hi] X. unfold win26 in X. cbn [fst snd cells_size csize] in X |- *.
      change (Z.of_nat (32 + 0)) with 32. lia. }
    split.
    { exists j5. eapply rw_cells_transport; [exact C5| exact MU| exact WM|]. apply disj_of26.
      eapply Forall_impl; [| exact HW]. intros [lo hi] X. unfold win26 in X. cbn [fst snd cells_size csize] in X |- *.
      change (Z.of_nat (448 + 0)) with 448. lia. }
    split.
    { eapply rw_cells_transport; [exact C6| exact MU| exact WM|].
      assert (SZ6 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) = 56)
        by (vm_compute; reflexivity).
      rewrite SZ6. apply disj_of26.
      eapply Forall_impl; [| exact HW]. intros [lo hi] X. unfold win26 in X. cbn [fst snd] in X |- *. lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shz0_munch_band; [exact Z1| exact MU| exact HA| lia| lia| lia]|].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *; eapply wr_at_transport; [exact W1| exact WM]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shz0_munch_band; [exact Z2| exact MU| exact HA| lia| lia| lia]|].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *; eapply wr_at_transport; [exact W2| exact WM]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shz0_munch_band; [exact Z3| exact MU| exact HA| lia| lia| lia]|].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *; eapply wr_at_transport; [exact W3| exact WM]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shz0_munch_band; [exact Z4| exact MU| exact HA| lia| lia| lia]|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *; eapply wr_at_transport; [exact W4| exact WM].
  Qed.
End FrameAU26.
