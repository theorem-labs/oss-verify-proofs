From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatExec SeqExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_keepWA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState DslRunD DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ArmKit25A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA ArmTopKitA A_hnslotA AKitDefs ShadowKitA LibRepA LibRepAP ArmKitM1A
  A_hgetS A_hgetS2 RelroLawsA AFpZoneA ASpKitB A8_lemA A_ksiteA A_fillF A_fillFW A_csiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_fill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_flag_specA_r2 dsl_flag_specA_r2_proof dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 zalloc_siteA_r2 note_siteA_r2 report_siteGP_r2
  acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf Require U27_ML.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A27_walkF AU_A27_lib AU_A27_mach AU_A27_model AU_A05_lib AU_A21_libF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA zt zobj).
Module W27 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A27_walkF.
Module L27 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A27_lib.
Module M27 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A27_mach.
Module D27 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A27_model.
Module L5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A05_lib.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.
Module EX := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.
Module HN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.
Module AP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.
Lemma AU27_ENTRY_arm : W27.P27_ENTRY = A_ARM_ENTRY 27.
Proof. vm_compute. reflexivity. Qed.
Lemma kind_b2zA : forall b : bool, (if b then K_ZBUF else K_RAW) = 1 + Z.b2z b.
Proof. intros [|]; reflexivity. Qed.
Lemma lengthN_natA : forall {A} (l : list A), DslBytes.lengthN l = N.of_nat (length l).
Proof. induction l as [|x t IH]; [reflexivity|]. cbn [DslBytes.lengthN length]. rewrite IH. lia. Qed.
Lemma zfirstn_allA : forall (l : list Z), zfirstn (zlength l) l = l.
Proof. intros l. unfold zfirstn, zlength. rewrite Nat2Z.id. apply firstn_all. Qed.
Section DupBig.
  Context {rc : runConstT}.
  Lemma dsl_dup_bigA : forall RESV (p : list Z) (d : DS), 65536 < zlength p ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup (amallocD RESV) Lz p 0 d = retD None d.
  Proof.
    intros RESV p d H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup. cbv zeta. rewrite lengthN_natA.
    replace ((DSL_BUF_MAX Lz <? N.of_nat (length p))%N) with true; [reflexivity|].
    symmetry. apply N.ltb_lt. change (DSL_BUF_MAX Lz) with 65536%N. unfold zlength in H. lia.
  Qed.
End DupBig.
Lemma nodup_head_notinA : forall {T} (l1 l2 l3 : list T) x y, List.NoDup (l1 ++ x :: l2 ++ l3) -> List.In y l2 -> x <> y.
Proof.
  induction l1 as [|a l1 IH]; intros l2 l3 x y ND IY E; cbn [app] in ND.
  - apply List.NoDup_cons_iff in ND. destruct ND as (NI & _). apply NI. rewrite E. apply List.in_or_app. left. exact IY.
  - apply List.NoDup_cons_iff in ND. destruct ND as (_ & ND'). exact (IH l2 l3 x y ND' IY E).
Qed.
Lemma mf_zgrant27A : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (A_zallocA.zgrantA d p t).
Proof.
  intros d p t H. unfold A_zallocA.zgrantA.
  constructor; cbn; try reflexivity; try lia; first [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.
Lemma dup_guard_falseA : forall k : nat, Z.of_nat k <= 65536 ->
  ((DSL_BUF_MAX Lz <? N.of_nat k) || (DSL_BUF_MAX Lz <? 0) || (DSL_BUF_MAX Lz <? N.of_nat k + 0))%N%bool = false.
Proof.
  intros k H. change (DSL_BUF_MAX Lz) with 65536%N.
  apply Bool.orb_false_iff; split; [apply Bool.orb_false_iff; split|]; apply N.ltb_ge; lia.
Qed.
Lemma zlength_zfirstnA : forall (l : list Z) n, 0 <= n <= zlength l -> zlength (zfirstn n l) = n.
Proof.
  intros l n H. unfold zfirstn, zlength in *. rewrite length_firstn.
  rewrite Nat2Z.inj_min, Z2Nat.id by lia. lia.
Qed.
Lemma nthN_InA : forall {A} (l : list A) n d, (N.to_nat n < length l)%nat -> In (DslBytes.nthN n l d) l.
Proof.
  induction l as [|x t IH]; intros n d H; cbn [length] in H; [lia|].
  cbn [DslBytes.nthN]. destruct (N.eqb_spec n 0) as [->|NZ]; [left; reflexivity|].
  right. apply IH. lia.
Qed.
Lemma flag_val01A : forall v P, flag_val v P = 0 \/ flag_val v P = 1.
Proof.
  intros v P. unfold flag_val. replace (Z.land (flag_bits v P) 1) with (flag_bits v P mod 2).
  - pose proof (Z.mod_pos_bound (flag_bits v P) 2 ltac:(lia)). lia.
  - symmetry. apply (Z.land_ones (flag_bits v P) 1). lia.
Qed.
Lemma slot392A : forall F (m : mem), pslotsA F m -> rw_cells psegs m (ac_s1 F + 392) [C8 (wz SHB)].
Proof.
  intros F m (sl & SC & _ & _ & _ & R4).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_skipB m _ _ 3 R4) as K.
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_takeB _ _ _ 1) in K.
  unfold ASpFrame.A_SLOT_RUN4 in K.
  match type of K with rw_cells _ _ ?A _ => replace A with (ac_s1 F + 392) in K by (cbn; lia) end.
  cbn [ASpFrame.wcells ASpFrame.slotsA_run4 map firstn skipn] in K.
  unfold slots_ctxA in SC. cbv zeta in SC. decompose [and] SC.
  match goal with H : ASpFrame.ta_shoff sl = _ |- _ => rewrite H in K end.
  exact K.
Qed.
Lemma rw_cells_CB_C1A : forall (m : mem) A n (bs : list byte) i b, rw_cells psegs m A [CB n bs] ->
  nth_error bs i = Some b -> rw_cells psegs m (A + Z.of_nat i) [C1 b].
Proof.
  intros m A n bs i b [[WF (H0 & H1 & HB)] (W0 & W1 & HW)] E.
  cbn [cells_wf cell_wf] in WF. destruct WF as [WL _].
  cbn [cells_bytes cbytes cells_size csize] in H1, HB, W1, HW. rewrite app_nil_r in H1, HB. rewrite Nat.add_0_r in W1, HW.
  assert (LT : (i < length bs)%nat) by (apply nth_error_Some; rewrite E; discriminate).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; exact I.
  - cbn [cells_bytes cbytes app length]. split; [lia|]. split; [change (Z.of_nat (length [b])) with 1; lia|]. intros k Hk.
    assert (k = 0%nat) by (change (length [b]) with 1%nat in Hk; lia). subst k. cbn [nth_error]. rewrite Z.add_0_r. rewrite <- E. apply HB. exact LT.
  - cbn [cells_size csize]. split; [lia|]. split; [lia|]. intros j Hj.
    assert (j = 0) by lia. subst j. rewrite Z.add_0_r. apply (HW (Z.of_nat i)). lia.
Qed.
Lemma nth_error_set_nth_sameA : forall {X : Type} (l : list X) i v, (i < length l)%nat -> nth_error (set_nth i l v) i = Some v.
Proof.
  intros X l i v H. rewrite (nth_error_nth' _ v) by (rewrite length_set_nth; exact H).
  rewrite nth_set_nth_same by exact H. reflexivity.
Qed.
Lemma nth_error_set_nth_otherA : forall {X : Type} (l : list X) i j v, j <> i -> nth_error (set_nth i l v) j = nth_error l j.
Proof.
  intros X l i j v H. destruct (Nat.lt_ge_cases j (length l)) as [L|G].
  - rewrite (nth_error_nth' _ v) by (rewrite length_set_nth; exact L). rewrite (nth_error_nth' l v) by exact L.
    rewrite nth_set_nth_other by exact H. reflexivity.
  - rewrite (proj2 (nth_error_None _ _)) by (rewrite length_set_nth; exact G).
    rewrite (proj2 (nth_error_None _ _)) by exact G. reflexivity.
Qed.
Lemma rw_cells_nilA : forall (m : mem) A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A H. split; [split|].
  - cbn [cells_wf]. first [exact I| constructor].
  - cbn [cells_bytes]. apply Mem.bytes_at_nil. lia.
  - cbn [cells_size]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.
Lemma rw_cells_CB_subA : forall (m : mem) A n (bs : list byte) i k, rw_cells psegs m A [CB n bs] -> (i + k <= length bs)%nat ->
  rw_cells psegs m (A + Z.of_nat i) [CB k (firstn k (skipn i bs))].
Proof.
  intros m A n bs i k [[WF BA] (W0 & W1 & HW)] LE.
  cbn [cells_wf cell_wf] in WF. destruct WF as [WL _].
  cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
  cbn [cells_size csize] in W1, HW. rewrite Nat.add_0_r in W1, HW.
  assert (LK : length (firstn k (skipn i bs)) = k) by (rewrite length_firstn, length_skipn; lia).
  assert (BS : Mem.bytes_at psegs m (A + Z.of_nat i) (firstn k (skipn i bs))).
  { rewrite <- (firstn_skipn i bs) in BA. apply Mem.bytes_at_app in BA. destruct BA as [_ B2].
    rewrite length_firstn in B2. replace (Nat.min i (length bs)) with i in B2 by lia.
    rewrite <- (firstn_skipn k (skipn i bs)) in B2. apply Mem.bytes_at_app in B2. destruct B2 as [B3 _]. exact B3. }
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite LK; reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact BS.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|]. intros j Hj.
    replace (A + Z.of_nat i + j) with (A + (Z.of_nat i + j)) by lia. apply HW. lia.
Qed.
Lemma bytes_at_spliceA : forall W (m m' : mem) a (bs mid : list byte) i,
  bytes_at psegs m a bs -> (i + length mid <= length bs)%nat ->
  bytes_at psegs m' (a + Z.of_nat i) mid -> munch W m m' ->
  disjoint_from W a (Z.of_nat i) ->
  disjoint_from W (a + Z.of_nat (i + length mid)) (Z.of_nat (length bs - (i + length mid))) ->
  bytes_at psegs m' a (firstn i bs ++ mid ++ skipn (i + length mid) bs).
Proof.
  intros W m m' a bs mid i B LE BM MU D1 D2.
  rewrite <- (firstn_skipn (i + length mid) bs) in B.
  apply Mem.bytes_at_app in B. destruct B as [B1 B2].
  rewrite length_firstn in B2. replace (Nat.min (i + length mid) (length bs)) with (i + length mid)%nat in B2 by lia.
  rewrite <- (firstn_skipn i (firstn (i + length mid) bs)) in B1. apply Mem.bytes_at_app in B1. destruct B1 as [B0 _].
  rewrite firstn_firstn in B0. replace (Nat.min i (i + length mid)) with i in B0 by lia.
  apply Mem.bytes_at_app. split.
  - eapply bytes_at_transport; [exact B0| exact MU|]. rewrite length_firstn. replace (Nat.min i (length bs)) with i by lia.
    exact D1.
  - rewrite length_firstn. replace (Nat.min i (length bs)) with i by lia.
    apply Mem.bytes_at_app. split; [exact BM|].
    replace (a + Z.of_nat i + Z.of_nat (length mid)) with (a + Z.of_nat (i + length mid)) by lia.
    eapply bytes_at_transport; [exact B2| exact MU|]. rewrite length_skipn. exact D2.
Qed.
Lemma fillDA_eqA : forall n (d : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.fillDA n d =
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list (N.to_nat n) (DState.d_rng d),
   DState.sd_rng d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_last (N.to_nat n) (DState.d_rng d))).
Proof.
  intros n d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.fillDA.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fill_bytes_post. reflexivity.
Qed.
Lemma rel_rngA : forall hpx PAY CFG (d : DS) c x, vm_rel hpx PAY CFG d c -> vm_rel hpx PAY CFG (DState.sd_rng d x) (set_rng c x).
Proof. intros hpx PAY CFG d c x R. vm_rel_from R. Qed.
Lemma wf_rngA : forall (d : DS) x, vm_wf d -> 0 <= x < 2^64 -> vm_wf (DState.sd_rng d x).
Proof. intros d x W R. destruct W; constructor; dvcbn; try assumption. Qed.
Lemma udigits_aux_length27 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length27 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length27 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length27 : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length27 (- v)). pose proof (udecZ_length27 v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hex_aux_length27 : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_length27 : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length27. reflexivity. Qed.
Lemma report_line_len27 : forall what rc p, (length what <= 64)%nat -> 1 <= zlength (report_line what rc p) <= 239.
Proof.
  intros what rc p H. unfold report_line, zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii].
  pose proof (sdecZ_length27 rc). pose proof (udecZ_length27 (Z.of_N (lengthN p))). unfold udecN. rewrite hex16_length27. lia.
Qed.
Lemma vnote_dA_keep27 : forall l (d : DS), let d' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d in
  DState.d_h d' = DState.d_h d /\ DState.d_t d' = DState.d_t d /\ DState.d_prog d' = DState.d_prog d
  /\ DState.d_pc d' = DState.d_pc d /\ DState.d_fe d' = DState.d_fe d /\ DState.d_out_bytes d' = DState.d_out_bytes d + zlength l
  /\ DState.d_arena d' = DState.d_arena d /\ DState.d_blocks d' = DState.d_blocks d.
Proof.
  intros l d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA. cbv zeta.
  destruct (DState.d_terse d); [repeat split; reflexivity|].
  destruct (262144 <? _); repeat split; reflexivity.
Qed.
Lemma mf0_hput_shape27 : forall (dA dk : DS) slot X,
  kill_frame (hclr slot (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA dA))) dk ->
  DState.d_pc dA <= DState.d_fe dA -> mf 0 dA (DState.sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  pose proof (prstep_mf _ _ (u8D_prstep dA) PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact M| | lia| lia].
  destruct M. rewrite E. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma wsr_rngA : forall RNG P n, 0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros RNG P n P0 N0 PH W. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in W.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact W| |];
    rewrite ?A_minvA.nshz_val by lia;
    unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
    rewrite ?Z.shiftr_div_pow2 by (Z.div_mod_to_equations; lia); change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.
Lemma aef_cells_zgrantA27 : forall (m : mem) (d : DS) p t,
  aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> aef_cells psegs PAEF_BLOCK PAEF_EXT m (A_zallocA.zgrantA d p t).
Proof. intros m d p t H. exact H. Qed.
Section Mutate27Core.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable HA : Z -> option Z.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepAH srep_defA srep_infA trepA tfpA HA).
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIB m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, LIB m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIB m d' ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis REPL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> LIB m b ps LA LBL -> LIB m d ps ((p, A, n) :: LA) LBL.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis AMC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.
  Hypothesis HGET2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetS2.hget_siteA_stmt2 LIB hp AI glob_shzA.
  Hypothesis ZSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zalloc_siteA_r2.zalloc_siteA_r2_stmt RESV LIB hp AI glob_shzA.
  Hypothesis NSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB hp AI glob_shzA.
  Hypothesis RSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.report_siteGP_r2_stmt LIB hp AI glob_shzA.
  Hypothesis HPUT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.hput_siteA_stmt LIB hp AI glob_shzA zkill_def zkill_inf.
  Hypothesis CLAMP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_clamp_r2A_stmt LIB hp AI glob_shzA.
  Hypothesis HEAPFK : forall L RNG st LB m p A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  #[local] Abbreviation TGTA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  Definition Qarm27 (F : actxA) (RNG : footprint) (d : DS) (m : mem) (s0 : word)
      : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' => EX.evtF psegs RNG'
      (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
         /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0
              (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 27) (fst p) (snd p)) s' RNG' ms'') ms'.
  Definition mut_joinD (kf : bool) (mode : N) (kind sn off lenr mask newn : Z) (copy' : list Z) : MD PStateA aptrA zt zobj Z :=
    bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote psa_so set_so_psa
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_line kf mode sn off lenr mask)) (fun _ =>
    bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.zreport psa_so set_so_psa (DslBytes.s "  out"%string) 0 copy') (fun _ =>
    bindD (dsl_hput Lz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.z_killD zkill_def zkill_inf) kind
             (Some (obj_of_kind kind copy')) newn) (fun _ =>
    ret DSL_OK))).
  Definition mut_tailD (kf : bool) (mode : N) (sn off len mask newn : Z) (copy : list Z) : MD PStateA aptrA zt zobj Z :=
    bindD (if (mode =? 0)%N then
             ret (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask), 0)
           else if (mode =? 2)%N then
             bindD (dsl_fill (Z.to_N (if newn - off <? len then newn - off else len))) (fun fb =>
             ret (firstn (Z.to_nat off) copy ++ fb ++ skipn (Z.to_nat (off + (if newn - off <? len then newn - off else len))) copy,
                  if newn - off <? len then newn - off else len))
           else ret (copy, len)) (fun r =>
    let '(copy', lenr) := r in
    bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote psa_so set_so_psa
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_line kf mode sn off lenr mask)) (fun _ =>
    bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.zreport psa_so set_so_psa (DslBytes.s "  out"%string) 0 copy') (fun _ =>
    bindD (dsl_hput Lz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.z_killD zkill_def zkill_inf) (1 + Z.b2z kf)
             (Some (obj_of_kind (1 + Z.b2z kf) copy')) newn) (fun _ =>
    ret DSL_OK)))).
  Lemma tail_mode1A : forall RNG kf mode sn off len mask newn copy (d : DS) s Q ms,
    (mode =? 0)%N = false -> (mode =? 2)%N = false ->
    ImplA.implMDA RNG (mut_joinD kf mode (1 + Z.b2z kf) sn off len mask newn copy d) s Q ms ->
    ImplA.implMDA RNG (mut_tailD kf mode sn off len mask newn copy d) s Q ms.
  Proof.
    intros RNG kf mode sn off len mask newn copy d s Q ms M0 M2 H. unfold mut_tailD. rewrite M0, M2. cbv iota.
    apply implMDA_bindD_cps. apply implMDA_retD'. apply EX.evtF_done. cbv beta. cbn [fst snd]. cbv iota. exact H.
  Qed.
  Lemma tail_mode0A : forall RNG kf mode sn off len mask newn copy (d : DS) s Q ms,
    (mode =? 0)%N = true ->
    ImplA.implMDA RNG (mut_joinD kf mode (1 + Z.b2z kf) sn off 0 mask newn
                         (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask)) d) s Q ms ->
    ImplA.implMDA RNG (mut_tailD kf mode sn off len mask newn copy d) s Q ms.
  Proof.
    intros RNG kf mode sn off len mask newn copy d s Q ms M0 H. unfold mut_tailD. rewrite M0. cbv iota.
    apply implMDA_bindD_cps. apply implMDA_retD'. apply EX.evtF_done. cbv beta. cbn [fst snd]. cbv iota. exact H.
  Qed.
  Lemma tail_mode2A : forall RNG kf mode sn off len mask newn copy (d : DS) s Q ms,
    (mode =? 0)%N = false -> (mode =? 2)%N = true ->
    ImplA.implMDA RNG (mut_joinD kf mode (1 + Z.b2z kf) sn off (if newn - off <? len then newn - off else len) mask newn
                         (firstn (Z.to_nat off) copy
                          ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list
                               (Z.to_nat (if newn - off <? len then newn - off else len)) (DState.d_rng d)
                          ++ skipn (Z.to_nat (off + (if newn - off <? len then newn - off else len))) copy)
                         (DState.sd_rng d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_last
                                             (Z.to_nat (if newn - off <? len then newn - off else len)) (DState.d_rng d)))) s Q ms ->
    ImplA.implMDA RNG (mut_tailD kf mode sn off len mask newn copy d) s Q ms.
  Proof.
    intros RNG kf mode sn off len mask newn copy d s Q ms M0 M2 H. unfold mut_tailD. rewrite M0, M2. cbv iota.
    apply implMDA_bindD_cps.
    eapply (implMDA_run_bind RNG _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.fillDA _));
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.dsl_fill_runA|].
    rewrite fillDA_eqA, Z_N_nat. cbv beta. cbn [fst snd].
    apply implMDA_retD'. apply EX.evtF_done. cbv beta. cbn [fst snd]. cbv iota. exact H.
  Qed.
  Definition mut27_join_stmt : Prop :=
    forall F RNG (d : DS) (m : mem) (s0 : word)
           RNGj (dj : DS) (sj : PStateA) (mj : mem) (cj : vmc) (LA0 LBLj : list ablk3) (errvj : word)
           (FRj : bvmap 5 word) (fcj : bv 32) (kf : bool) (mode : N) (sn off ln lenr mask newn A : Z) (p : aptrA)
           (ar : list (aptrA * Z)) (copy' : list Z) (j0 : list byte) (w144 w152 : word) (j24 : list byte)
           (m0 : mem) (d0 : DS) (ps0 : list Z) (LBL0 : list ablk3) (k : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word),
      actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
      DState.d_n_ok d < DState.d_budget d -> DState.d_n_liberr d < DState.d_budget d -> DState.d_n_skip d < DState.d_budget d ->
      DState.d_out_bytes d + ARM_OUT_MAX < 2 ^ 62 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNGj -> fpA F RNGj ->
      MemInvAo LIB hp AI glob_shzA F RNGj dj sj mj cj ((p, A, 16 + newn) :: LA0) LBLj errvj -> dinv dj ->
      0 <= k -> 239 * (k + 2) <= ARM_OUT_MAX -> mf k d dj ->
      pslotsA F mj -> L27.pscr27A F mj j0 w144 w152 (wz (Z.b2z kf)) (wz (1 + Z.b2z kf)) (wz off) (wz (Z.of_N 27)) (wz sn) j24 ->
      presFA AI F (winArmA F) m mj -> frm0 fcj -> 0 < Z.of_nat (length (DState.d_prog dj)) ->
      (mode < 3)%N -> 0 < sn < 2^64 -> 0 <= off < sn -> 0 <= ln < 2^64 -> ((mode = 2)%N -> ln = lenr) ->
      1 <= mask <= 255 -> 1 <= newn <= 65536 ->
      DState.d_arena dj = (p, 16 + newn) :: ar -> mv_arena cj = A ->
      Forall (fun b => 0 <= b < 256) copy' -> zlength copy' = newn -> bytes_at psegs mj (A + 16) (to_bytes copy') ->
      (forall (j : N) (ob : zobj), (j < 16)%N -> h_p (nthN j (d_h dj) h_empty) = Some ob -> lib_payload (Some ob) = true ->
          ~ (mv_arena cj <= nthN j (pws cj) 0 < mv_arena cj + (16 + newn))) ->
      (4 <= length ar)%nat ->
      (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h dj) h_empty) <> None -> nthN j (pws cj) 0 <> mv_arena cj + 16) ->
      LIB m0 d0 ps0 LA0 LBL0 -> DState.d_t d0 = DState.d_t dj ->
      EX.evtF psegs RNGj
        (fun ms' => ImplA.implMDA RNGj (mut_joinD kf mode (1 + Z.b2z kf) sn off lenr mask newn copy' dj) sj (Qarm27 F RNG d m s0) ms')
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz ln) (wz mask) (wz (A + 16)) (wz newn) (wz (Z.of_N 27)) (wz (shadow_of (ac_fr F))) (wz (Z.of_N mode)) x25
                 (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
            FRj (wz W27.P27_J) fcj None mj (seg_rom psegs)).
  Lemma mut27_okA : forall F RNG (d : DS) (m : mem) (s0 : word) RNG' (d' : DS) (s' : PStateA) (m' : mem) (c' : vmc)
      (FR' : bvmap 5 word) (fc' : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
    AP.acct_preA LIB hp AI glob_shzA F RNG' 27 d d' m m' s' c' 0 fc' ->
    EX.evtF psegs RNG' (fun ms' => ImplA.implMDA RNG' (retD DSL_OK d') s' (Qarm27 F RNG d m s0) ms')
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 (wz (Z.of_N 27)) (wz (shadow_of (ac_fr F))) x24 x25 (wz (V_A F)) (wz (V_A F + 576))
               x28 x29 x30 x31)
          FR' (wz W27.P27_RET_HPUT) fc' None m' (seg_rom psegs)).
  Proof.
    intros until x31. intros FK PRE.
    pose proof PRE as (AOK & S1SP & SLT & FP' & _ & _ & _ & _ & _ & MC' & PSL' & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_A in ALS.
    pose proof FP' as (FSTK' & _).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG' d' s' m' c') MC') as (LA' & LBL' & errv' & MO').
    pose proof MO' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI' & _).
    eapply (W27.au27_ok FR' fc' _ RNG' m' (ac_s1 F) (wz (ac_fr F + 160)));
      [ lia | lia | exact MI' | exact (L5.slot368A F m' PSL') | eapply EX.rng_sub; [exact FSTK'| lia| lia] | ].
    apply EX.evtF_done. cbv beta.
    apply implMDA_retD'. apply EX.evtF_done. unfold Qarm27. cbv beta. cbn [fst snd].
    replace (wz W27.P27_ACCT) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP)
      by (apply bv_eq; vm_compute; reflexivity).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_OK with (Z.min 0 2).
    eapply EX.evtF_mono; [| intros ms'' H''; split; [exact FK| exact H'']].
    eapply (CLAMP LR_FRAMEc LR_VM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS)
              F RNG' 27%N d d' m m' s' c' 0); [lia| exact PRE].
  Qed.
  Definition mut27_hput_stmt : Prop :=
    forall F RNG (d : DS) (m : mem) (s0 : word)
           RNGr (dr : DS) (sr : PStateA) (mr : mem) (cr : vmc) (LA0 LBLr : list ablk3) (errvr : word)
           (FRr : bvmap 5 word) (fcr : bv 32) (kf : bool) (newn A : Z) (p : aptrA) (ar : list (aptrA * Z)) (copy : list Z)
           (j0 : list byte) (w144 w152 w232 w360 w504 : word) (j24 : list byte)
           (m0 : mem) (d0 : DS) (ps0 : list Z) (LBL0 : list ablk3) (k : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x25 x28 x29 x30 x31 : word),
      actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
      DState.d_n_ok d < DState.d_budget d -> DState.d_n_liberr d < DState.d_budget d -> DState.d_n_skip d < DState.d_budget d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNGr -> fpA F RNGr ->
      MemInvAo LIB hp AI glob_shzA F RNGr dr sr mr cr ((p, A, 16 + newn) :: LA0) LBLr errvr -> dinv dr ->
      0 < Z.of_nat (length (DState.d_prog dr)) ->
      0 <= k -> 239 * k <= ARM_OUT_MAX -> mf k d dr ->
      pslotsA F mr -> L27.pscr27A F mr j0 w144 w152 (wz (Z.b2z kf)) (wz (1 + Z.b2z kf)) w232 w360 w504 j24 ->
      presFA AI F (winArmA F) m mr -> frm0 fcr ->
      1 <= newn <= 65536 ->
      DState.d_arena dr = (p, 16 + newn) :: ar -> mv_arena cr = A ->
      Forall (fun b => 0 <= b < 256) copy -> zlength copy = newn -> bytes_at psegs mr (A + 16) (to_bytes copy) ->
      (forall (j : N) (ob : zobj), (j < 16)%N -> h_p (nthN j (d_h dr) h_empty) = Some ob -> lib_payload (Some ob) = true ->
          ~ (mv_arena cr <= nthN j (pws cr) 0 < mv_arena cr + (16 + newn))) ->
      (4 <= length ar)%nat ->
      (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h dr) h_empty) <> None -> nthN j (pws cr) 0 <> mv_arena cr + 16) ->
      LIB m0 d0 ps0 LA0 LBL0 -> DState.d_t d0 = DState.d_t dr ->
      EX.evtF psegs RNGr
        (fun ms' => ImplA.implMDA RNGr
           (bindD (dsl_hput Lz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.z_killD zkill_def zkill_inf) (1 + Z.b2z kf)
                     (Some (obj_of_kind (1 + Z.b2z kf) copy)) newn) (fun _ => ret DSL_OK) dr) sr (Qarm27 F RNG d m s0) ms')
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 (wz (A + 16)) (wz newn) (wz (Z.of_N 27)) (wz (shadow_of (ac_fr F))) x24 x25
                 (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
            FRr (wz W27.P27_RET_REP) fcr None mr (seg_rom psegs)).
  Lemma mut27_hputA : mut27_hput_stmt.
  Proof.
    intros F RNG d m s0 RNGr dr sr mr cr LA0 LBLr errvr FRr fcr kf newn A p ar copy j0 w144 w152 w232 w360 w504 j24
           m0 d0 ps0 LBL0 k x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x25 x28 x29 x30 x31
           AOK S1SP SLT NOK NLE NSK FK FP MO DI PLP K0 KB MF PSL PS PRA FRM NR EA MA CPB CPL BQ HAL1 AL4 HAL2 LRO ET0.
    pose proof (actx_okA_site F AOK) as ASITE.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). pose proof (@ATOP_lo rc) as AL.
    pose proof MO as (V & REL & WF & CH & SCR & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    assert (SLT47 : ac_s1 F + 536 <= 2^47) by (clear - SLT TOP47; lia).
    pose proof (proj1 (ArmTopKitA.v_below_spA F AOK)) as VBS.
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA in Hw; clear - Ha Hw VBS S1SP; lia).
    unfold ARM_STACK_A in ALS.
    pose proof PS as (_ & _ & _ & _ & Y168 & _).
    pose proof FP as (FSTK & _).
    assert (RX168 : EX.rng RNGr (ac_s1 F + 168) 8) by (eapply EX.rng_sub; [exact FSTK| clear - S1SP ALS ALO AL; lia| clear - SLT; lia]).
    assert (SP16 : ac_sp F mod 16 = 0) by (rewrite <- S1SP; clear - A32 S1SP; Z.div_mod_to_equations; lia).
    pose proof (vw_cur _ WF) as (_ & PCr & _).
    eapply (W27.au27_hput FRr fcr _ RNGr mr (ac_s1 F) (V_A F) (wz (1 + Z.b2z kf)));
      [ clear - A32 ALO ALS AL S1SP; lia | clear - SLT TOP47; lia | exact MI | exact Y168 | exact RX168 | ].
    apply EX.evtF_done.
    apply implMDA_bindD_cps.
    replace (wz (A + 16)) with (wz (mv_arena cr + 16)) by (rewrite MA; reflexivity).
    rewrite <- CPL.
    eapply IK.implMDA_mono.
    { eapply (HPUT F RNGr dr sr mr cr ((p, A, 16 + newn) :: LA0) LBLr errvr (1 + Z.b2z kf) (obj_of_kind (1 + Z.b2z kf) copy) copy
                p (16 + newn) ar m0 d0 ps0 LBL0 (ac_sp F) []).
      - exact ASITE.
      - exact FP.
      - exact MO.
      - exact DI.
      - unfold zlength. exact PLP.
      - apply rw_cells_nilA. clear - A32 ALO ALS AL AB47 AAB S1SP. lia.
      - cbn [cells_size]. clear. lia.
      - exact SP16.
      - unfold KILL_STACK_A, ARM_STACK_A. clear. lia.
      - destruct kf; unfold obj_of_kind, K_RAW, K_ZBUF; cbn; [right| left]; split; reflexivity.
      - exact CPB.
      - exact EA.
      - clear - CPL. lia.
      - rewrite MA. exact BQ.
      - exact HAL1.
      - exact AL4.
      - exact HAL2.
      - exact LRO.
      - exact ET0.
      - unfold W27.P27_RET_HPUT. vm_compute. reflexivity.
      - exact FRM. }
    cbv beta. intros [slot d'] s' RNG' ms' (FPK' & PO).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.hputA_postA in PO. cbv beta iota in PO.
    destruct PO as (ra' & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & FR' & fc' & m'
                    & dk & c' & -> & FC' & MC' & FRC' & PR' & Eslot & KFR & DIK & Ed' & DI' & WMh).
    assert (MF' : mf k d d').
    { rewrite Ed'. replace k with (k + 0) by (clear; lia).
      eapply mf_trans; [exact MF| exact (mf0_hput_shape27 dr dk slot _ KFR PCr)| clear - K0; lia| clear; lia]. }
    pose proof (AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNGr RNG' RNG' _ s' m' _ ASITE MC' FPK' FP) as FP'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FK FPK') as FK'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) mr m' S1SP SLT47 NWs PR' PSL)
      as PSL'.
    pose proof (L27.pscr27_keepA AI F mr m' _ _ _ _ _ _ _ _ _ AOK S1SP SLT47 PR' PS) as PS'.
    assert (PRA' : presFA AI F (winArmA F) m m').
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PRA|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PR'].
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W27.P27_RET_HPUT) by (unfold W27.P27_RET_HPUT; cbn; lia).
    cbv beta. cbn [fst snd].
    apply A_zallocA.implMDA_prefix.
    eapply (mut27_okA F RNG d m s0 RNG' d' s' m' c' FR' fc'); [exact FK'|].
    split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP'|].
    split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [clear; lia|]. split; [cbn; clear; lia|].
    split; [exact MC'|]. split; [exact PSL'|]. split; [eapply L27.pscratch_of27A; exact PS'|].
    split; [exact PRA'|]. split; [exact DI'|].
    split; [exact (mf_arm_frame k d d' MF' KB)| exact FC'].
  Qed.
  Lemma mut27_joinA : mut27_join_stmt.
  Proof.
    intros F RNG d m s0 RNGj dj sj mj cj LA0 LBLj errvj FRj fcj kf mode sn off ln lenr mask newn A p ar copy j0 w144 w152 j24
           m0 d0 ps0 LBL0 k x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31
           AOK S1SP SLT NOK NLE NSK OB62 FK FP MO DI K0 KB MF PSL PS PRA FRM PLP M3 SNR OFR LNR ELN MKR NR EA MA CPB CPL BQ
           HAL1 AL4 HAL2 LRO ET0.
    pose proof (actx_okA_site F AOK) as ASITE.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & AMVa & VIMa & VAB
                       & SMF0 & SMF2 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MO as (V & REL & WF & CH & SCR & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & AFK1 & AFK2).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AFK1.
    assert (SLT47 : ac_s1 F + 536 <= 2^47) by (clear - SLT TOP47; lia).
    pose proof (proj1 (ArmTopKitA.v_below_spA F AOK)) as VBS.
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA in Hw; clear - Ha Hw VBS S1SP; lia).
    unfold ARM_STACK_A in ALS.
    destruct VFK as (cf & INF & VSZ).
    set (t := 16 + newn) in *.
    assert (NWBLK : forall b, In b ((p, A, t) :: LA0) -> forall a n, ab3_addr b <= a -> a + n <= ab3_addr b + ab3_size b ->
                    0 <= n -> disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA F (ac_sp F)) a n).
    { intros b Hb a n B1 B2 N0.
      assert (HbL : In b (ac_lb F ++ ((p, A, t) :: LA0) ++ LBLj)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (A_minvA.blkA_range AI _ _ _ F _ LBLj mj b HP HbL) as (Rb1 & Rb2 & Rb3).
      pose proof (A_minvA.In_LBa_l _ _ _ _ HbL) as HbA.
      destruct b as [[pb Ab] tb].
      pose proof (HEAPFK _ _ _ _ _ pb Ab tb HP HbA) as FKb.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP HbA
                    (A_minvA.In_LBa_fk F _ LBLj _ INF) ltac:(unfold to_ablock; discriminate)) as VBb.
      unfold ab3_addr, ab3_size, to_ablock in *. cbn [fst snd] in *.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VBb.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Rb1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
      cbn [disjoint_from]. rewrite !A_minvA.shadow_of_div.
      unfold SHB, V_A, A_V_OFF, A_V_SIZE in *.
      clear - Rb1 Rb3 B1 B2 N0 FKb VBb VSZ AFK1 AFK2 AL AH ALO ALS AAB AB47.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (CHKEEP : forall m1 m2 head ar', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA F (ac_sp F)) m1 m2 ->
                     wmono psegs m1 m2 -> arena_chain psegs m1 head ar' ((p, A, t) :: LA0) ->
                     arena_chain psegs m2 head ar' ((p, A, t) :: LA0)).
    { intros m1 m2 head ar' MUx WMx CHx. eapply A_sitesA.arena_chain_keepA; [| exact CHx].
      intros b A0 cs Hb B1 B2 RCb. eapply rw_cells_transport; [exact RCb| exact MUx| exact WMx|].
      apply (NWBLK b Hb A0 _ B1 B2). clear. lia. }
    assert (COPYW : disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA F (ac_sp F))
                      (A + 16) (Z.of_nat (length (to_bytes copy)))).
    { apply (NWBLK (p, A, t) (or_introl eq_refl)); unfold ab3_addr, ab3_size; cbn [fst snd];
        unfold to_bytes; rewrite ?length_map; unfold zlength in CPL; unfold t; clear - CPL; lia. }
    pose proof PS as (_ & Y144 & Y152 & Y160 & Y168 & Y232 & Y360 & Y504 & _).
    pose proof FP as (FSTK & _).
    assert (RX160 : EX.rng RNGj (ac_s1 F + 160) 8) by (eapply EX.rng_sub; [exact FSTK| clear - S1SP ALS ALO AL; lia| clear - SLT; lia]).
    assert (RX504 : EX.rng RNGj (ac_s1 F + 504) 8) by (eapply EX.rng_sub; [exact FSTK| clear - S1SP ALS ALO AL; lia| clear - SLT; lia]).
    assert (RX232 : EX.rng RNGj (ac_s1 F + 232) 8) by (eapply EX.rng_sub; [exact FSTK| clear - S1SP ALS ALO AL; lia| clear - SLT; lia]).
    assert (SP16 : ac_sp F mod 16 = 0) by (rewrite <- S1SP; clear - A32 S1SP; Z.div_mod_to_equations; lia).
    pose proof (vw_cur _ WF) as (_ & PCj & _).
    pose proof (mf_out_bytes _ _ _ MF) as MOB.
    assert (OBj : DState.d_out_bytes dj + 239 * 2 < 2^63) by (clear - MOB OB62 KB K0; lia).
    assert (LNL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_line kf mode sn off lenr mask
                  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_line kf mode sn off ln mask).
    { destruct (N.eqb_spec mode 2) as [E|E]; [rewrite (ELN E); reflexivity|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_line. rewrite (proj2 (N.eqb_neq _ _) E). reflexivity. }
    eapply (W27.au27_note FRj fcj _ RNGj mj (ac_s1 F) (V_A F) (Z.b2z kf) (Z.of_N mode) sn off ln (wz mask));
      [ clear - A32 ALO ALS AL S1SP; lia | clear - SLT TOP47; lia | destruct kf; [right| left]; reflexivity
      | clear - M3; lia | exact LNR | exact MI | exact Y160 | exact Y504 | exact Y232 | exact RX160 | exact RX504 | exact RX232 | ].
    apply EX.evtF_done.
    unfold mut_joinD.
    apply implMDA_bindD_cps.
    eapply IK.implMDA_mono.
    { eapply (NSITE F RNGj dj sj mj cj OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_fmt
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_line kf mode sn off lenr mask)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_args kf (Z.of_N mode) sn off ln mask)
                W27.P27_FMT (ac_sp F) []).
      - exact ASITE.
      - exact FP.
      - exact (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNGj dj sj mj cj) (ex_intro _ _ (ex_intro _ LBLj (ex_intro _ errvj MO)))).
      - exact SMF0.
      - exact SMF3.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A. clear. lia.
      - unfold zlength. cbn [length Z.of_nat]. clear. lia.
      - exact SP16.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s map concat app].
        apply Mem.bytes_at_nil. clear - A32 ALO ALS AL AB47 AAB S1SP. lia.
      - unfold W27.P27_FMT. exact L27.mut_fmt_staticA.
      - exact (L27.mut_args_staticA kf (Z.b2z kf) (Z.of_N mode) sn off ln mask eq_refl ltac:(clear - M3; lia) SNR OFR LNR MKR).
      - rewrite LNL.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_renders kf (Z.of_N mode) sn off ln mask
                      ltac:(clear - M3; lia) SNR OFR LNR MKR) as RR.
        rewrite N2Z.id in RR. exact RR.
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_fp_calls kf (Z.of_N mode) sn off ln mask).
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_line_len kf mode sn off lenr mask).
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_line_bytes kf mode sn off lenr mask).
      - clear - OBj. lia.
      - exact FRM. }
    cbv beta. intros [[] d1] s1 RNG1 ms1 (FPK1 & PO1).
    destruct PO1 as (n0 & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR1 & fc1 & m1 & ->
                     & FC1 & Ed1 & MC1 & PR1 & MU1 & WM1 & KP1).
    cbn [fst snd] in Ed1 |- *. subst d1.
    set (l1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_line kf mode sn off lenr mask) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_line_len kf mode sn off lenr mask).
    pose proof (vnote_dA_keep27 l1 dj) as (K1H & K1T & K1P & K1PC & K1FE & K1O & K1A & K1B). cbv zeta in K1H, K1T, K1P, K1PC, K1FE, K1O, K1A, K1B.
    set (d16 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l1 dj) in *.
    set (c16 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 cj l1
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted cj (zlength l1))) in *.
    assert (DI16 : dinv d16).
    { subst d16. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l1 dj) with (vnote_d true l1 dj).
      apply vnote_d_dinv; [clear - LL1; lia| clear - OBj; lia| exact DI]. }
    assert (MF16 : mf (k + 1) d d16).
    { eapply mf_trans; [exact MF| | exact K0| clear; lia].
      subst d16. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l1 dj) with (vnote_d true l1 dj).
      apply vnote_d_mf; [clear - LL1; lia| exact PCj]. }
    assert (EC16 : mv_arena c16 = mv_arena cj /\ pws c16 = pws cj)
      by (subst c16; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc; destruct cj; split; reflexivity).
    destruct EC16 as (EMA16 & EPW16).
    pose proof (AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNGj RNG1 RNG1 _ s1 m1 _ ASITE MC1 FPK1 FP) as FP16.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FK FPK1) as FK16.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d16 s1 m1 c16) MC1) as (LA1 & LBL1 & errv1 & MO1).
    pose proof MO1 as (_ & _ & _ & CH1 & _).
    assert (CHo1 : arena_chain psegs m1 (mv_arena c16) (DState.d_arena d16) ((p, A, t) :: LA0)).
    { rewrite EMA16, K1A. exact (CHKEEP mj m1 _ _ MU1 WM1 CH). }
    pose proof (arena_chain_uniqHA _ _ _ _ _ CH1 CHo1) as ELA1. subst LA1.
    pose proof MO1 as (_ & _ & _ & _ & _ & HP1 & _).
    assert (BQ16 : bytes_at psegs m1 (A + 16) (to_bytes copy)) by (eapply bytes_at_transport; [exact BQ| exact MU1| exact COPYW]).
    assert (HB1 : In (to_ablock (p, A, t)) (LBa F ((p, A, t) :: LA0) LBL1))
      by (apply A_minvA.In_LBa_l; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ p A t (A + 16) newn HP1 HB1 ltac:(clear; lia)
                ltac:(clear; unfold t; lia) ltac:(clear - NR; lia)) as (SHQ1 & _ & RQ1 & WSQ1).
    assert (HbL0 : In (p, A, t) (ac_lb F ++ ((p, A, t) :: LA0) ++ LBLj))
      by (apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    pose proof (A_minvA.blkA_range AI _ _ _ F _ LBLj mj (p, A, t) HP HbL0) as (R1 & R2 & R3).
    unfold ab3_addr, ab3_size in R1, R2, R3. cbn [fst snd] in R1, R2, R3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1.
    apply A_zallocA.implMDA_prefix.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W27.P27_RET_NOTE) by (unfold W27.P27_RET_NOTE; cbn; lia).
    eapply (W27.au27_rep FR1 fc1 _ RNG1 m1 (V_A F)).
    apply EX.evtF_done.
    apply implMDA_bindD_cps.
    replace (wz newn) with (wz (zlength copy)) by (rewrite CPL; reflexivity).
    eapply IK.implMDA_mono.
    { eapply (RSITE F RNG1 d16 s1 m1 c16 (DslBytes.s "  out"%string) copy W27.P27_OUT (A + 16) 0 (ac_sp F) (wz 0)).
      - exact ASITE.
      - exact FP16.
      - exact MC1.
      - exact SMF0.
      - exact SMF3.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A. clear. lia.
      - clear. lia.
      - exact SP16.
      - unfold W27.P27_OUT. vm_compute. reflexivity.
      - vm_compute. discriminate.
      - clear. lia.
      - vm_compute. reflexivity.
      - exact CPB.
      - exact BQ16.
      - rewrite CPL. exact SHQ1.
      - clear - R1. lia.
      - rewrite CPL. clear - R3 AH. unfold t in *. lia.
      - left. rewrite CPL. clear - R3 ALO AL. unfold t in *. lia.
      - rewrite CPL. exact RQ1.
      - rewrite CPL. apply wsr_rngA; [clear - R1; lia| clear - NR; lia| clear - R3 AH; unfold t in *; lia| exact WSQ1].
      - rewrite K1O. clear - OBj LL1. lia.
      - exact FC1. }
    cbv beta. intros [[] d2] s2 RNG2 ms2 (FPK2 & PO2).
    destruct PO2 as (n0' & n1' & n2' & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & n3' & n4' & n5' & n6' & FR2 & fc2 & m2 & ->
                     & FC2 & Ed2 & MC2 & PR2 & MU2 & WM2 & KP2).
    cbn [fst snd] in Ed2 |- *. subst d2.
    set (l2 := report_line (DslBytes.s "  out"%string) 0 copy) in *.
    assert (LL2 : 1 <= zlength l2 <= 239) by (subst l2; apply report_line_len27; cbn; clear; lia).
    pose proof (vnote_dA_keep27 l2 d16) as (K2H & K2T & K2P & K2PC & K2FE & K2O & K2A & K2B). cbv zeta in K2H, K2T, K2P, K2PC, K2FE, K2O, K2A, K2B.
    set (d17 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l2 d16) in *.
    set (c17 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 c16 l2
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted c16 (zlength l2))) in *.
    assert (PC16 : DState.d_pc d16 <= DState.d_fe d16) by (rewrite K1PC, K1FE; exact PCj).
    assert (DI17 : dinv d17).
    { subst d17. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l2 d16) with (vnote_d true l2 d16).
      apply vnote_d_dinv; [exact (proj2 LL2)| rewrite K1O; clear - OBj LL1; lia| exact DI16]. }
    assert (MF17 : mf (k + 2) d d17).
    { replace (k + 2) with ((k + 1) + 1) by (clear; lia).
      eapply mf_trans; [exact MF16| | clear - K0; lia| clear; lia].
      subst d17. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l2 d16) with (vnote_d true l2 d16).
      apply vnote_d_mf; [exact (proj2 LL2)| exact PC16]. }
    assert (EC17 : mv_arena c17 = mv_arena c16 /\ pws c17 = pws c16)
      by (subst c17; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc; destruct c16; split; reflexivity).
    destruct EC17 as (EMA17 & EPW17).
    pose proof (AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG1 RNG2 RNG2 _ s2 m2 _ ASITE MC2 FPK2 FP16) as FP17.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FK16 FPK2) as FK17.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG2 d17 s2 m2 c17) MC2) as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (_ & _ & _ & CH2 & _).
    assert (CHo2 : arena_chain psegs m2 (mv_arena c17) (DState.d_arena d17) ((p, A, t) :: LA0)).
    { rewrite EMA17, K2A. pose proof MO1 as (_ & _ & _ & CH1' & _). exact (CHKEEP m1 m2 _ _ MU2 WM2 CH1'). }
    pose proof (arena_chain_uniqHA _ _ _ _ _ CH2 CHo2) as ELA2. subst LA2.
    assert (BQ17 : bytes_at psegs m2 (A + 16) (to_bytes copy)) by (eapply bytes_at_transport; [exact BQ16| exact MU2| exact COPYW]).
    assert (PR12 : presFA AI F (winVA F) mj m2)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PR1| exact PR2]).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) mj m2 S1SP SLT47 NWs PR12 PSL)
      as PSL2.
    pose proof (L27.pscr27_keepA AI F mj m2 _ _ _ _ _ _ _ _ _ AOK S1SP SLT47 PR12 PS) as PS2.
    assert (PRA2 : presFA AI F (winArmA F) m m2).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PRA|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PR12].
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
    apply A_zallocA.implMDA_prefix.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W27.P27_RET_REP) by (unfold W27.P27_RET_REP; cbn; lia).
    replace (wz (zlength copy)) with (wz newn) by (rewrite CPL; reflexivity).
    eapply (mut27_hputA F RNG d m s0 RNG2 d17 s2 m2 c17 LA0 LBL2 errv2 FR2 fc2 kf newn A p ar copy j0 _ _ _ _ _ j24
              m0 d0 ps0 LBL0 (k + 2)).
    - exact AOK.
    - exact S1SP.
    - exact SLT.
    - exact NOK.
    - exact NLE.
    - exact NSK.
    - exact FK17.
    - exact FP17.
    - exact MO2.
    - exact DI17.
    - rewrite K2P, K1P. exact PLP.
    - clear - K0. lia.
    - exact KB.
    - exact MF17.
    - exact PSL2.
    - exact PS2.
    - exact PRA2.
    - exact FC2.
    - exact NR.
    - rewrite K2A, K1A. exact EA.
    - rewrite EMA17, EMA16. exact MA.
    - exact CPB.
    - exact CPL.
    - exact BQ17.
    - intros j ob J HO PL. rewrite EMA17, EMA16, EPW17, EPW16. rewrite K2H, K1H in HO. exact (HAL1 j ob J HO PL).
    - exact AL4.
    - intros j J HN. rewrite EMA17, EMA16, EPW17, EPW16. rewrite K2H, K1H in HN. exact (HAL2 j J HN).
    - exact LRO.
    - rewrite K2T, K1T. exact ET0.
  Qed.
  Definition mut27_flip_stmt : Prop :=
    forall F RNG (d : DS) (m : mem) (s0 : word)
           RNGj (dj : DS) (sj : PStateA) (mj : mem) (cj : vmc) (LA0 LBLj : list ablk3) (errvj : word)
           (FRj : bvmap 5 word) (fcj : bv 32) (kf : bool) (mode : N) (sn off ln mask newn A : Z) (p : aptrA)
           (ar : list (aptrA * Z)) (copy : list Z) (j0 : list byte) (w144 w152 : word) (j24 : list byte)
           (db : DS) (k : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word),
      actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
      DState.d_n_ok d < DState.d_budget d -> DState.d_n_liberr d < DState.d_budget d -> DState.d_n_skip d < DState.d_budget d ->
      DState.d_out_bytes d + ARM_OUT_MAX < 2 ^ 62 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNGj -> fpA F RNGj ->
      MemInvAo LIB hp AI glob_shzA F RNGj dj sj mj cj ((p, A, 16 + newn) :: LA0) LBLj errvj -> dinv dj ->
      0 <= k -> 239 * (k + 2) <= ARM_OUT_MAX -> mf k d dj ->
      pslotsA F mj -> L27.pscr27A F mj j0 w144 w152 (wz (Z.b2z kf)) (wz (1 + Z.b2z kf)) (wz off) (wz (Z.of_N 27)) (wz sn) j24 ->
      presFA AI F (winArmA F) m mj -> frm0 fcj -> 0 < Z.of_nat (length (DState.d_prog dj)) ->
      mode = 0%N -> 0 < sn < 2^64 -> 0 <= off < sn -> off < newn -> 0 <= ln < 2^64 -> 1 <= mask <= 255 -> 1 <= newn <= 65536 ->
      DState.d_arena dj = (p, 16 + newn) :: ar -> mv_arena cj = A ->
      Forall (fun b => 0 <= b < 256) copy -> zlength copy = newn ->
      rw_cells psegs mj (A + 16) [CB (Z.to_nat newn) (to_bytes copy)] ->
      (forall (j : N) (ob : zobj), (j < 16)%N -> h_p (nthN j (d_h dj) h_empty) = Some ob -> lib_payload (Some ob) = true ->
          ~ (mv_arena cj <= nthN j (pws cj) 0 < mv_arena cj + (16 + newn))) ->
      (4 <= length ar)%nat ->
      (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h dj) h_empty) <> None -> nthN j (pws cj) 0 <> mv_arena cj + 16) ->
      LIB mj db (pws cj) LA0 LBLj -> arena_blocks_ofA db LA0 ->
      DState.d_h dj = DState.d_h db -> DState.d_t dj = DState.d_t db -> DState.d_blocks dj = DState.d_blocks db ->
      ar = DState.d_arena db ->
      EX.evtF psegs RNGj
        (fun ms' => ImplA.implMDA RNGj (mut_joinD kf mode (1 + Z.b2z kf) sn off 0 mask newn
                      (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask)) dj) sj (Qarm27 F RNG d m s0) ms')
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz ln) (wz mask) (wz (A + 16)) (wz newn) (wz (Z.of_N 27)) (wz (shadow_of (ac_fr F))) (wz (Z.of_N mode)) x25
                 (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
            FRj (wz W27.P27_FLIP) fcj None mj (seg_rom psegs)).
  Lemma mut27_flipA : mut27_flip_stmt.
  Proof.
    intros F RNG d m s0 RNGj dj sj mj cj LA0 LBLj errvj FRj fcj kf mode sn off ln mask newn A p ar copy j0 w144 w152 j24 db k
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31
           AOK S1SP SLT NOK NLE NSK OB62 FK FP MO DI K0 KB MF PSL PS PRA FRM PLP M0 SNR OFR OFN LNR MKR NR EA MA CPB CPL CBQ
           HAL1 AL4 HAL2 LRO ABO EH ET EB EAR.
    pose proof (actx_okA_site F AOK) as ASITE.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    assert (SLT47 : ac_s1 F + 536 <= 2^47) by (clear - SLT TOP47; lia).
    pose proof (proj1 (ArmTopKitA.v_below_spA F AOK)) as VBS.
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA in Hw; clear - Ha Hw VBS S1SP; lia).
    unfold ARM_STACK_A in ALS.
    set (t := 16 + newn) in *.
    assert (HbL : In (p, A, t) (ac_lb F ++ ((p, A, t) :: LA0) ++ LBLj))
      by (apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    pose proof (A_minvA.blkA_range AI _ _ _ F ((p, A, t) :: LA0) LBLj mj (p, A, t) HP HbL) as (R1 & R2 & R3).
    unfold ab3_addr, ab3_size in R1, R2, R3. cbn [fst snd] in R1, R2, R3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1.
    assert (HB : In (to_ablock (p, A, t)) (LBa F ((p, A, t) :: LA0) LBLj)) by (apply A_minvA.In_LBa_l; exact HbL).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ p A t (A + 16) newn HP HB ltac:(clear; lia)
                ltac:(clear; unfold t; lia) ltac:(clear - NR; lia)) as (SHQ & _ & RQ & WSQ).
    assert (LTB : length (to_bytes copy) = Z.to_nat newn) by (unfold to_bytes; rewrite length_map; unfold zlength in CPL; lia).
    destruct (nth_error (to_bytes copy) (Z.to_nat off)) as [bx|] eqn:NBX;
      [| apply nth_error_None in NBX; clear - NBX LTB OFN OFR; lia].
    pose proof (rw_cells_CB_C1A mj (A + 16) _ _ _ bx CBQ NBX) as CB1. rewrite Z2Nat.id in CB1 by (clear - OFR; lia).
    assert (AR0 : 0 <= off /\ 0 <= A + 16 /\ A + 16 + off + 1 <= A + 16 + newn /\ A + 16 + newn <= 2^47)
      by (clear - R1 R3 AH OFR OFN; unfold t in *; lia).
    destruct (ShadowA.shz_read psegs mj (A + 16) newn (A + 16 + off) ltac:(clear - AR0; lia) ltac:(clear - NR; lia)
                ltac:(clear - AR0; lia) SHQ ltac:(clear - OFR OFN; lia)) as (ks & RDP & AOKk).
    unfold shadow_of in RDP.
    assert (SHK : u8ro psegs mj (Z.shiftr (A + 16 + off) 3 + SHB) [Z_to_bv 8 ks]).
    { unfold u8ro. split; [clear - AR0; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
      split; [cbn [length]; clear - AR0; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
      intros i0 Hi0. cbn [length] in Hi0. assert (i0 = 0%nat) by lia. subst i0. cbn [nth_error].
      replace (Z.shiftr (A + 16 + off) 3 + SHB + Z.of_nat 0) with (Z.shiftr (A + 16 + off) 3 + SHB) by lia. exact RDP. }
    pose proof (wsr_rngA RNGj (A + 16) newn ltac:(clear - AR0; lia) ltac:(clear - NR; lia) ltac:(clear - AR0; lia) WSQ) as RSQ.
    pose proof PS as (_ & Y144 & Y152 & Y160 & Y168 & Y232 & Y360 & Y504 & _).
    pose proof (slot392A F mj PSL) as Y392.
    pose proof FP as (FSTK & _).
    assert (RX232 : EX.rng RNGj (ac_s1 F + 232) 8) by (eapply EX.rng_sub; [exact FSTK| clear - S1SP ALS ALO AL; lia| clear - SLT; lia]).
    assert (RX392 : EX.rng RNGj (ac_s1 F + 392) 8) by (eapply EX.rng_sub; [exact FSTK| clear - S1SP ALS ALO AL; lia| clear - SLT; lia]).
    assert (RX360 : EX.rng RNGj (ac_s1 F + 360) 8) by (eapply EX.rng_sub; [exact FSTK| clear - S1SP ALS ALO AL; lia| clear - SLT; lia]).
    eapply (W27.au27_x0 FRj fcj _ RNGj mj (ac_s1 F) (A + 16) off mask SHB ks bx);
      [ clear - A32 ALO ALS AL S1SP; lia | clear - SLT TOP47; lia | clear - AR0; lia | clear - OFR; lia | clear - AR0; lia
      | clear - MKR; lia | clear; unfold SHB; lia
      | clear - AR0; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia | exact MI
      | exact Y232 | exact Y392 | exact RX232 | exact RX392 | exact CB1
      | eapply EX.rng_sub; [exact RQ| clear - OFR; lia| clear - OFR OFN; lia] | exact SHK
      | eapply EX.rng_sub; [exact RSQ| |]; clear - AR0;
          rewrite ?A_minvA.nshz_val by lia; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia
      | destruct AOKk as [K0'|(K1' & K2')]; [left; exact K0'| right; split; [exact K1'| exact K2']] | ].
    intros m' z10 z11 z12 MU WM MI' C1'.
    set (x := A + 16 + off) in *.
    set (W := [(x, x + 1)]) in MU.
    assert (WA : A_minvA.warmA F W [(x, x + 1)]).
    { subst W. constructor; [right; right; right; right; right; left; reflexivity| constructor]. }
    assert (NI : A8_lemA.nb_ivsA [(p, A, t)] [(x, x + 1)]).
    { intros iv [<-|[]]. exists (p, A, t). split; [left; reflexivity|]. unfold ab3_addr, ab3_size. cbn [fst snd].
      clear - OFR OFN. unfold x, t. lia. }
    assert (STK' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|]. subst W. cbn [disjoint_from].
      split; [| exact I]. clear - R3 ALO AL OFN. unfold x, t in *. lia. }
    assert (SO' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m' (psa_so sj)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        subst W; cbn [disjoint_from]; split; try exact I; clear - R1 R3 OFR OFN; unfold x, t in *; lia. }
    assert (SZ' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite A_minvA.nshz_val by (clear - ALS ALO AL AAB AB47; lia). rewrite A_minvA.shadow_of_div. subst W. cbn [disjoint_from].
      unfold SHB, HIGHMEM_LO in *. clear - R1 R3 OFR OFN ALO ALS AL AH AB47 AAB. unfold x, t in *. Z.div_mod_to_equations.
      split; [lia| exact I]. }
    assert (L40 : (4 <= length LA0)%nat).
    { unfold arena_blocks_ofA in ABO. apply (f_equal (@length _)) in ABO. rewrite !length_map in ABO.
      rewrite ABO, <- EAR. exact AL4. }
    assert (SCR' : scratch_okA m' dj ((p, A, t) :: LA0)).
    { change ((p, A, t) :: LA0) with ([(p, A, t)] ++ LA0) in SCR |- *.
      eapply A8_lemA.scratch_okA_frameN with (W := W) (S := [(x, x + 1)]); eassumption. }
    assert (V' : VAT psegs m' (V_A F) cj).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. subst W.
      cbn [disjoint_from]. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VFK & _).
      destruct VFK as (cf & INF & VSZ).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP HB
                    (A_minvA.In_LBa_fk F ((p, A, t) :: LA0) LBLj _ INF) ltac:(unfold to_ablock; discriminate)) as VAP.
      unfold to_ablock in VAP.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size fst snd] in VAP.
      split; [| exact I]. clear - VAP VSZ OFR OFN. unfold x, t, VSIZE, A_V_SIZE, V_A, A_V_OFF in *. lia. }
    assert (EA' : DState.d_arena dj = map (fun b : ablk3 => (fst (fst b), snd b)) [(p, A, t)] ++ DState.d_arena db)
      by (rewrite EA, EAR; reflexivity).
    destruct (A8_lemA.minvo_close_nbA LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS)
                F RNGj dj db sj mj m' W [(x, x + 1)] cj [(p, A, t)] LA0 LBLj errvj MO ASITE MU WM WA NI MI' STK' SO' SZ' SCR' V'
                LRO ABO EH ET EB EA') as [MO' LR'].
    assert (PR' : presFA AI F (winVA F) mj m').
    { eapply A8_lemA.presF_N with (S := [(x, x + 1)]) (pre := [(p, A, t)]) (LA2 := LA0); eassumption. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) mj m' S1SP SLT47 NWs PR' PSL)
      as PSL'.
    pose proof (L27.pscr27_keepA AI F mj m' _ _ _ _ _ _ _ _ _ AOK S1SP SLT47 PR' PS) as PS'.
    assert (PRA' : presFA AI F (winArmA F) m m').
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PRA|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PR'].
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
    pose proof PS' as (_ & _ & _ & _ & _ & _ & Y360' & _).
    set (copy0 := set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask)) in *.
    assert (EBX : bv_unsigned bx = nthN (Z.to_N off) copy 0).
    { unfold to_bytes in NBX. rewrite nth_error_map in NBX.
      destruct (nth_error copy (Z.to_nat off)) as [z|] eqn:NZ; [| discriminate]. cbn in NBX. injection NBX as <-.
      rewrite nthN_nth, Z_N_nat. erewrite nth_error_nth by exact NZ.
      pose proof (proj1 (Forall_forall _ _) CPB z (nth_error_In _ _ NZ)) as ZR.
      cbv beta in ZR. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity| unfold bv_modulus; cbn; clear - ZR; lia]. }
    assert (BQ' : bytes_at psegs m' (A + 16) (to_bytes copy0)).
    { destruct CBQ as [[_ BQ] _]. cbn [cells_bytes cbytes] in BQ. rewrite app_nil_r in BQ.
      pose proof BQ as (Q0 & Q1 & QB). destruct C1' as [[_ (_ & _ & HB1)] _].
      cbn [cells_bytes cbytes app] in HB1.
      split; [clear - Q0; lia|].
      split; [unfold to_bytes in Q1 |- *; rewrite length_map in Q1 |- *; subst copy0; rewrite length_set_nthN; exact Q1|].
      intros i0 Hi0. unfold to_bytes in Hi0, QB |- *. rewrite length_map in Hi0, QB. subst copy0. rewrite length_set_nthN in Hi0.
      rewrite nth_error_map, set_nthN_set_nth, Z_N_nat.
      destruct (Nat.eq_dec i0 (Z.to_nat off)) as [EI|NI0].
      - subst i0. rewrite nth_error_set_nth_sameA by (clear - Hi0; lia). cbn [option_map].
        specialize (HB1 0%nat (Nat.lt_0_succ _)). cbn [nth_error] in HB1.
        rewrite Z2Nat.id by (clear - OFR; lia).
        replace (A + 16 + off) with (A + 16 + off + Z.of_nat 0) by (clear; lia). unfold x in HB1. rewrite HB1.
        rewrite EBX. reflexivity.
      - rewrite nth_error_set_nth_otherA by exact NI0. rewrite <- nth_error_map. rewrite <- (QB i0 Hi0).
        unfold Mem.mrd. rewrite (MU (Mem.wa (A + 16 + Z.of_nat i0))); [reflexivity|].
        rewrite Mem.wa_unsigned by (clear - AR0 Hi0 LTB; unfold to_bytes in LTB; rewrite length_map in LTB; lia).
        subst W. cbn [outside]. split; [clear - NI0 AR0; unfold x; lia| exact I]. }
    eapply (W27.au27_j8 FRj fcj _ RNGj m' (ac_s1 F) (wz (Z.of_N 27)));
      [ clear - A32 ALO ALS AL S1SP; lia | clear - SLT TOP47; lia | exact MI' | exact Y360' | exact RX360 | ].
    eapply (mut27_joinA F RNG d m s0 RNGj dj sj m' cj LA0 LBLj errvj FRj fcj kf mode sn off ln 0 mask newn A p ar copy0 j0 _ _ j24
              mj db (pws cj) LBLj k).
    - exact AOK.
    - exact S1SP.
    - exact SLT.
    - exact NOK.
    - exact NLE.
    - exact NSK.
    - exact OB62.
    - exact FK.
    - exact FP.
    - exact MO'.
    - exact DI.
    - exact K0.
    - exact KB.
    - exact MF.
    - exact PSL'.
    - exact PS'.
    - exact PRA'.
    - exact FRM.
    - exact PLP.
    - rewrite M0. clear. lia.
    - exact SNR.
    - exact OFR.
    - exact LNR.
    - intros E. exfalso. rewrite M0 in E. discriminate.
    - exact MKR.
    - exact NR.
    - exact EA.
    - exact MA.
    - subst copy0. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ByteFacts.bytes_ok_set_nthN; [exact CPB|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ByteFacts.lxor_byte;
        [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ByteFacts.bytes_ok_nthN; [exact CPB| unfold zlength in CPL; clear - CPL OFN OFR; lia]
        | clear - MKR; lia].
    - subst copy0. unfold zlength in CPL |- *. rewrite length_set_nthN. exact CPL.
    - exact BQ'.
    - exact HAL1.
    - exact AL4.
    - exact HAL2.
    - exact LRO.
    - symmetry. exact ET.
  Qed.
  Definition mut27_fill_stmt : Prop :=
    forall F RNG (d : DS) (m : mem) (s0 : word)
           RNGj (dj : DS) (sj : PStateA) (mj : mem) (cj : vmc) (LA0 LBLj : list ablk3) (errvj : word)
           (FRj : bvmap 5 word) (fcj : bv 32) (kf : bool) (mode : N) (sn off r mask newn A : Z) (p : aptrA)
           (ar : list (aptrA * Z)) (copy : list Z) (j0 : list byte) (w144 w152 : word) (j24 : list byte)
           (db : DS) (k : Z)
           (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word),
      actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
      DState.d_n_ok d < DState.d_budget d -> DState.d_n_liberr d < DState.d_budget d -> DState.d_n_skip d < DState.d_budget d ->
      DState.d_out_bytes d + ARM_OUT_MAX < 2 ^ 62 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNGj -> fpA F RNGj ->
      MemInvAo LIB hp AI glob_shzA F RNGj dj sj mj cj ((p, A, 16 + newn) :: LA0) LBLj errvj -> dinv dj ->
      0 <= k -> 239 * (k + 2) <= ARM_OUT_MAX -> mf k d dj ->
      pslotsA F mj -> L27.pscr27A F mj j0 w144 w152 (wz (Z.b2z kf)) (wz (1 + Z.b2z kf)) (wz off) (wz (Z.of_N 27)) (wz sn) j24 ->
      presFA AI F (winArmA F) m mj -> frm0 fcj -> 0 < Z.of_nat (length (DState.d_prog dj)) ->
      mode = 2%N -> 0 < sn < 2^64 -> 0 <= off < sn -> newn = sn -> 0 <= r < sn -> 1 <= mask <= 255 -> 1 <= newn <= 65536 ->
      DState.d_arena dj = (p, 16 + newn) :: ar -> mv_arena cj = A ->
      Forall (fun b => 0 <= b < 256) copy -> zlength copy = newn ->
      rw_cells psegs mj (A + 16) [CB (Z.to_nat newn) (to_bytes copy)] ->
      (forall (j : N) (ob : zobj), (j < 16)%N -> h_p (nthN j (d_h dj) h_empty) = Some ob -> lib_payload (Some ob) = true ->
          ~ (mv_arena cj <= nthN j (pws cj) 0 < mv_arena cj + (16 + newn))) ->
      (4 <= length ar)%nat ->
      (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h dj) h_empty) <> None -> nthN j (pws cj) 0 <> mv_arena cj + 16) ->
      LIB mj db (pws cj) LA0 LBLj -> arena_blocks_ofA db LA0 ->
      DState.d_h dj = DState.d_h db -> DState.d_t dj = DState.d_t db -> DState.d_blocks dj = DState.d_blocks db ->
      ar = DState.d_arena db ->
      EX.evtF psegs RNGj
        (fun ms' => ImplA.implMDA RNGj
           (mut_joinD kf mode (1 + Z.b2z kf) sn off (if newn - off <? 1 + r then newn - off else 1 + r) mask newn
              (firstn (Z.to_nat off) copy
               ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list
                    (Z.to_nat (if newn - off <? 1 + r then newn - off else 1 + r)) (DState.d_rng dj)
               ++ skipn (Z.to_nat (off + (if newn - off <? 1 + r then newn - off else 1 + r))) copy)
              (DState.sd_rng dj (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_last
                                   (Z.to_nat (if newn - off <? 1 + r then newn - off else 1 + r)) (DState.d_rng dj))))
           sj (Qarm27 F RNG d m s0) ms')
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) (wz r) x11 x12 x13 x14 x15 x16 x17
                 (wz (r + 1)) (wz mask) (wz (A + 16)) (wz newn) (wz (Z.of_N 27)) (wz (shadow_of (ac_fr F))) (wz (Z.of_N mode)) x25
                 (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
            FRj (wz W27.P27_FILL) fcj None mj (seg_rom psegs)).
  Lemma mut27_fillA : mut27_fill_stmt.
  Proof.
    intros F RNG d m s0 RNGj dj sj mj cj LA0 LBLj errvj FRj fcj kf mode sn off r mask newn A p ar copy j0 w144 w152 j24 db k
           x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31
           AOK S1SP SLT NOK NLE NSK OB62 FK FP MO DI K0 KB MF PSL PS PRA FRM PLP M2 SNR OFR ENS RR MKR NR EA MA CPB CPL CBQ
           HAL1 AL4 HAL2 LRO ABO EH ET EB EAR.
    pose proof (actx_okA_site F AOK) as ASITE.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    assert (SLT47 : ac_s1 F + 536 <= 2^47) by (clear - SLT TOP47; lia).
    pose proof (proj1 (ArmTopKitA.v_below_spA F AOK)) as VBS.
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA in Hw; clear - Ha Hw VBS S1SP; lia).
    unfold ARM_STACK_A in ALS.
    set (L := if newn - off <? 1 + r then newn - off else 1 + r) in *.
    assert (LQ : 1 <= L <= newn - off /\ (if r <? newn - off then r + 1 else newn - off) = L).
    { subst L. destruct (Z.ltb_spec (newn - off) (1 + r)) as [L1|L1]; destruct (Z.ltb_spec r (newn - off)) as [L2|L2];
        clear - OFR ENS RR L1 L2; lia. }
    set (t := 16 + newn) in *.
    assert (HbL : In (p, A, t) (ac_lb F ++ ((p, A, t) :: LA0) ++ LBLj))
      by (apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    pose proof (A_minvA.blkA_range AI _ _ _ F ((p, A, t) :: LA0) LBLj mj (p, A, t) HP HbL) as (R1 & R2 & R3).
    unfold ab3_addr, ab3_size in R1, R2, R3. cbn [fst snd] in R1, R2, R3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1.
    assert (HB : In (to_ablock (p, A, t)) (LBa F ((p, A, t) :: LA0) LBLj)) by (apply A_minvA.In_LBa_l; exact HbL).
    assert (AR0 : 0 <= off /\ 0 <= A + 16 /\ A + 16 + off + L <= A + 16 + newn /\ A + 16 + newn <= 2^47 /\ 1 <= L)
      by (clear - R1 R3 AH OFR ENS LQ; unfold t in *; lia).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ p A t (A + 16 + off) L HP HB ltac:(clear - AR0; lia)
                ltac:(clear - AR0; unfold t; lia) ltac:(clear - AR0; lia)) as (SHq & _ & RQq & WSq).
    pose proof (wsr_rngA RNGj (A + 16 + off) L ltac:(clear - AR0; lia) ltac:(clear - AR0; lia) ltac:(clear - AR0; lia) WSq) as RSq.
    assert (LTB : length (to_bytes copy) = Z.to_nat newn) by (unfold to_bytes; rewrite length_map; unfold zlength in CPL; lia).
    pose proof (rw_cells_CB_subA mj (A + 16) _ _ (Z.to_nat off) (Z.to_nat L) CBQ ltac:(rewrite LTB; clear - AR0; lia)) as CBS.
    rewrite Z2Nat.id in CBS by (clear - OFR; lia).
    assert (MC : MemInvAc LIB hp AI glob_shzA F RNGj dj sj mj cj)
      by exact (proj2 (A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNGj dj sj mj cj)
                  (ex_intro _ _ (ex_intro _ LBLj (ex_intro _ errvj MO)))).
    pose proof (ArmTopKitA.entry_sitesA LIB hp AI glob_shzA F RNGj dj sj mj cj AOK FP MC PLP) as ES. cbv zeta in ES.
    destruct ES as (V0 & _ & MI0 & PRE0 & _ & STK0 & LO4096 & ATL & VLO & _ & _ & SHB0 & SZV0 & _ & AMV & _ & IHV
                    & RST & RIM & RV1 & RVS & _ & _).
    pose proof PRE0 as (WFC & V8 & _).
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VFK & _).
    destruct VFK as (cf & INF & VSZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP HB
                  (A_minvA.In_LBa_fk F ((p, A, t) :: LA0) LBLj _ INF) ltac:(unfold to_ablock; discriminate)) as VAP.
    unfold to_ablock in VAP.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size fst snd] in VAP.
    assert (VAPq : A + t <= V_A F \/ V_A F + VSIZE <= A)
      by (clear - VAP VSZ; unfold VSIZE, A_V_SIZE, V_A, A_V_OFF in *; lia).
    pose proof PS as (_ & Y144 & Y152 & Y160 & Y168 & Y232 & Y360 & Y504 & _).
    pose proof FP as (FSTK & _).
    assert (RX232 : EX.rng RNGj (ac_s1 F + 232) 8) by (eapply EX.rng_sub; [exact FSTK| clear - S1SP ALS ALO AL; lia| clear - SLT; lia]).
    assert (RX360 : EX.rng RNGj (ac_s1 F + 360) 8) by (eapply EX.rng_sub; [exact FSTK| clear - S1SP ALS ALO AL; lia| clear - SLT; lia]).
    eapply (W27.au27_f2 FRj fcj _ RNGj mj (ac_s1 F) (V_A F) (A + 16) off newn r);
      [ clear - A32 ALO ALS AL S1SP; lia | clear - SLT TOP47; lia | clear - AR0; lia | clear - OFR ENS; lia
      | clear - NR; lia | clear - AR0; lia | clear - RR SNR; lia | exact MI | exact Y232 | exact RX232 | ].
    rewrite (proj2 LQ).
    eapply EX.evtF_cut.
    { eapply (A_fillFW.dsl_fill_specA RNGj (ac_sp F) (V_A F) cj (A + 16 + off) L
                (firstn (Z.to_nat L) (skipn (Z.to_nat off) (to_bytes copy))) (ac_lo F) mj FRj fcj).
      - exact V0.
      - exact WFC.
      - exact V8.
      - exact AMV.
      - exact IHV.
      - exact SZV0.
      - clear - AR0. lia.
      - exact CBS.
      - clear - VAPq AR0. unfold t in *. lia.
      - intros _. split; [clear - R1 AR0; lia|]. split.
        + clear - R1 R3 AH AR0. unfold amem_rng, SHB, HIGHMEM_LO in *. lia.
        + split; [| exact SHq]. clear - R1 AR0. lia.
      - exact MI0.
      - exact STK0.
      - clear - LO4096. lia.
      - exact ATL.
      - right. clear - VLO LO4096. unfold VSIZE in *. lia.
      - right. clear - R3 ALO ALS AL AR0. unfold t in *. lia.
      - exact SHB0.
      - exact RST.
      - exact RIM.
      - exact RV1.
      - exact RVS.
      - intros _. exact (conj RQq RSq). }
    intros ms' PO. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.dsl_fill_postA in PO.
    destruct PO as (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & m' & -> & MUf & WMf & MI' & V' & RWQ
                    & ST' & SHB' & SZV' & _).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W27.P27_RET_FILL) by (unfold W27.P27_RET_FILL; cbn; lia).
    assert (ERNG : mv_rng cj = DState.d_rng dj).
    { clear - REL. unfold vm_rel in REL. decompose [and] REL. assumption. }
    rewrite ERNG in V', RWQ.
    set (kk := Z.to_nat L) in *. set (rg := DState.d_rng dj) in *.
    set (xr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_last kk rg) in *.
    set (d' := DState.sd_rng dj xr). set (c' := set_rng cj xr) in *.
    pose proof (vw_rng _ WF) as XR0. fold rg in XR0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_last_range kk rg XR0) as XR. fold xr in XR.
    pose proof (rel_rngA hp (ac_pay F) (ac_cfg F) dj cj xr REL) as REL'.
    pose proof (wf_rngA dj xr WF XR) as WF'.
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.fillD_prstep (Z.to_N L) dj) as PRS.
    rewrite fillDA_eqA, Z_N_nat in PRS. cbn [snd] in PRS. fold kk rg xr d' in PRS.
    pose proof (prstep_dinv dj d' PRS PCFE DI) as DI'.
    assert (MF' : mf k d d')
      by (replace k with (k + 0) by (clear; lia);
          eapply mf_trans; [exact MF| exact (prstep_mf dj d' PRS PCFE)| clear - K0; lia| clear; lia]).
    set (q := A + 16 + off) in *.
    set (W1 := [(V_A F + 168, V_A F + 176); (ac_sp F - 16, ac_sp F)]).
    set (W2 := [(q, q + L)]).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_okitA.munch_hybA
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.fillWA (ac_sp F) (V_A F) q L) W1 W2 mj m' MUf WMf MI MI')
      as (mi & MU1 & WM1 & MI1 & MU2 & WM2 & AG).
    { intros xx O1 O2. unfold W1, W2 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.fillWA.
      cbn [outside] in O1, O2 |- *. clear - O1 O2. tauto. }
    assert (WA2 : A_minvA.warmA F W2 W2).
    { unfold W2. constructor; [right; right; right; right; right; left; reflexivity| constructor]. }
    assert (NI2 : A8_lemA.nb_ivsA [(p, A, t)] W2).
    { intros iv [<-|[]]. exists (p, A, t). split; [left; reflexivity|]. unfold ab3_addr, ab3_size. cbn [fst snd].
      clear - AR0. unfold q, t. lia. }
    assert (STK1 : stk psegs mi (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU1| exact WM1|]. unfold W2. cbn [disjoint_from].
      split; [| exact I]. clear - R3 ALO AL AR0. unfold q, t in *. lia. }
    assert (SO1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file mi (psa_so sj)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU1| exact WM1| |];
        unfold W2; cbn [disjoint_from]; split; try exact I; clear - R1 R3 AR0; unfold q, t in *; lia. }
    assert (SZ1 : stk_shz0 psegs mi (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU1|]. rewrite repeat_length.
      rewrite A_minvA.nshz_val by (clear - ALS ALO AL AAB AB47; lia). rewrite A_minvA.shadow_of_div. unfold W2. cbn [disjoint_from].
      unfold SHB, HIGHMEM_LO in *. clear - R1 R3 AR0 ALO ALS AL AH AB47 AAB. unfold q, t in *. Z.div_mod_to_equations.
      split; [lia| exact I]. }
    assert (L40 : (4 <= length LA0)%nat).
    { unfold arena_blocks_ofA in ABO. apply (f_equal (@length _)) in ABO. rewrite !length_map in ABO.
      rewrite ABO, <- EAR. exact AL4. }
    assert (SCR1 : scratch_okA mi dj ((p, A, t) :: LA0)).
    { change ((p, A, t) :: LA0) with ([(p, A, t)] ++ LA0) in SCR |- *.
      eapply A8_lemA.scratch_okA_frameN with (W := W2) (S := W2); eassumption. }
    assert (V1 : VAT psegs mi (V_A F) cj).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. unfold W2.
      cbn [disjoint_from]. split; [| exact I]. clear - VAPq AR0. unfold q, t, VSIZE in *. lia. }
    assert (EA' : DState.d_arena dj = map (fun b : ablk3 => (fst (fst b), snd b)) [(p, A, t)] ++ DState.d_arena db)
      by (rewrite EA, EAR; reflexivity).
    destruct (A8_lemA.minvo_close_nbA LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS)
                F RNGj dj db sj mj mi W2 W2 cj [(p, A, t)] LA0 LBLj errvj MO ASITE MU1 WM1 WA2 NI2 MI1 STK1 SO1 SZ1 SCR1 V1
                LRO ABO EH ET EB EA') as [MO1 LR1].
    assert (PR1 : presFA AI F (winVA F) mj mi).
    { eapply A8_lemA.presF_N with (S := W2) (pre := [(p, A, t)]) (LA2 := LA0); eassumption. }
    pose proof MO1 as (_ & _ & _ & _ & _ & HP1 & _).
    assert (WA1 : A_minvA.warmA F W1 []).
    { unfold W1. apply A_minvA.warmA_cons_V; [clear; lia| clear; unfold A_V_SIZE; lia|].
      apply A_minvA.warmA_cons_stk; [clear - ALS; lia| clear; lia|]. apply A_minvA.warmA_nil. }
    assert (SO' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m' (psa_so sj)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO1| exact MU2| exact WM2| |];
        unfold W1; cbn [disjoint_from]; repeat split; try exact I; clear - VLO LO4096 IHV ATL AL;
        unfold VSIZE in *; lia. }
    assert (SZ' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ1| exact MU2|]. rewrite repeat_length.
      rewrite A_minvA.nshz_val by (clear - ALS ALO AL AAB AB47; lia). rewrite A_minvA.shadow_of_div. unfold W1. cbn [disjoint_from].
      clear - VLO LO4096 IHV ATL ALO ALS AL AH AB47 AAB AMV. unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *. Z.div_mod_to_equations.
      repeat split; try exact I; lia. }
    assert (SCR' : scratch_okA m' dj ((p, A, t) :: LA0)).
    { change ((p, A, t) :: LA0) with ([(p, A, t)] ++ LA0) in SCR1 |- *.
      eapply A8_lemA.scratch_okA_frameN with (W := W1) (S := []) (pre := [(p, A, t)]) (LA2 := LA0);
        [exact WA1| exact HP1| intros iv []| exact ASITE| exact MU2| exact WM2| exact L40| exact SCR1]. }
    assert (MO' : MemInvAo LIB hp AI glob_shzA F RNGj d' sj m' c' ((p, A, t) :: LA0) LBLj errvj).
    { eapply A_csiteA.minvo_close_csA with (d := dj) (m := mi) (W := W1) (S := []) (c := cj);
        first [ exact LR_FRAMEc | exact LR_VM
              | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS)
              | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS)
              | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS)
              | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS)
              | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS)
              | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS)
              | exact ACI_GOTSTD | exact ACI_STDC | exact LR_ARENA | exact MSETF | exact AMC
              | exact MO1 | exact ASITE | exact MU2 | exact WM2 | exact WA1 | solve [intros iv []] | exact MI' | exact ST'
              | exact SO' | exact SZ' | exact SCR' | exact V' | exact REL' | exact WF' | reflexivity ]. }
    assert (PR2 : presFA AI F (winVA F) mi m').
    { eapply A_minvA.presF_armA with (W := W1) (S := []) (LA := (p, A, t) :: LA0) (LBL := LBLj);
        [exact HP1| exact ASITE| exact MU2| exact WM2| exact WA1| intros iv []]. }
    assert (PR' : presFA AI F (winVA F) mj m')
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PR1| exact PR2]).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) mj m' S1SP SLT47 NWs PR' PSL)
      as PSL'.
    pose proof (L27.pscr27_keepA AI F mj m' _ _ _ _ _ _ _ _ _ AOK S1SP SLT47 PR' PS) as PS'.
    assert (PRA' : presFA AI F (winArmA F) m m').
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PRA|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PR'].
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
    pose proof PS' as (_ & _ & _ & _ & _ & _ & Y360' & _).
    set (copyF := firstn (Z.to_nat off) copy ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list kk rg
                  ++ skipn (Z.to_nat (off + L)) copy) in *.
    assert (OKK : (Z.to_nat off + kk <= length (to_bytes copy))%nat) by (rewrite LTB; unfold kk; clear - AR0; lia).
    assert (TBF : to_bytes copyF = firstn (Z.to_nat off) (to_bytes copy)
                    ++ map (Z_to_bv 8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list kk rg)
                    ++ skipn (Z.to_nat off + length (map (Z_to_bv 8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list kk rg)))
                         (to_bytes copy)).
    { unfold copyF, to_bytes. rewrite !map_app, <- firstn_map, <- skipn_map.
      rewrite length_map, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list_length.
      replace (Z.to_nat (off + L)) with (Z.to_nat off + kk)%nat by (unfold kk; clear - AR0; lia). reflexivity. }
    assert (BQ' : bytes_at psegs m' (A + 16) (to_bytes copyF)).
    { destruct CBQ as [[_ BQ] _]. cbn [cells_bytes cbytes] in BQ. rewrite app_nil_r in BQ.
      destruct RWQ as [[_ BF] _]. cbn [cells_bytes cbytes] in BF. rewrite app_nil_r in BF.
      rewrite TBF.
      eapply (bytes_at_spliceA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.fillWA (ac_sp F) (V_A F) q L) mj m' (A + 16)
                (to_bytes copy) (map (Z_to_bv 8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list kk rg)) (Z.to_nat off)).
      - exact BQ.
      - rewrite length_map, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list_length, LTB. unfold kk. clear - AR0. lia.
      - rewrite Z2Nat.id by (clear - AR0; lia). exact BF.
      - exact MUf.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.fillWA. cbn [disjoint_from].
        clear - VAPq AR0 R3 ALO ALS AL. unfold q, t, VSIZE in *. repeat split; try exact I; lia.
      - rewrite length_map, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list_length, LTB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.fillWA. cbn [disjoint_from].
        clear - VAPq AR0 R3 ALO ALS AL. unfold q, t, kk, VSIZE in *. repeat split; try exact I; lia. }
    assert (ZLF : zlength copyF = newn).
    { unfold copyF, zlength in CPL |- *.
      rewrite !length_app, length_firstn, length_skipn, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list_length.
      unfold kk. clear - CPL AR0. lia. }
    assert (FBF : Forall (fun b => 0 <= b < 256) copyF).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.fillD_bytes (Z.to_N L) dj) as FBY.
      rewrite fillDA_eqA, Z_N_nat in FBY. cbn [fst] in FBY. fold kk rg in FBY.
      unfold copyF. apply Forall_app. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok_firstn; exact CPB|].
      apply Forall_app. split; [exact FBY| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ByteFacts.bytes_ok_skipn; exact CPB]. }
    eapply (W27.au27_j8 FRj fcj _ RNGj m' (ac_s1 F) (wz (Z.of_N 27)));
      [ clear - A32 ALO ALS AL S1SP; lia | clear - SLT TOP47; lia | exact MI' | exact Y360' | exact RX360 | ].
    eapply (mut27_joinA F RNG d m s0 RNGj d' sj m' c' LA0 LBLj errvj FRj fcj kf mode sn off L L mask newn A p ar copyF j0 _ _ j24
              mi db (pws cj) LBLj k).
    - exact AOK.
    - exact S1SP.
    - exact SLT.
    - exact NOK.
    - exact NLE.
    - exact NSK.
    - exact OB62.
    - exact FK.
    - exact FP.
    - exact MO'.
    - exact DI'.
    - exact K0.
    - exact KB.
    - exact MF'.
    - exact PSL'.
    - exact PS'.
    - exact PRA'.
    - exact FRM.
    - exact PLP.
    - rewrite M2. clear. lia.
    - exact SNR.
    - exact OFR.
    - clear - AR0 SNR. lia.
    - intros _. reflexivity.
    - exact MKR.
    - exact NR.
    - exact EA.
    - exact MA.
    - exact FBF.
    - exact ZLF.
    - exact BQ'.
    - exact HAL1.
    - exact AL4.
    - exact HAL2.
    - exact LR1.
    - symmetry. exact ET.
  Qed.
  Lemma mut27_skipA : forall F RNG (d : DS) (m : mem) (s0 : word) RNG' (d' : DS) (s' : PStateA) (m' : mem) (c' : vmc)
      (FR' : bvmap 5 word) (fc' : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x25 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
    AP.acct_preA LIB hp AI glob_shzA F RNG' 27 d d' m m' s' c' 2 fc' ->
    EX.evtF psegs RNG' (fun ms' => ImplA.implMDA RNG' (retD DSL_SKIP d') s' (Qarm27 F RNG d m s0) ms')
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 (wz 2) x21 (wz (Z.of_N 27)) (wz (shadow_of (ac_fr F))) x24 x25 (wz (V_A F)) (wz (V_A F + 576))
               x28 x29 x30 x31)
          FR' (wz W27.P27_SKIP) fc' None m' (seg_rom psegs)).
  Proof.
    intros until x31. intros FK PRE.
    pose proof PRE as (AOK & S1SP & SLT & FP' & _ & _ & _ & _ & _ & MC' & PSL' & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_A in ALS.
    pose proof FP' as (FSTK' & _).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG' d' s' m' c') MC') as (LA' & LBL' & errv' & MO').
    pose proof MO' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI' & _).
    eapply (W27.au27_skip FR' fc' _ RNG' m' (ac_s1 F) (wz (ac_fr F + 160)));
      [ lia | lia | exact MI' | exact (L5.slot368A F m' PSL') | eapply EX.rng_sub; [exact FSTK'| lia| lia] | ].
    apply EX.evtF_done. cbv beta.
    apply implMDA_retD'. apply EX.evtF_done. unfold Qarm27. cbv beta. cbn [fst snd].
    replace (wz W27.P27_ACCT) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP)
      by (apply bv_eq; vm_compute; reflexivity).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_SKIP with (Z.min 2 2).
    eapply EX.evtF_mono; [| intros ms'' H''; split; [exact FK| exact H'']].
    eapply (CLAMP LR_FRAMEc LR_VM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS)
              F RNG' 27%N d d' m m' s' c' 2); [lia| exact PRE].
  Qed.
  Lemma head_apartA : forall L RNG st F (LA LBL : list ablk3) (m : mem) (h b : ablk3),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st (LBa F (h :: LA) LBL) m -> In b LA ->
    ab3_addr h + ab3_size h <= ab3_addr b \/ ab3_addr b + ab3_size b <= ab3_addr h.
  Proof.
    intros L RNG st F LA LBL m h b HP IB.
    assert (Ih : In (to_ablock h) (LBa F (h :: LA) LBL))
      by (apply A_minvA.In_LBa_l; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    assert (Ib : In (to_ablock b) (LBa F (h :: LA) LBL))
      by (apply A_minvA.In_LBa_l; apply in_or_app; right; apply in_or_app; left; right; exact IB).
    assert (NE : to_ablock h <> to_ablock b).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      unfold LBa in ND. rewrite !map_app in ND. cbn [map app] in ND. rewrite <- !app_assoc in ND. cbn [app] in ND.
      rewrite <- !app_assoc in ND.
      eapply (nodup_head_notinA (map to_ablock (ac_lb F)) (map to_ablock LA) (map to_ablock LBL ++ ac_fk F)); [| apply in_map; exact IB].
      exact ND. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP Ih Ib NE) as D.
    unfold to_ablock in D. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D.
    unfold ab3_addr, ab3_size. exact D.
  Qed.
  Lemma hput_slotsA : forall m (d : DS) ps LA LBL (p : aptrA) A t, LIB m d ps LA LBL -> 16 <= t ->
    (forall b, In b LA -> ab3_addr (p, A, t) + ab3_size (p, A, t) <= ab3_addr b \/ ab3_addr b + ab3_size b <= ab3_addr (p, A, t)) ->
    (forall (j : N) (ob : zobj), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some ob -> lib_payload (Some ob) = true ->
       ~ (A <= nthN j ps 0 < A + t))
    /\ (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> A + 16).
  Proof.
    intros m d ps LA LBL p A t LR T16 AP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_AH_ok srep_defA srep_infA trepA tfpA REPL HA) as LL.
    assert (INL : forall b, In b (A_minvA.lib_arenaA LA) -> In b LA).
    { intros b Hb. rewrite (A_minvA.lib_scr_tailA LA). apply List.in_or_app. left. exact Hb. }
    unfold ab3_addr, ab3_size in AP. cbn [fst snd] in AP.
    split.
    - intros j ob J HO PL.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_zstrmA _ _ LL m d ps LA LBL j ob LR J HO PL)
        as (p' & A' & t' & IB & L1 & L2).
      destruct (AP _ (INL _ IB)) as [X|X]; cbn [fst snd] in X; clear - X L1 L2 T16; lia.
    - intros j J HN. destruct (h_p (nthN j (d_h d) h_empty)) as [o|] eqn:HO; [| congruence].
      destruct o as [bs|bs|z ds|z st].
      + destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_bytesA _ _ LL m d ps LA LBL j _ bs LR J HO
                    (or_introl eq_refl)) as (_ & _ & p' & A' & t' & IB & E & L).
        unfold zlength in L.
        destruct (AP _ (INL _ IB)) as [X|X]; cbn [fst snd] in X; clear - X E L T16; lia.
      + destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_bytesA _ _ LL m d ps LA LBL j _ bs LR J HO
                    (or_intror eq_refl)) as (_ & _ & p' & A' & t' & IB & E & L).
        unfold zlength in L.
        destruct (AP _ (INL _ IB)) as [X|X]; cbn [fst snd] in X; clear - X E L T16; lia.
      + destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_zstrmA _ _ LL m d ps LA LBL j _ LR J HO eq_refl)
          as (p' & A' & t' & IB & L1 & L2).
        destruct (AP _ (INL _ IB)) as [X|X]; cbn [fst snd] in X; clear - X L1 L2 T16; lia.
      + destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_zstrmA _ _ LL m d ps LA LBL j _ LR J HO eq_refl)
          as (p' & A' & t' & IB & L1 & L2).
        destruct (AP _ (INL _ IB)) as [X|X]; cbn [fst snd] in X; clear - X L1 L2 T16; lia.
  Qed.
  Lemma arena_len4A : forall m head (d : DS) LA, arena_chain psegs m head (DState.d_arena d) LA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.scratch_okA m d LA -> (4 <= length (DState.d_arena d))%nat.
  Proof.
    intros m head d LA CH SC.
    pose proof (A_minvA.arena_chain_blocks_ofA _ _ _ _ CH) as AB. unfold A_minvA.arena_blocks_ofA in AB.
    destruct SC as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & E & _).
    apply (f_equal (@length _)) in AB. rewrite !length_map in AB. rewrite <- AB, E, length_app. cbn [length]. lia.
  Qed.
  Lemma mid_frameA : forall F RNG (d : DS) s (m m' : mem) c j0 w144 w152 w160 w168 w232 w360 w504 j24
      v144 v152 v160 v168 v232 v360,
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    MemInvAc LIB hp AI glob_shzA F RNG d s m c -> pslotsA F m ->
    L27.pscr27A F m j0 w144 w152 w160 w168 w232 w360 w504 j24 ->
    munch (M27.W27mid (ac_s1 F) (V_A F) (ac_sp F)) m m' -> wmono psegs m m' -> Mem.mem_inv psegs m' ->
    VAT psegs m' (V_A F) (L5.u5_vsA c 5) -> stk psegs m' (ac_lo F) (ac_sp F) ->
    rw_cells psegs m' (ac_s1 F + 144) [C8 v144] -> rw_cells psegs m' (ac_s1 F + 152) [C8 v152] ->
    rw_cells psegs m' (ac_s1 F + 160) [C8 v160] -> rw_cells psegs m' (ac_s1 F + 168) [C8 v168] ->
    rw_cells psegs m' (ac_s1 F + 232) [C8 v232] -> rw_cells psegs m' (ac_s1 F + 360) [C8 v360] ->
    MemInvAc LIB hp AI glob_shzA F RNG (L5.u5_dsA d 5) s m' (L5.u5_vsA c 5)
    /\ pslotsA F m' /\ L27.pscr27A F m' j0 v144 v152 v160 v168 v232 v360 w504 j24 /\ presFA AI F (winArmA F) m m'.
  Proof.
    intros F RNG d s m m' c j0 w144 w152 w160 w168 w232 w360 w504 j24 v144 v152 v160 v168 v232 v360
           AOK ES T47 MC PSL PS MU WM MI' V' ST' N144 N152 N160 N168 N232 N360.
    pose proof (actx_okA_site F AOK) as ASITE.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_A in ALS.
    pose proof (proj1 (ArmTopKitA.v_below_spA F AOK)) as VB.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & REL & WF & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    set (WW := [(ac_s1 F + 160, ac_s1 F + 168); (ac_s1 F + 168, ac_s1 F + 176); (ac_s1 F + 360, ac_s1 F + 368);
                (ac_s1 F + 152, ac_s1 F + 160); (ac_s1 F + 144, ac_s1 F + 152); (ac_s1 F + 232, ac_s1 F + 240)]).
    set (WV := [(V_A F + 16, V_A F + 24); (ac_sp F - 16, ac_sp F)]).
    destruct (A_okitA.munch_hybA (M27.W27mid (ac_s1 F) (V_A F) (ac_sp F)) WV WW m m' MU WM MI MI')
      as (mi & MUa & WMa & MIa & MUb & WMb & AG).
    { intros x X1 X2. unfold M27.W27mid, WV, WW in *. cbn [outside] in *. clear - X1 X2. tauto. }
    assert (HWW : Forall (L27.word_ivA F) WW).
    { unfold WW. repeat (constructor; [unfold L27.word_ivA; cbn [fst snd]; lia|]). constructor. }
    assert (HWB : Forall (fun iv => ac_sp F <= fst iv /\ snd iv = fst iv + 8 /\ snd iv <= ac_ab F) WW).
    { unfold WW. repeat (constructor; [cbn [fst snd]; lia|]). constructor. }
    assert (HWB47 : Forall (fun iv => ac_sp F <= fst iv /\ snd iv = fst iv + 8 /\ snd iv <= 2^47) WW).
    { unfold WW. repeat (constructor; [cbn [fst snd]; lia|]). constructor. }
    assert (MCi : MemInvAc LIB hp AI glob_shzA F RNG d s mi c)
      by exact (L27.minvc_wordsA LIB hp AI glob_shzA LR_FRAMEc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS)
                  WW F RNG d s m mi c ltac:(discriminate) HWB ASITE MC MUa WMa MIa).
    pose proof (L27.pslotsA_munchW F m mi WW HWW MUa WMa PSL) as PSLi.
    assert (AGW : forall A B w, ac_s1 F + 144 <= A -> A + 8 = B -> B <= ac_s1 F + 368 -> In (A, B) WW ->
                  rw_cells psegs m' A [C8 w] -> rw_cells psegs mi A [C8 w]).
    { intros A B w HA1 HA2 HA3 HI C. apply (rw_cells_agreeA m' mi A _ C). intros a Ha.
      change (Z.of_nat (cells_size [C8 w])) with 8 in Ha.
      apply AG. rewrite Mem.wa_unsigned by lia. eapply L27.insideb_inA; [exact HI| lia]. }
    assert (Ni144 : rw_cells psegs mi (ac_s1 F + 144) [C8 v144])
      by (apply (AGW _ (ac_s1 F + 152)); [lia| lia| lia| unfold WW; do 4 right; left; reflexivity| exact N144]).
    assert (Ni152 : rw_cells psegs mi (ac_s1 F + 152) [C8 v152])
      by (apply (AGW _ (ac_s1 F + 160)); [lia| lia| lia| unfold WW; do 3 right; left; reflexivity| exact N152]).
    assert (Ni160 : rw_cells psegs mi (ac_s1 F + 160) [C8 v160])
      by (apply (AGW _ (ac_s1 F + 168)); [lia| lia| lia| unfold WW; left; reflexivity| exact N160]).
    assert (Ni168 : rw_cells psegs mi (ac_s1 F + 168) [C8 v168])
      by (apply (AGW _ (ac_s1 F + 176)); [lia| lia| lia| unfold WW; right; left; reflexivity| exact N168]).
    assert (Ni232 : rw_cells psegs mi (ac_s1 F + 232) [C8 v232])
      by (apply (AGW _ (ac_s1 F + 240)); [lia| lia| lia| unfold WW; do 5 right; left; reflexivity| exact N232]).
    assert (Ni360 : rw_cells psegs mi (ac_s1 F + 360) [C8 v360])
      by (apply (AGW _ (ac_s1 F + 368)); [lia| lia| lia| unfold WW; do 2 right; left; reflexivity| exact N360]).
    pose proof PS as (_ & _ & _ & _ & _ & _ & _ & K504 & _).
    assert (Ni504 : rw_cells psegs mi (ac_s1 F + 504) [C8 w504]).
    { eapply rw_cells_transport; [exact K504| exact MUa| exact WMa|].
      change (Z.of_nat (cells_size [C8 w504])) with 8. unfold WW. cbn [disjoint_from]. lia. }
    pose proof (L27.pscr27_munchA F m mi WW j0 w144 w152 w160 w168 w232 w360 w504 j24 v144 v152 v160 v168 v232 v360 w504
                  ASITE ES HWW MUa WMa Ni144 Ni152 Ni160 Ni168 Ni232 Ni360 Ni504 PS) as PSi.
    pose proof (L27.presFA_wordsA AI WW F RNG s LA LBL m m mi ltac:(discriminate) HWB47 ASITE HP MUa WMa MI MIa) as PRi.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s mi c) MCi) as (LAi & LBLi & errvi & MOi).
    pose proof MOi as (_ & _ & _ & _ & _ & HPi & _).
    destruct (L5.u5_simA hp (ac_pay F) (ac_cfg F) d c 5 REL WF) as (REL5 & WF5 & K5 & _ & _ & _).
    assert (HWV : Forall (ArmTopKitA.VSw F) WV).
    { unfold WV, ArmTopKitA.VSw. unfold A_V_SIZE in *.
      constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (MC' : MemInvAc LIB hp AI glob_shzA F RNG (L5.u5_dsA d 5) s m' (L5.u5_vsA c 5)).
    { pose proof K5 as KK. unfold AKitDefs.dkeepA in KK.
      repeat match type of KK with _ /\ _ => let X := fresh "KE" in destruct KK as [X KK] end.
      pose proof (L5.u5_vsA_keep c 5) as (VK1 & VK2 & _).
      eapply (ArmTopKitA.closeVS LIB hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG d (L5.u5_dsA d 5) s mi m' WV c (L5.u5_vsA c 5)
                LAi LBLi errvi MOi ASITE MUb WMb HWV MI' ST' V' REL5 WF5); first [reflexivity| assumption]. }
    assert (PR' : presFA AI F (winVA F) mi m').
    { apply (A_minvA.presF_armA AI F RNG s LAi LBLi mi m' WV [] HPi ASITE MUb WMb (ArmTopKitA.VS_warm F _ HWV)). intros iv []. }
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a) by (intros a Ha Hw; unfold winVA in Hw; lia).
    split; [exact MC'|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) mi m' ES T47 NWs PR' PSLi)|].
    split; [exact (L27.pscr27_keepA AI F mi m' j0 v144 v152 v160 v168 v232 v360 w504 j24 AOK ES T47 PR' PSi)|].
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI).
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PRi].
      intros x [X|X]; [left; exact X|]. unfold WW in X. rewrite !Exists_cons, Exists_nil in X.
      unfold winArmA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS.
      cbn [fst snd] in X. lia.
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PR'].
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F).
  Qed.
  Lemma mut27_mcA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (SLT : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (FP : fpA F RNG),
    forall (c : vmc),
    forall (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (RV : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (FRM : frm0 fc),
    forall (ASITE : actx_siteA F),
    forall (MC0 : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (V : VAT psegs m (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (psa_so s)),
    let P : list byte := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegs m (ac_pay F) P),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (SPC : astdout_ptr_cells m),
    forall (MI : mem_inv psegs m),
    forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m),
    forall (VH : vhull_okA RNG m (V_A F)),
    forall (PEN : PenvA.penvA RNG m),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    let kf : bool := (flagD d).1 in
    forall (KFV : Z.b2z kf = flag_val c P),
    let mode : N := (choiceDA 3 (flagD d).2).1 in
    forall (MDV : Z.of_N mode = u8_val (flag_vmc c P) P mod 3),
    let d2 : DS := (choiceDA 3 (flagD d).2).2 in
    let c3 : vmc := set_pc (flag_vmc c P) (u8_pc (flag_vmc c P)) in
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c3),
    forall (WF2 : vm_wf d2),
    forall (K02 : AKitDefs.dkeepA d d2),
    forall (MF02 : mf 0 d d2),
    forall (DI2 : dinv d2),
    forall (FB : flag_val c P = 0 \/ flag_val c P = 1),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : forall b : ABase.ablock, In b (ac_fk F) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (VFK : exists c : Z, In {| ArmTopKitA.AB.ab_kind := ABase.ABFake c; ArmTopKitA.AB.ab_addr := ac_fr F; ArmTopKitA.AB.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ2 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (AMVa : amem_rng (V_A F) A_V_SIZE),
    forall (VIMa : 6533120 <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF2 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (ATR : atraces_okA (ac_L F)),
    forall (TOP47 : ABase.al_top (ac_L F) <= 2 ^ 47),
    forall (SLT47 : ac_s1 F + 536 <= 2 ^ 47),
    forall (V0 : VAT psegs m (V_A F) c),
    forall (PB0 : u8ro psegs m (mv_prog c) P),
    forall (MI0 : mem_inv psegs m),
    forall (PRE0 : u8_pre (V_A F) c P),
    forall (FOK0 : flag_ok c),
    forall (STK0 : stk psegs m (ac_lo F) (ac_sp F)),
    forall (LO4096 : ac_lo F + 4096 <= ac_sp F),
    forall (ATL : ATOP <= ac_lo F),
    forall (VLO : V_A F + VSIZE <= ac_lo F),
    forall (PLO : mv_prog c + mv_prog_len c <= ac_lo F),
    forall (PLEN : 0 < mv_prog_len c),
    forall (SHB0 : shbase_ok psegs m),
    forall (SZV0 : shz0 psegs m (V_A F) VSIZE),
    forall (SZP0 : shz psegs m (mv_prog c) (mv_prog_len c)),
    forall (AMV : amem_rng (V_A F) VSIZE),
    forall (AMP : amem_rng (mv_prog c) (mv_prog_len c)),
    forall (IHV : 6533120 <= V_A F),
    forall (RST : ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)),
    forall (RIM : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (RV1 : ExecF.rng RNG (V_A F) VSIZE),
    forall (RVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))),
    forall (RP1 : ExecF.rng RNG (mv_prog c) (mv_prog_len c)),
    forall (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (FIMGS : ExecF.rng RNG (shadow_of AddrAU.dz_read_stage) (shadow_of 6533120 - shadow_of AddrAU.dz_read_stage)),
    forall (FAKR : AFake_iface.afake_rng (ac_L F) RNG),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (j0 : list byte),
    forall (w144 w152 w160 w168 w232 w360 w504 : word),
    forall (j24 : list byte),
    forall (PS0 : L27.pscr27A F m j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (C504 : rw_cells psegs m (ac_s1 F + 504) [C8 w504]),
    forall (m1 m2 : mem),
    forall (z5 z13 z14 z15 z16 z17 : word),
    let W1 : list (Z * Z) := [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)] in
    forall (MU1 : munch W1 m m1),
    forall (WM1 : wmono psegs m m1),
    forall (MI1 : mem_inv psegs m1),
    forall (V1 : VAT psegs m1 (V_A F) c3),
    forall (PB1 : u8ro psegs m1 (mv_prog c) P),
    forall (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (SHB1 : shbase_ok psegs m1),
    forall (SZV1 : shz0 psegs m1 (V_A F) VSIZE),
    forall (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)),
    forall (MU2 : munch [(ac_s1 F + 504, ac_s1 F + 512)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (MI2 : mem_inv psegs m2),
    forall (C504' : rw_cells psegs m2 (ac_s1 F + 504) [C8 (wz 0)]),
    forall (HW1 : Forall (ArmTopKitA.VSw F) W1),
    forall (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m1 c3),
    forall (PR01 : presFA AI F (winVA F) m m1),
    forall (PS1 : L27.pscr27A F m1 j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (HW2 : Forall (L27.word_ivA F) [(ac_s1 F + 504, ac_s1 F + 512)]),
    forall (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m2 c3),
    forall (PS2 : L27.pscr27A F m2 j0 w144 w152 w160 w168 w232 w360 (wz 0) j24),
    forall (LA2 LBL2 : list ablk3),
    forall (errv2 : word),
    forall (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d2 s m2 c3 LA2 LBL2 errv2),
    forall (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SW2 : stk_shw psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SZ42 : shz0 psegs m2 (ac_s1 F + ASpFrame.A_SCR4) 32),
    forall (slot : N),
    forall (e : handle zobj),
    forall (d3 : DS),
    forall (s3' : PStateA),
    forall (RNG3 : footprint),
    forall (FPK3 : AFpZone.fpk (ac_L F) RNG RNG3),
    forall (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
    forall (FR3 : bvmap 5 word),
    forall (fc3 : bv 32),
    forall (m3 : mem),
    forall (c4 : vmc),
    forall (pv : Z),
    forall (FRM3 : frm0 fc3),
    forall (MC3 : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (bs : list Z),
    forall (OC3 : rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (SE3 : m3 (wa (shadow_of (ac_s1 F + 504))) = m2 (wa (shadow_of (ac_s1 F + 504)))),
    forall (SWV3 : wview psegs m2 (wa (shadow_of (ac_s1 F + 504))) <> None -> wview psegs m3 (wa (shadow_of (ac_s1 F + 504))) <> None),
    forall (PR23 : presFA AI F (A_hgetS.hgWinA F (ac_s1 F + 504)) m2 m3),
    forall (DI3 : dinv d3),
    forall (MF23 : A_ksiteS.mfA 1 d2 d3),
    forall (DH3 : d_h d3 = d_h d2),
    forall (PWS3 : pws c4 = pws c3),
    forall (AR3 : mv_arena c4 = mv_arena c3),
    forall (DA3 : d_arena d3 = d_arena d2),
    forall (PV : 0 < pv < 2 ^ 64),
    forall (SL : (slot < 16)%N),
    forall (NE : nthN slot (d_h d3) h_empty = e),
    forall (KE : h_kind e = 1 + flag_val c P),
    forall (PSV : nthN slot (pws c4) 0 = pv),
    forall (NR : 0 <= h_n e < 2 ^ 64),
    forall (VB : V_A F + A_V_SIZE <= ac_sp F),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (PSL1 : pslotsA F m1),
    forall (PSL2 : pslotsA F m2),
    forall (PSL3 : pslotsA F m3),
    forall (PS3 : L27.pscr27A F m3 j0 w144 w152 w160 w168 w232 w360 (wz (zlength bs)) j24),
    forall (FP3 : fpA F RNG3),
    forall (PRA3 : presFA AI F (winArmA F) m m3),
    forall (MF03 : mf 1 d d3),
    forall (AF03 : arm_frame d d3),
    forall (FSTK3 : ExecF.rng RNG3 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (MC3' : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (MO3 : MemInvAo LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4 LA3 LBL3 errv3),
    forall (MI3 : mem_inv psegs m3),
    forall (SKIP3 : forall x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 : word, x22 = wz (Z.of_N 27) -> x20 = wz 2 -> EX.evtF psegs RNG3 (fun ms' : machine_state => ImplA.implMDA RNG3 (retD DSL_SKIP d3) s3' (fun (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p.1 p.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz W27.P27_RET_HGET) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (u8_val (flag_vmc c P) P)) x22 (wz (shadow_of (ac_fr F))) x24 x25 (wz (V_A F)) (wz (V_A F + 576)) u3 u4 u5 u6) FR3 (wz W27.P27_SKIP) fc3 None m3 (seg_rom psegs))),
    forall (LL : LibRepA.lib_lawsA LIB LibRepA.hpA),
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c4),
    forall (WF3 : vm_wf d3),
    forall (LR3 : LIB m3 d3 (pws c4) LA3 LBL3),
    forall (IE : In e (d_h d3)),
    forall (o : zobj),
    forall (HPE : h_p e = Some o),
    forall (OB : o = ZO_raw bs \/ o = ZO_zbuf bs),
    forall (ZB : zobj_bytes o = bs),
    forall (HNE : h_n e = zlength bs),
    forall (BAT : bytes_at psegs m3 (nthN slot (pws c4) 0) (to_bytes bs)),
    forall (pb : aptrA),
    forall (Ab tb : Z),
    forall (INA : In (pb, Ab, tb) (lib_arenaA LA3)),
    forall (PSA : nthN slot (pws c4) 0 = Ab + 16),
    forall (TBB : 16 + zlength bs <= tb),
    forall (S1 : zlength bs <> 0),
    forall (PD3 : d_prog d3 = d_prog d),
    forall (PLP3 : 0 < Z.of_nat (length (d_prog d3))),
    let P3 : list byte := to_bytes (d_prog d3) in
    forall (V3 : VAT psegs m3 (V_A F) c4),
    forall (PB3 : u8ro psegs m3 (mv_prog c4) P3),
    forall (MI3' : mem_inv psegs m3),
    forall (PRE3 : u8_pre (V_A F) c4 P3),
    forall (FOK3 : flag_ok c4),
    forall (STK3 : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (LO3 : ac_lo F + 4096 <= ac_sp F),
    forall (ATL3 : ATOP <= ac_lo F),
    forall (VLO3 : V_A F + VSIZE <= ac_lo F),
    forall (PLO3 : mv_prog c4 + mv_prog_len c4 <= ac_lo F),
    forall (PLEN3 : 0 < mv_prog_len c4),
    forall (SHB3 : shbase_ok psegs m3),
    forall (SZV3 : shz0 psegs m3 (V_A F) VSIZE),
    forall (SZP3 : shz psegs m3 (mv_prog c4) (mv_prog_len c4)),
    forall (AMV3 : amem_rng (V_A F) VSIZE),
    forall (AMP3 : amem_rng (mv_prog c4) (mv_prog_len c4)),
    forall (IHV3 : 6533120 <= V_A F),
    forall (RST3 : ExecF.rng RNG3 (ac_lo F) (ac_sp F - ac_lo F)),
    forall (RIM3 : ExecF.rng RNG3 AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (RV3 : ExecF.rng RNG3 (V_A F) VSIZE),
    forall (RVS3 : ExecF.rng RNG3 (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))),
    forall (RP3 : ExecF.rng RNG3 (mv_prog c4) (mv_prog_len c4)),
    forall (RPS3 : ExecF.rng RNG3 (shadow_of (mv_prog c4)) (Z.of_nat (nshz (mv_prog c4) (mv_prog_len c4)))),
    forall (E5 : (choiceDA 255 (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).2).2 = D27.L5.u5_dsA d3 5),
    forall (EO : (ArmKitM1A.u16DA d3).1 = u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3),
    forall (EL : (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).1 = u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3),
    forall (EM : Z.of_N (choiceDA 255 (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).2).1 = u8_val (D27.L5.u5_vsA c4 4) P3 mod 255),
    forall (Q144 : rw_cells psegs m3 (ac_s1 F + 144) [C8 w144]),
    forall (Q152 : rw_cells psegs m3 (ac_s1 F + 152) [C8 w152]),
    forall (Q160 : rw_cells psegs m3 (ac_s1 F + 160) [C8 w160]),
    forall (Q168 : rw_cells psegs m3 (ac_s1 F + 168) [C8 w168]),
    forall (Q232 : rw_cells psegs m3 (ac_s1 F + 232) [C8 w232]),
    forall (Q360 : rw_cells psegs m3 (ac_s1 F + 360) [C8 w360]),
    forall (Q504 : rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (BR : 0 <= u8_val (flag_vmc c P) P < 256),
    forall (ML16 : ac_lo F + 16 <= ac_sp F),
    forall (MSB0 : 0 <= ac_s1 F),
    forall (MSBB : ac_s1 F + 536 <= 2 ^ 64),
    forall (MSPS : ac_sp F <= ac_s1 F),
    forall (MNR : 0 < zlength bs < 2 ^ 64),
    forall (MR144 : EX.rng RNG3 (ac_s1 F + 144) 32),
    forall (MR232 : EX.rng RNG3 (ac_s1 F + 232) 8),
    forall (MR360 : EX.rng RNG3 (ac_s1 F + 360) 8),
    forall (MR504 : EX.rng RNG3 (ac_s1 F + 504) 8),
    forall (m4 : mem),
    forall (y1 y12 y13 y14 y15 : word),
    forall (MU4 : munch (M27.W27mid (ac_s1 F) (V_A F) (ac_sp F)) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (MI4 : mem_inv psegs m4),
    forall (V4 : VAT psegs m4 (V_A F) (M27.L5.u5_vsA c4 5)),
    forall (PB4 : u8ro psegs m4 (mv_prog c4) P3),
    forall (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (SHB4 : shbase_ok psegs m4),
    forall (SZV4 : shz0 psegs m4 (V_A F) VSIZE),
    forall (SZP4 : shz psegs m4 (mv_prog c4) (mv_prog_len c4)),
    forall (D144 : rw_cells psegs m4 (ac_s1 F + 144) [C8 (wz (u8_val (M27.L5.u5_vsA c4 3) P3))]),
    forall (D152 : rw_cells psegs m4 (ac_s1 F + 152) [C8 (wz (u8_val (M27.L5.u5_vsA c4 2) P3))]),
    forall (D160 : rw_cells psegs m4 (ac_s1 F + 160) [C8 (wz (flag_val c P))]),
    forall (D168 : rw_cells psegs m4 (ac_s1 F + 168) [C8 (wz (1 + flag_val c P))]),
    let off : Z := (u8_val (L5.u5_vsA c4 0) P3 + 256 * u8_val (L5.u5_vsA c4 1) P3) mod zlength bs in
    forall (D232 : rw_cells psegs m4 (ac_s1 F + 232) [C8 (wz off)]),
    forall (D360 : rw_cells psegs m4 (ac_s1 F + 360) [C8 (wz (Z.of_N 27))]),
    forall (D504 : rw_cells psegs m4 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (MC4 : MemInvAc LIB hp AI glob_shzA F RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5)),
    forall (PSL4 : pslotsA F m4),
    forall (PS4 : L27.pscr27A F m4 j0 (wz (u8_val (M27.L5.u5_vsA c4 3) P3)) (wz (u8_val (M27.L5.u5_vsA c4 2) P3)) (wz (flag_val c P)) (wz (1 + flag_val c P)) (wz off) (wz (Z.of_N 27)) (wz (zlength bs)) j24),
    forall (PR34 : presFA AI F (winArmA F) m3 m4),
    forall (PRA4 : presFA AI F (winArmA F) m m4),
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) (L5.u5_dsA d3 5) (L5.u5_vsA c4 5)),
    forall (WF5 : vm_wf (L5.u5_dsA d3 5)),
    forall (K35 : AKitDefs.dkeepA d3 (L5.u5_dsA d3 5)),
    forall (MF35 : mf 0 d3 (L5.u5_dsA d3 5)),
    forall (DI35 : dinv d3 -> dinv (L5.u5_dsA d3 5)),
    forall (DI5 : dinv (L5.u5_dsA d3 5)),
    forall (MF05 : mf 1 d (L5.u5_dsA d3 5)),
    forall (AF05 : arm_frame d (L5.u5_dsA d3 5)),
    forall (MZ : u8_val (flag_vmc c P) P mod 3 = 1 \/ zlength bs <= AddrAU.dz_read_stage),
    forall (MEQ : (mode =? 1)%N = (u8_val (flag_vmc c P) P mod 3 =? 1)),
    forall (RO0 : 0 <= u8_val (L5.u5_vsA c4 0) P3 < 256),
    forall (RO1 : 0 <= u8_val (L5.u5_vsA c4 1) P3 < 256),
    let newn : Z := if u8_val (flag_vmc c P) P mod 3 =? 1 then if off =? 0 then 1 else off else zlength bs in
    forall (OFR : 0 <= off < zlength bs /\ off <= 65535),
    forall (NB1 : 1 <= newn <= zlength bs /\ newn <= AddrAU.dz_read_stage),
    forall (LZN : Z.of_nat (length (zfirstn newn bs)) = newn),
    forall (LZ6 : Z.of_nat (length (zfirstn newn bs)) <= AddrAU.dz_read_stage),
    forall (LZT : (N.of_nat (length (zfirstn newn bs)) + 0)%N = Z.to_N newn),
    forall (LA4 LBL4 : list ablk3),
    forall (errv4 : word),
    forall (MO4 : MemInvAo LIB hp AI glob_shzA F RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5) LA4 LBL4 errv4),
    forall (HP4 : AMalloc_iface.AHEAP AI (ac_L F) RNG3 (psa_m s3') (map to_ablock (ac_lb F ++ LA4 ++ LBL4) ++ ac_fk F) m4),
    forall (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (SZ4 : stk_shz0 psegs m4 (ac_sp F) ARM_STACK_A),
    forall (s6 : PStateA),
    forall (RNG6 : footprint),
    forall (FPLE6 : ITreeAU2.fp_le RNG3 RNG6),
    forall (z0 zz1 zz2 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 : word),
    forall (m6 : mem),
    forall (ZC6 : zalloc_siteA_r2.zsite_commonA AI glob_shzA F s3' s6 (L5.u5_dsA d3 5) LA4 LBL4 (ac_sp F) m4 m6 errv4),
    forall (VH6 : zalloc_siteA_r2.AS.vhull_okA RNG6 m6 (zalloc_siteA_r2.AS.V_A F)),
    forall (p : aptrA),
    forall (A : Z),
    let tb6 : Z := 16 + newn in
    forall (BR6 : ABase.ablock_range A tb6),
    forall (LIVE6 : zalloc_siteA_r2.DSt.d_live (L5.u5_dsA d3 5) + tb6 <= 4194304),
    let c6 : vmc := set_arena (L5.u5_vsA c4 5) A (mv_live (L5.u5_vsA c4 5) + tb6) in
    forall (V6 : zalloc_siteA_r2.VC.VAT psegs m6 (zalloc_siteA_r2.AS.V_A F) c6),
    let d6 : DS := A_zallocA.zgrantA (L5.u5_dsA d3 5) p tb6 in
    forall (REL6 : zalloc_siteA_r2.VR.vm_rel hp (zalloc_siteA_r2.AS.ac_pay F) (zalloc_siteA_r2.AS.ac_cfg F) d6 c6),
    forall (WF6 : zalloc_siteA_r2.VR.vm_wf d6),
    forall (CH6 : zalloc_siteA_r2.VR.arena_chain psegs m6 A (zalloc_siteA_r2.DSt.d_arena d6) ((p, A, tb6) :: LA4)),
    forall (SCR6 : zalloc_siteA_r2.AS.scratch_okA m6 d6 ((p, A, tb6) :: LA4)),
    forall (HP6 : AMalloc_iface.AHEAP AI (zalloc_siteA_r2.AS.ac_L F) RNG6 (zalloc_siteA_r2.MA.psa_m s6) (zalloc_siteA_r2.MI.LBa F ((p, A, tb6) :: LA4) LBL4) m6),
    forall (LR6 : LIB m6 (L5.u5_dsA d3 5) (zalloc_siteA_r2.AS.pws (L5.u5_vsA c4 5)) LA4 LBL4),
    forall (BLK6 : rw_cells psegs m6 (A + 16) [CB (Z.to_nat newn) (repeat (Z_to_bv 8 0) (Z.to_nat newn))]),
    forall (RA6 : ExecF.rng RNG6 A tb6),
    forall (RSA6 : ExecF.rng RNG6 (AsanEmbed.shad A) (AsanEmbed.shlen (tb6 + 7))),
    forall (FK6 : AFpZone.fpk (ac_L F) RNG RNG6),
    forall (FP6 : fpA F RNG6),
    forall (MI6 : mem_inv psegs m6),
    forall (STA6 : stk psegs m6 (zalloc_siteA_r2.AS.ac_lo F) (zalloc_siteA_r2.AS.ac_sp F)),
    forall (ERR6 : rw_cells psegs m6 RERRNO_A [C4 errv4]),
    forall (AUX6 : rauxv_okA m6 (zalloc_siteA_r2.AS.ac_ab F)),
    forall (SOE6 : zalloc_siteA_r2.MA.psa_so s6 = zalloc_siteA_r2.MA.psa_so s3'),
    forall (AEF6 : zalloc_siteA_r2.VR.aef_cells psegs PAEF_BLOCK PAEF_EXT m6 (L5.u5_dsA d3 5)),
    forall (SO6 : stdout_file m6 (zalloc_siteA_r2.MA.psa_so s6)),
    forall (PAY6 : bytes_at psegs m6 (zalloc_siteA_r2.AS.ac_pay F) (to_bytes (zalloc_siteA_r2.DSt.d_prog (L5.u5_dsA d3 5)))),
    forall (CFG6 : bytes_at psegs m6 (zalloc_siteA_r2.AS.ac_cfg F) (to_bytes (zalloc_siteA_r2.DSt.d_cfg (L5.u5_dsA d3 5)))),
    forall (UP6 : zalloc_siteA_r2.AS.astdout_ptr_cells m6),
    forall (RT6 : RtCellsA.rt_cellsA m6),
    forall (SZ6 : stk_shz0 psegs m6 (zalloc_siteA_r2.AS.ac_sp F) zalloc_siteA_r2.AS.ARM_STACK_A),
    forall (SW6 : stk_shw psegs m6 (zalloc_siteA_r2.AS.ac_sp F) zalloc_siteA_r2.AS.ARM_STACK_A),
    forall (SZV6 : shz0 psegs m6 (zalloc_siteA_r2.AS.V_A F) zalloc_siteA_r2.AS.A_V_SIZE),
    forall (GS6 : glob_shzA m6),
    forall (FRK6 : forall (A0 : Z) (cs : list cell), rw_cells psegs m4 A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2 ^ 47 -> rw_cells psegs m6 A0 cs),
    forall (PR46 : zalloc_siteA_r2.AS.presFA AI F (zalloc_siteA_r2.AS.winVA F) m4 m6),
    forall (ZP6 : zalloc_siteA_r2.ZA.zpresA AI (zalloc_siteA_r2.MI.LBa F LA4 LBL4) (ac_sp F) (zalloc_siteA_r2.AS.V_A F) m4 m6),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + zlength (d_cfg (L5.u5_dsA d3 5)) <= ac_pay F),
    forall (IB34 : ac_pay F + zlength (d_prog (L5.u5_dsA d3 5)) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (PEN4m : PenvA.penvA_m m4),
    forall (PEN4r : PenvA.penvA_rng RNG3),
    forall (PEN6r : PenvA.penvA_rng RNG6),
    forall (PEN6mK : forall (L' : ABase.alayout) (RNG' : footprint) (st' : AsanCtrl.astate) (LB' : list ABase.ablock), AMalloc_iface.AHEAP AI L' RNG' st' LB' m6 -> PenvA.penvA_m m6),
    forall (PSL6 : pslotsA F m6),
    forall (PS6 : L27.pscr27A F m6 j0 (wz (u8_val (M27.L5.u5_vsA c4 3) P3)) (wz (u8_val (M27.L5.u5_vsA c4 2) P3)) (wz (flag_val c P)) (wz (1 + flag_val c P)) (wz off) (wz (Z.of_N 27)) (wz (zlength bs)) j24),
    forall (PRA6 : presFA AI F (winArmA F) m m6),
    forall (EA6 : d_arena d6 = (p, tb6) :: d_arena (L5.u5_dsA d3 5)),
    forall (EH6 : d_h d6 = d_h (L5.u5_dsA d3 5)),
    forall (ET6 : d_t d6 = d_t (L5.u5_dsA d3 5)),
    forall (EB6 : d_blocks d6 = d_blocks (L5.u5_dsA d3 5)),
    forall (EP6 : d_prog d6 = d_prog (L5.u5_dsA d3 5)),
    forall (EC6 : d_cfg d6 = d_cfg (L5.u5_dsA d3 5)),
    forall (EL6 : d_live d6 = d_live (L5.u5_dsA d3 5) + tb6),
    forall (LRG6 : LIB m6 d6 (pws c6) ((p, A, tb6) :: LA4) LBL4),
    forall (MO6 : MemInvAo LIB hp AI glob_shzA F RNG6 d6 s6 m6 c6 ((p, A, tb6) :: LA4) LBL4 errv4),
    forall (DI6 : dinv d6),
    forall (MF06 : mf 1 d d6),
    forall (HB6 : In (to_ablock (p, A, tb6)) (LBa F ((p, A, tb6) :: LA4) LBL4)),
    forall (AB0 : 6533120 <= A),
    forall (AB1 : 0 <= tb6),
    forall (AB2 : A + tb6 <= ATOP),
    forall (KH35 : d_h (L5.u5_dsA d3 5) = d_h d3),
    forall (NE5 : nthN slot (d_h (L5.u5_dsA d3 5)) h_empty = e),
    forall (BAT6 : bytes_at psegs m6 pv (to_bytes bs)),
    forall (pb6 : aptrA),
    forall (Ab6 tbs : Z),
    forall (INA6 : In (pb6, Ab6, tbs) (lib_arenaA LA4)),
    forall (PSA6 : pv = Ab6 + 16),
    forall (TBB6 : 16 + zlength bs <= tbs),
    forall (HBS : In (to_ablock (pb6, Ab6, tbs)) (LBa F ((p, A, tb6) :: LA4) LBL4)),
    forall (BS0 : ABase.AIMG_HI <= Ab6),
    forall (BS1 : 0 <= tbs),
    forall (BS2 : Ab6 + tbs <= ATOP),
    forall (APART : A + tb6 <= Ab6 \/ Ab6 + tbs <= A),
    forall (SHP : shz psegs m6 pv newn),
    forall (AWP : Callee6a.asan_win m6 pv newn),
    forall (RP : ExecF.rng RNG6 pv newn),
    forall (WSP : CalleeF6a.win_shad_rng RNG6 pv newn),
    forall (SHQ : shz psegs m6 (A + 16) newn),
    forall (AWQ : Callee6a.asan_win m6 (A + 16) newn),
    forall (RQ : ExecF.rng RNG6 (A + 16) newn),
    forall (WSQ : CalleeF6a.win_shad_rng RNG6 (A + 16) newn),
    forall (BSP : bv_unsigned (wz (ac_sp F)) = ac_sp F),
    forall (RD : rdn psegs m6 (wa pv) (Z.to_nat newn) = Some (firstn (Z.to_nat newn) (skipn 0 (to_bytes bs)))),
    forall (MAPQ : MemRel.mapped m6 (A + 16) newn),
    forall (SZW : stk_shz0 psegs m6 (ac_sp F) Callee6a.AM_STK),
    forall (MAPS : MemRel.mapped m6 (ac_sp F - Callee6a.AM_STK) Callee6a.AM_STK),
    forall (FSTK6 : ExecF.rng RNG6 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG6 : ExecF.rng RNG6 AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (q0 q1 q2 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 : word),
    forall (m7 : mem),
    let bsc : list byte := firstn (Z.to_nat newn) (to_bytes bs) in
    forall (AG7 : MemRel.agree_out (stk_out (ac_sp F) Callee6a.AM_STK) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m6 (SymEx2Expr.zw (A + 16)) bsc) m7),
    forall (SZ7 : stk_shz0 Segs6a.s6a_segs m7 (ac_sp F) Callee6a.AM_STK),
    forall (GR7 : forall x : word, m6 x <> None -> m7 x <> None),
    forall (MI7 : mem_inv Segs6a.s6a_segs m7),
    forall (LTB : length bsc = Z.to_nat newn),
    forall (WB7 : forall x : word, ~ A + 16 <= bv_unsigned x < A + 16 + newn -> ~ MemRel.in_franges (stk_out (ac_sp F) Callee6a.AM_STK) (bv_unsigned x) -> m7 x = m6 x),
    forall (OUTS : forall a : Z, ~ ac_sp F - 4096 <= a < ac_sp F -> ~ shadow_of (ac_sp F - 4096) <= a < shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096) -> ~ MemRel.in_franges (stk_out (ac_sp F) Callee6a.AM_STK) a),
    forall (SZW6u : u8ro psegs m6 (shadow_of (ac_sp F - 4096)) (repeat (Z_to_bv 8 0) (nshz (ac_sp F - 4096) 4096))),
    forall (SZ7u : u8ro Segs6a.s6a_segs m7 (shadow_of (ac_sp F - 4096)) (repeat (Z_to_bv 8 0) (nshz (ac_sp F - 4096) 4096))),
    forall (SHL7 : 6533120 <= shadow_of (ac_sp F - 4096)),
    forall (E67 : forall a : Z, 0 <= a < 2 ^ 64 -> ~ A + 16 <= a < A + 16 + newn -> ~ ac_sp F - 4096 <= a < ac_sp F -> m7 (wa a) = m6 (wa a)),
    forall (HP6h : AMalloc_iface.AHEAP AI (ac_L F) RNG6 (psa_m s6) ({| ArmTopKitA.AB.ab_kind := ABase.ABHeap p; ArmTopKitA.AB.ab_addr := A; ArmTopKitA.AB.ab_size := tb6 |} :: LBa F LA4 LBL4) m6),
    forall (ZP67 : A_zallocA.zpresA AI (LBa F LA4 LBL4) (ac_sp F) (V_A F) m6 m7),
    forall (ZP47 : A_zallocA.zpresA AI (LBa F LA4 LBL4) (ac_sp F) (V_A F) m4 m7),
    let W7 : list (Z * Z) := [(A + 16, A + 16 + newn); (ac_sp F - 4096, ac_sp F); (shadow_of (ac_sp F - 4096), shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096))] in
    forall (MU67 : munch W7 m6 m7),
    forall (HP7 : AMalloc_iface.AHEAP AI (ac_L F) RNG6 (psa_m s6) ({| ArmTopKitA.AB.ab_kind := ABase.ABHeap p; ArmTopKitA.AB.ab_addr := A; ArmTopKitA.AB.ab_size := tb6 |} :: LBa F LA4 LBL4) m7),
    forall (BK6 : 6533120 <= A /\ A + tb6 <= 2147446784 \/ 17594333495296 <= A /\ A + tb6 <= ATOP),
    forall (BT6 : A + tb6 <= ATOP),
    forall (SZV7 : shz0 psegs m7 (V_A F) VSIZE),
    forall (RT7 : RtCellsA.rt_cellsA m7),
    forall (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (COM7 : A_sitesA.zsite_commonA AI glob_shzA F s3' s6 (L5.u5_dsA d3 5) LA4 LBL4 (ac_sp F) m4 m7 errv4),
    forall (VH7 : vhull_okA RNG6 m7 (V_A F)),
    forall (CH7o : arena_chain psegs m7 (mv_arena (L5.u5_vsA c4 5)) (d_arena (L5.u5_dsA d3 5)) LA4),
    forall (SCR7o : scratch_okA m7 (L5.u5_dsA d3 5) LA4),
    forall (LR7o : LIB m7 (L5.u5_dsA d3 5) (pws (L5.u5_vsA c4 5)) LA4 LBL4),
    forall (MI7' : mem_inv psegs m7),
    forall (STK7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (ERR7 : rw_cells psegs m7 RERRNO_A [C4 errv4]),
    forall (AUX7 : rauxv_okA m7 (ac_ab F)),
    forall (SOE7 : psa_so s6 = psa_so s3'),
    forall (AEF7 : aef_cells psegs PAEF_BLOCK PAEF_EXT m7 (L5.u5_dsA d3 5)),
    forall (SO7 : stdout_file m7 (psa_so s6)),
    forall (PAY7 : bytes_at psegs m7 (ac_pay F) (to_bytes (d_prog (L5.u5_dsA d3 5)))),
    forall (CFG7 : bytes_at psegs m7 (ac_cfg F) (to_bytes (d_cfg (L5.u5_dsA d3 5)))),
    forall (UP7 : astdout_ptr_cells m7),
    forall (RT7' : RtCellsA.rt_cellsA m7),
    forall (SZ07 : stk_shz0 psegs m7 (ac_sp F) ARM_STACK_A),
    forall (SW7 : stk_shw psegs m7 (ac_sp F) ARM_STACK_A),
    forall (SZV7' : shz0 psegs m7 (V_A F) A_V_SIZE),
    forall (GS7 : glob_shzA m7),
    forall (FRK7 : forall (A0 : Z) (cs : list cell), rw_cells psegs m4 A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2 ^ 47 -> rw_cells psegs m7 A0 cs),
    forall (PR47 : presFA AI F (winVA F) m4 m7),
    forall (ZP47' : A_zallocA.zpresA AI (LBa F LA4 LBL4) (ac_sp F) (V_A F) m4 m7),
    forall (cf : Z),
    forall (INF : In {| ArmTopKitA.AB.ab_kind := ABase.ABFake cf; ArmTopKitA.AB.ab_addr := ac_fr F; ArmTopKitA.AB.ab_size := AFake_iface.fk_fsize cf |} (ac_fk F)),
    forall (VSZ : A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize cf),
    forall (VAP : A + tb6 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cf <= A),
    forall (V7 : VAT psegs m7 (V_A F) c6),
    forall (CH7 : arena_chain psegs m7 (mv_arena c6) (d_arena d6) ((p, A, tb6) :: LA4)),
    forall (SCR7 : scratch_okA m7 d6 ((p, A, tb6) :: LA4)),
    forall (HP7g : AMalloc_iface.AHEAP AI (ac_L F) RNG6 (psa_m s6) (LBa F ((p, A, tb6) :: LA4) LBL4) m7),
    forall (LR7 : LIB m7 d6 (pws c6) ((p, A, tb6) :: LA4) LBL4),
    forall (PEN7m : PenvA.penvA_m m7),
    forall (MO7 : MemInvAo LIB hp AI glob_shzA F RNG6 d6 s6 m7 c6 ((p, A, tb6) :: LA4) LBL4 errv4),
    forall (BW7 : bytes_at psegs m7 (A + 16) bsc),
    forall (PSL7 : pslotsA F m7),
    forall (PS7 : L27.pscr27A F m7 j0 (wz (u8_val (M27.L5.u5_vsA c4 3) P3)) (wz (u8_val (M27.L5.u5_vsA c4 2) P3)) (wz (flag_val c P)) (wz (1 + flag_val c P)) (wz off) (wz (Z.of_N 27)) (wz (zlength bs)) j24),
    forall (PRA7 : presFA AI F (winArmA F) m m7),
    forall (Y144 : rw_cells psegs m7 (ac_s1 F + 144) [C8 (wz (u8_val (M27.L5.u5_vsA c4 3) P3))]),
    forall (Y152 : rw_cells psegs m7 (ac_s1 F + 152) [C8 (wz (u8_val (M27.L5.u5_vsA c4 2) P3))]),
    forall (Y160 : rw_cells psegs m7 (ac_s1 F + 160) [C8 (wz (flag_val c P))]),
    forall (Y168 : rw_cells psegs m7 (ac_s1 F + 168) [C8 (wz (1 + flag_val c P))]),
    forall (Y232 : rw_cells psegs m7 (ac_s1 F + 232) [C8 (wz off)]),
    forall (Y360 : rw_cells psegs m7 (ac_s1 F + 360) [C8 (wz (Z.of_N 27))]),
    forall (Y504 : rw_cells psegs m7 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (FSTK7 : ExecF.rng RNG6 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (RX144 : EX.rng RNG6 (ac_s1 F + 144) 16),
    forall (RX88 : EX.rng RNG6 (ac_s1 F + 88) 8),
    forall (RO2 : 0 <= u8_val (L5.u5_vsA c4 2) P3 < 256),
    forall (RO3 : 0 <= u8_val (L5.u5_vsA c4 3) P3 < 256),
    forall (RO4 : 0 <= u8_val (L5.u5_vsA c4 4) P3 < 256),
    forall (MDR : 0 <= u8_val (flag_vmc c P) P mod 3 <= 2),
    forall (TBC : to_bytes (map byte_of (zfirstn newn bs) ++ repeatN 0 0) = bsc),
    forall (CPR : Forall (fun b : Z => 0 <= b < 256) (map byte_of (zfirstn newn bs) ++ repeatN 0 0)),
    forall (CPL : zlength (map byte_of (zfirstn newn bs) ++ repeatN 0 0) = newn),
    forall (HSA : forall (j : N) (ob : zobj), (j < 16)%N -> h_p (nthN j (d_h (L5.u5_dsA d3 5)) h_empty) = Some ob -> lib_payload (Some ob) = true -> ~ A <= nthN j (pws c6) 0 < A + tb6),
    forall (HSC : forall j : N, (j < 16)%N -> h_p (nthN j (d_h (L5.u5_dsA d3 5)) h_empty) <> None -> nthN j (pws c6) 0 <> A + 16),
    forall (AL4 : (4 <= length (d_arena (L5.u5_dsA d3 5)))%nat),
    forall (PLP6 : 0 < Z.of_nat (length (d_prog d6))),
    EX.evtF psegs RNG6 (fun ms' : machine_state => ImplA.implMDA RNG6 ((' (copy', lenr) <- (if (mode =? 0)%N then ret (set_nthN (Z.to_N off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) (Z.lxor (nthN (Z.to_N off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) 0) (1 + u8_val (D27.L5.u5_vsA c4 4) P3 mod 255)), 0) else if (mode =? 2)%N then fb <- dsl_fill (Z.to_N (if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs));; ret (firstn (Z.to_nat off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) ++ fb ++ skipn (Z.to_nat (off + (if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs))) (map byte_of (zfirstn newn bs) ++ repeatN 0 0), if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs) else ret (map byte_of (zfirstn newn bs) ++ repeatN 0 0, 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs));; znote psa_so set_so_psa (DslBytes.s "mutate kind=" ++ (if kf then DslBytes.s "zbuf" else DslBytes.s "raw") ++ DslBytes.s " mode=" ++ udecN mode ++ DslBytes.s " src=" ++ udecZ (zlength bs) ++ DslBytes.s " off=" ++ udecZ off ++ DslBytes.s " len=" ++ udecZ (if (mode =? 2)%N then lenr else 0) ++ DslBytes.s " mask=" ++ hex2 (1 + u8_val (D27.L5.u5_vsA c4 4) P3 mod 255) ++ nl);;; zreport psa_so set_so_psa (DslBytes.s "  out") 0 copy';;; dsl_hput Lz (z_killD zkill_def zkill_inf) (1 + flag_val c P) (Some (obj_of_kind (1 + flag_val c P) copy')) newn;;; ret DSL_OK) d6) s6 (fun (p0 : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p0.1 p0.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz W27.P27_RET_MC) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) q0 q1 q2 s0 (wz (ac_s1 F)) (wz (A + 16)) qa1 qa2 qa3 qa4 qa5 qa6 qa7 (wz (zlength bs)) (wz pv) (wz (A + 16)) (wz newn) (wz (Z.of_N 27)) (wz (shadow_of (ac_fr F))) (wz (u8_val (flag_vmc c P) P mod 3)) (wz (u8_val (M27.L5.u5_vsA c4 4) P3)) (wz (V_A F)) (wz (V_A F + 576)) q3 q4 q5 q6) FR3 (wz W27.P27_RET_MC) fc3 None m7 (seg_rom AImg.asegs)).
  Proof.
    intros F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO P PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 kf KFV mode MDV d2 c3 REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 W1 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 bs OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1 PD3 PLP3 P3 V3 PB3 MI3' PRE3 FOK3 STK3 LO3 ATL3 VLO3 PLO3 PLEN3 SHB3 SZV3 SZP3 AMV3 AMP3 IHV3 RST3 RIM3 RV3 RVS3 RP3 RPS3 E5 EO EL EM Q144 Q152 Q160 Q168 Q232 Q360 Q504 BR ML16 MSB0 MSBB MSPS MNR MR144 MR232 MR360 MR504 m4 y1 y12 y13 y14 y15 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4 D144 D152 D160 D168 off D232 D360 D504 MC4 PSL4 PS4 PR34 PRA4 REL5 WF5 K35 MF35 DI35 DI5 MF05 AF05 MZ MEQ RO0 RO1 newn OFR NB1 LZN LZ6 LZT LA4 LBL4 errv4 MO4 HP4 STK4 SZ4 s6 RNG6 FPLE6 z0 zz1 zz2 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 m6 ZC6 VH6 p A tb6 BR6 LIVE6 c6 V6 d6 REL6 WF6 CH6 SCR6 HP6 LR6 BLK6 RA6 RSA6 FK6 FP6 MI6 STA6 ERR6 AUX6 SOE6 AEF6 SO6 PAY6 CFG6 UP6 RT6 SZ6 SW6 SZV6 GS6 FRK6 PR46 ZP6 IB14 IB24 IB34 PEN4m PEN4r PEN6r PEN6mK PSL6 PS6 PRA6 EA6 EH6 ET6 EB6 EP6 EC6 EL6 LRG6 MO6 DI6 MF06 HB6 AB0 AB1 AB2 KH35 NE5 BAT6 pb6 Ab6 tbs INA6 PSA6 TBB6 HBS BS0 BS1 BS2 APART SHP AWP RP WSP SHQ AWQ RQ WSQ BSP RD MAPQ SZW MAPS FSTK6 FIMG6 q0 q1 q2 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 m7 bsc AG7 SZ7 GR7 MI7 LTB WB7 OUTS SZW6u SZ7u SHL7 E67 HP6h ZP67 ZP47 W7 MU67 HP7 BK6 BT6 SZV7 RT7 ST7 COM7 VH7 CH7o SCR7o LR7o MI7' STK7 ERR7 AUX7 SOE7 AEF7 SO7 PAY7 CFG7 UP7 RT7' SZ07 SW7 SZV7' GS7 FRK7 PR47 ZP47' cf INF VSZ VAP V7 CH7 SCR7 HP7g LR7 PEN7m MO7 BW7 PSL7 PS7 PRA7 Y144 Y152 Y160 Y168 Y232 Y360 Y504 FSTK7 RX144 RX88 RO2 RO3 RO4 MDR TBC CPR CPL HSA HSC AL4 PLP6.
        eapply (W27.au27_x FR3 fc3 _ RNG6 m7 (ac_s1 F) (zlength bs) (u8_val (flag_vmc c P) P mod 3) (u8_val (L5.u5_vsA c4 4) P3)
                  (u8_val (L5.u5_vsA c4 2) P3) (u8_val (L5.u5_vsA c4 3) P3));
          [ exact MSB0 | exact MSBB | exact MNR | exact MDR | exact RO4 | exact RO2 | exact RO3 | exact MI7
          | exact Y144 | exact Y152 | exact (L5.slot88A F m7 PSL7) | exact RX144 | exact RX88 | | | ].
        all: try rewrite <- KFV.
        2: {
          intros M1 w10 w11 w12 w13.
          assert (MN0 : (mode =? 0)%N = false).
          { destruct (N.eqb_spec mode 0) as [E|]; [| reflexivity]. exfalso. rewrite E in MDV. cbn in MDV. clear - MDV M1. lia. }
          assert (MN2 : (mode =? 2)%N = false).
          { destruct (N.eqb_spec mode 2) as [E|]; [| reflexivity]. exfalso. rewrite E in MDV. cbn in MDV. clear - MDV M1. lia. }
          rewrite <- MDV.
          eapply EX.evtF_mono.
          { eapply (mut27_joinA F RNG d m s0 RNG6 d6 s6 m7 c6 LA4 LBL4 errv4 FR3 fc3 kf mode (zlength bs) off
                      ((u8_val (L5.u5_vsA c4 2) P3 + 256 * u8_val (L5.u5_vsA c4 3) P3) mod zlength bs + 1)
                      (1 + (u8_val (L5.u5_vsA c4 2) P3 + 256 * u8_val (L5.u5_vsA c4 3) P3) mod zlength bs)
                      (1 + u8_val (L5.u5_vsA c4 4) P3 mod 255) newn A p (DState.d_arena (L5.u5_dsA d3 5))
                      (map byte_of (zfirstn newn bs) ++ repeatN 0%N 0) j0 _ _ j24 m7 (L5.u5_dsA d3 5) (pws (L5.u5_vsA c4 5)) LBL4 1).
            - exact AOK.
            - exact S1SP.
            - exact SLT.
            - exact NOK.
            - exact NLE.
            - exact NSK.
            - exact RM3.
            - exact FK6.
            - exact FP6.
            - exact MO7.
            - exact DI6.
            - lia.
            - unfold ARM_OUT_MAX, ARM_NOTES_MAX. lia.
            - exact MF06.
            - exact PSL7.
            - rewrite <- KFV in PS7. exact PS7.
            - exact PRA7.
            - exact FRM3.
            - exact PLP6.
            - clear - MDV MDR. lia.
            - exact MNR.
            - clear - OFR. lia.
            - pose proof (Z.mod_pos_bound (u8_val (L5.u5_vsA c4 2) P3 + 256 * u8_val (L5.u5_vsA c4 3) P3) (zlength bs) ltac:(clear - MNR; lia)).
              clear - H MNR. lia.
            - intros E. exfalso. rewrite E in MN2. discriminate.
            - pose proof (Z.mod_pos_bound (u8_val (L5.u5_vsA c4 4) P3) 255 ltac:(lia)). clear - H. lia.
            - clear - NB1. lia.
            - exact EA6.
            - reflexivity.
            - exact CPR.
            - exact CPL.
            - rewrite TBC. exact BW7.
            - intros j ob J HO PL. rewrite EH6 in HO. exact (HSA j ob J HO PL).
            - exact AL4.
            - intros j J HN. rewrite EH6 in HN. exact (HSC j J HN).
            - exact LR7o.
            - symmetry. exact ET6. }
          intros ms' H'.
          exact (tail_mode1A RNG6 kf mode (zlength bs) off
                   (1 + (u8_val (L5.u5_vsA c4 2) P3 + 256 * u8_val (L5.u5_vsA c4 3) P3) mod zlength bs)
                   (1 + u8_val (L5.u5_vsA c4 4) P3 mod 255) newn (map byte_of (zfirstn newn bs) ++ repeatN 0%N 0) d6 s6 _ ms'
                   MN0 MN2 H'). }
        2: {
          intros M0 w10 w11 w12 w13.
          assert (MN0 : (mode =? 0)%N = true).
          { apply N.eqb_eq. clear - MDV M0. lia. }
          assert (MN2 : (mode =? 2)%N = false).
          { destruct (N.eqb_spec mode 2) as [E|]; [| reflexivity]. exfalso. rewrite E in MDV. cbn in MDV. clear - MDV M0. lia. }
          assert (NEQ0 : newn = zlength bs) by (unfold newn; rewrite M0; reflexivity).
          assert (CBQ7 : rw_cells psegs m7 (A + 16) [CB (Z.to_nat newn) (to_bytes (map byte_of (zfirstn newn bs) ++ repeatN 0%N 0))]).
          { rewrite TBC. destruct BLK6 as [_ WR6]. split; [split|].
            - cbn [cells_wf cell_wf]. split; [exact LTB| exact I].
            - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact BW7.
            - cbn [cells_size csize] in WR6 |- *. eapply wr_at_transport; [exact WR6| exact (ShadowKitA.wmono_grow psegs _ _ GR7)]. }
          rewrite <- MDV.
          eapply EX.evtF_mono.
          { eapply (mut27_flipA F RNG d m s0 RNG6 d6 s6 m7 c6 LA4 LBL4 errv4 FR3 fc3 kf mode (zlength bs) off
                      ((u8_val (L5.u5_vsA c4 2) P3 + 256 * u8_val (L5.u5_vsA c4 3) P3) mod zlength bs + 1)
                      (1 + u8_val (L5.u5_vsA c4 4) P3 mod 255) newn A p (DState.d_arena (L5.u5_dsA d3 5))
                      (map byte_of (zfirstn newn bs) ++ repeatN 0%N 0) j0 _ _ j24 (L5.u5_dsA d3 5) 1).
            - exact AOK.
            - exact S1SP.
            - exact SLT.
            - exact NOK.
            - exact NLE.
            - exact NSK.
            - exact RM3.
            - exact FK6.
            - exact FP6.
            - exact MO7.
            - exact DI6.
            - clear. lia.
            - unfold ARM_OUT_MAX, ARM_NOTES_MAX. clear. lia.
            - exact MF06.
            - exact PSL7.
            - rewrite <- KFV in PS7. exact PS7.
            - exact PRA7.
            - exact FRM3.
            - exact PLP6.
            - apply N.eqb_eq. exact MN0.
            - exact MNR.
            - clear - OFR. lia.
            - rewrite NEQ0. clear - OFR. lia.
            - pose proof (Z.mod_pos_bound (u8_val (L5.u5_vsA c4 2) P3 + 256 * u8_val (L5.u5_vsA c4 3) P3) (zlength bs) ltac:(clear - MNR; lia)).
              clear - H MNR. lia.
            - pose proof (Z.mod_pos_bound (u8_val (L5.u5_vsA c4 4) P3) 255 ltac:(clear; lia)). clear - H. lia.
            - clear - NB1. lia.
            - exact EA6.
            - reflexivity.
            - exact CPR.
            - exact CPL.
            - exact CBQ7.
            - intros j ob J HO PL. rewrite EH6 in HO. exact (HSA j ob J HO PL).
            - exact AL4.
            - intros j J HN. rewrite EH6 in HN. exact (HSC j J HN).
            - exact LR7o.
            - exact (A_minvA.arena_chain_blocks_ofA _ _ _ _ CH7o).
            - exact EH6.
            - exact ET6.
            - exact EB6.
            - reflexivity. }
          intros ms' H'.
          exact (tail_mode0A RNG6 kf mode (zlength bs) off
                   (1 + (u8_val (L5.u5_vsA c4 2) P3 + 256 * u8_val (L5.u5_vsA c4 3) P3) mod zlength bs)
                   (1 + u8_val (L5.u5_vsA c4 4) P3 mod 255) newn (map byte_of (zfirstn newn bs) ++ repeatN 0%N 0) d6 s6 _ ms'
                   MN0 H'). }
        intros M2 w11 w12 w13.
        assert (MN0 : (mode =? 0)%N = false).
        { destruct (N.eqb_spec mode 0) as [E|]; [| reflexivity]. exfalso. rewrite E in MDV. cbn in MDV. clear - MDV M2. lia. }
        assert (MN2 : (mode =? 2)%N = true).
        { apply N.eqb_eq. clear - MDV M2. lia. }
        assert (NEQ2 : newn = zlength bs) by (unfold newn; rewrite M2; reflexivity).
        assert (CBQ7 : rw_cells psegs m7 (A + 16) [CB (Z.to_nat newn) (to_bytes (map byte_of (zfirstn newn bs) ++ repeatN 0%N 0))]).
        { rewrite TBC. destruct BLK6 as [_ WR6]. split; [split|].
          - cbn [cells_wf cell_wf]. split; [exact LTB| exact I].
          - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact BW7.
          - cbn [cells_size csize] in WR6 |- *. eapply wr_at_transport; [exact WR6| exact (ShadowKitA.wmono_grow psegs _ _ GR7)]. }
        rewrite <- MDV.
        eapply EX.evtF_mono.
        { eapply (mut27_fillA F RNG d m s0 RNG6 d6 s6 m7 c6 LA4 LBL4 errv4 FR3 fc3 kf mode (zlength bs) off
                    ((u8_val (L5.u5_vsA c4 2) P3 + 256 * u8_val (L5.u5_vsA c4 3) P3) mod zlength bs)
                    (1 + u8_val (L5.u5_vsA c4 4) P3 mod 255) newn A p (DState.d_arena (L5.u5_dsA d3 5))
                    (map byte_of (zfirstn newn bs) ++ repeatN 0%N 0) j0 _ _ j24 (L5.u5_dsA d3 5) 1).
          - exact AOK.
          - exact S1SP.
          - exact SLT.
          - exact NOK.
          - exact NLE.
          - exact NSK.
          - exact RM3.
          - exact FK6.
          - exact FP6.
          - exact MO7.
          - exact DI6.
          - clear. lia.
          - unfold ARM_OUT_MAX, ARM_NOTES_MAX. clear. lia.
          - exact MF06.
          - exact PSL7.
          - rewrite <- KFV in PS7. exact PS7.
          - exact PRA7.
          - exact FRM3.
          - exact PLP6.
          - apply N.eqb_eq. exact MN2.
          - exact MNR.
          - clear - OFR. lia.
          - exact NEQ2.
          - pose proof (Z.mod_pos_bound (u8_val (L5.u5_vsA c4 2) P3 + 256 * u8_val (L5.u5_vsA c4 3) P3) (zlength bs) ltac:(clear - MNR; lia)).
            clear - H MNR. lia.
          - pose proof (Z.mod_pos_bound (u8_val (L5.u5_vsA c4 4) P3) 255 ltac:(clear; lia)). clear - H. lia.
          - clear - NB1. lia.
          - exact EA6.
          - reflexivity.
          - exact CPR.
          - exact CPL.
          - exact CBQ7.
          - intros j ob J HO PL. rewrite EH6 in HO. exact (HSA j ob J HO PL).
          - exact AL4.
          - intros j J HN. rewrite EH6 in HN. exact (HSC j J HN).
          - exact LR7o.
          - exact (A_minvA.arena_chain_blocks_ofA _ _ _ _ CH7o).
          - exact EH6.
          - exact ET6.
          - exact EB6.
          - reflexivity. }
        intros ms' H'.
        exact (tail_mode2A RNG6 kf mode (zlength bs) off
                 (1 + (u8_val (L5.u5_vsA c4 2) P3 + 256 * u8_val (L5.u5_vsA c4 3) P3) mod zlength bs)
                 (1 + u8_val (L5.u5_vsA c4 4) P3 mod 255) newn (map byte_of (zfirstn newn bs) ++ repeatN 0%N 0) d6 s6 _ ms'
                 MN0 MN2 H').
  Qed.
  Lemma mut27_growBA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (SLT : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (FP : fpA F RNG),
    forall (c : vmc),
    forall (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (RV : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (FRM : frm0 fc),
    forall (ASITE : actx_siteA F),
    forall (MC0 : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (V : VAT psegs m (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (psa_so s)),
    let P : list byte := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegs m (ac_pay F) P),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (SPC : astdout_ptr_cells m),
    forall (MI : mem_inv psegs m),
    forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m),
    forall (VH : vhull_okA RNG m (V_A F)),
    forall (PEN : PenvA.penvA RNG m),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    let kf : bool := (flagD d).1 in
    forall (KFV : Z.b2z kf = flag_val c P),
    let mode : N := (choiceDA 3 (flagD d).2).1 in
    forall (MDV : Z.of_N mode = u8_val (flag_vmc c P) P mod 3),
    let d2 : DS := (choiceDA 3 (flagD d).2).2 in
    let c3 : vmc := set_pc (flag_vmc c P) (u8_pc (flag_vmc c P)) in
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c3),
    forall (WF2 : vm_wf d2),
    forall (K02 : AKitDefs.dkeepA d d2),
    forall (MF02 : mf 0 d d2),
    forall (DI2 : dinv d2),
    forall (FB : flag_val c P = 0 \/ flag_val c P = 1),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : forall b : ABase.ablock, In b (ac_fk F) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (VFK : exists c : Z, In {| ArmTopKitA.AB.ab_kind := ABase.ABFake c; ArmTopKitA.AB.ab_addr := ac_fr F; ArmTopKitA.AB.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ2 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (AMVa : amem_rng (V_A F) A_V_SIZE),
    forall (VIMa : 6533120 <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF2 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (ATR : atraces_okA (ac_L F)),
    forall (TOP47 : ABase.al_top (ac_L F) <= 2 ^ 47),
    forall (SLT47 : ac_s1 F + 536 <= 2 ^ 47),
    forall (V0 : VAT psegs m (V_A F) c),
    forall (PB0 : u8ro psegs m (mv_prog c) P),
    forall (MI0 : mem_inv psegs m),
    forall (PRE0 : u8_pre (V_A F) c P),
    forall (FOK0 : flag_ok c),
    forall (STK0 : stk psegs m (ac_lo F) (ac_sp F)),
    forall (LO4096 : ac_lo F + 4096 <= ac_sp F),
    forall (ATL : ATOP <= ac_lo F),
    forall (VLO : V_A F + VSIZE <= ac_lo F),
    forall (PLO : mv_prog c + mv_prog_len c <= ac_lo F),
    forall (PLEN : 0 < mv_prog_len c),
    forall (SHB0 : shbase_ok psegs m),
    forall (SZV0 : shz0 psegs m (V_A F) VSIZE),
    forall (SZP0 : shz psegs m (mv_prog c) (mv_prog_len c)),
    forall (AMV : amem_rng (V_A F) VSIZE),
    forall (AMP : amem_rng (mv_prog c) (mv_prog_len c)),
    forall (IHV : 6533120 <= V_A F),
    forall (RST : ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)),
    forall (RIM : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (RV1 : ExecF.rng RNG (V_A F) VSIZE),
    forall (RVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))),
    forall (RP1 : ExecF.rng RNG (mv_prog c) (mv_prog_len c)),
    forall (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (FIMGS : ExecF.rng RNG (shadow_of AddrAU.dz_read_stage) (shadow_of 6533120 - shadow_of AddrAU.dz_read_stage)),
    forall (FAKR : AFake_iface.afake_rng (ac_L F) RNG),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (j0 : list byte),
    forall (w144 w152 w160 w168 w232 w360 w504 : word),
    forall (j24 : list byte),
    forall (PS0 : L27.pscr27A F m j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (C504 : rw_cells psegs m (ac_s1 F + 504) [C8 w504]),
    forall (m1 m2 : mem),
    forall (z5 z13 z14 z15 z16 z17 : word),
    let W1 : list (Z * Z) := [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)] in
    forall (MU1 : munch W1 m m1),
    forall (WM1 : wmono psegs m m1),
    forall (MI1 : mem_inv psegs m1),
    forall (V1 : VAT psegs m1 (V_A F) c3),
    forall (PB1 : u8ro psegs m1 (mv_prog c) P),
    forall (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (SHB1 : shbase_ok psegs m1),
    forall (SZV1 : shz0 psegs m1 (V_A F) VSIZE),
    forall (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)),
    forall (MU2 : munch [(ac_s1 F + 504, ac_s1 F + 512)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (MI2 : mem_inv psegs m2),
    forall (C504' : rw_cells psegs m2 (ac_s1 F + 504) [C8 (wz 0)]),
    forall (HW1 : Forall (ArmTopKitA.VSw F) W1),
    forall (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m1 c3),
    forall (PR01 : presFA AI F (winVA F) m m1),
    forall (PS1 : L27.pscr27A F m1 j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (HW2 : Forall (L27.word_ivA F) [(ac_s1 F + 504, ac_s1 F + 512)]),
    forall (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m2 c3),
    forall (PS2 : L27.pscr27A F m2 j0 w144 w152 w160 w168 w232 w360 (wz 0) j24),
    forall (LA2 LBL2 : list ablk3),
    forall (errv2 : word),
    forall (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d2 s m2 c3 LA2 LBL2 errv2),
    forall (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SW2 : stk_shw psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SZ42 : shz0 psegs m2 (ac_s1 F + ASpFrame.A_SCR4) 32),
    forall (slot : N),
    forall (e : handle zobj),
    forall (d3 : DS),
    forall (s3' : PStateA),
    forall (RNG3 : footprint),
    forall (FPK3 : AFpZone.fpk (ac_L F) RNG RNG3),
    forall (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
    forall (FR3 : bvmap 5 word),
    forall (fc3 : bv 32),
    forall (m3 : mem),
    forall (c4 : vmc),
    forall (pv : Z),
    forall (FRM3 : frm0 fc3),
    forall (MC3 : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (bs : list Z),
    forall (OC3 : rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (SE3 : m3 (wa (shadow_of (ac_s1 F + 504))) = m2 (wa (shadow_of (ac_s1 F + 504)))),
    forall (SWV3 : wview psegs m2 (wa (shadow_of (ac_s1 F + 504))) <> None -> wview psegs m3 (wa (shadow_of (ac_s1 F + 504))) <> None),
    forall (PR23 : presFA AI F (A_hgetS.hgWinA F (ac_s1 F + 504)) m2 m3),
    forall (DI3 : dinv d3),
    forall (MF23 : A_ksiteS.mfA 1 d2 d3),
    forall (DH3 : d_h d3 = d_h d2),
    forall (PWS3 : pws c4 = pws c3),
    forall (AR3 : mv_arena c4 = mv_arena c3),
    forall (DA3 : d_arena d3 = d_arena d2),
    forall (PV : 0 < pv < 2 ^ 64),
    forall (SL : (slot < 16)%N),
    forall (NE : nthN slot (d_h d3) h_empty = e),
    forall (KE : h_kind e = 1 + flag_val c P),
    forall (PSV : nthN slot (pws c4) 0 = pv),
    forall (NR : 0 <= h_n e < 2 ^ 64),
    forall (VB : V_A F + A_V_SIZE <= ac_sp F),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (PSL1 : pslotsA F m1),
    forall (PSL2 : pslotsA F m2),
    forall (PSL3 : pslotsA F m3),
    forall (PS3 : L27.pscr27A F m3 j0 w144 w152 w160 w168 w232 w360 (wz (zlength bs)) j24),
    forall (FP3 : fpA F RNG3),
    forall (PRA3 : presFA AI F (winArmA F) m m3),
    forall (MF03 : mf 1 d d3),
    forall (AF03 : arm_frame d d3),
    forall (FSTK3 : ExecF.rng RNG3 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (MC3' : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (MO3 : MemInvAo LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4 LA3 LBL3 errv3),
    forall (MI3 : mem_inv psegs m3),
    forall (SKIP3 : forall x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 : word, x22 = wz (Z.of_N 27) -> x20 = wz 2 -> EX.evtF psegs RNG3 (fun ms' : machine_state => ImplA.implMDA RNG3 (retD DSL_SKIP d3) s3' (fun (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p.1 p.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz W27.P27_RET_HGET) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (u8_val (flag_vmc c P) P)) x22 (wz (shadow_of (ac_fr F))) x24 x25 (wz (V_A F)) (wz (V_A F + 576)) u3 u4 u5 u6) FR3 (wz W27.P27_SKIP) fc3 None m3 (seg_rom psegs))),
    forall (LL : LibRepA.lib_lawsA LIB LibRepA.hpA),
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c4),
    forall (WF3 : vm_wf d3),
    forall (LR3 : LIB m3 d3 (pws c4) LA3 LBL3),
    forall (IE : In e (d_h d3)),
    forall (o : zobj),
    forall (HPE : h_p e = Some o),
    forall (OB : o = ZO_raw bs \/ o = ZO_zbuf bs),
    forall (ZB : zobj_bytes o = bs),
    forall (HNE : h_n e = zlength bs),
    forall (BAT : bytes_at psegs m3 (nthN slot (pws c4) 0) (to_bytes bs)),
    forall (pb : aptrA),
    forall (Ab tb : Z),
    forall (INA : In (pb, Ab, tb) (lib_arenaA LA3)),
    forall (PSA : nthN slot (pws c4) 0 = Ab + 16),
    forall (TBB : 16 + zlength bs <= tb),
    forall (S1 : zlength bs <> 0),
    forall (PD3 : d_prog d3 = d_prog d),
    forall (PLP3 : 0 < Z.of_nat (length (d_prog d3))),
    let P3 : list byte := to_bytes (d_prog d3) in
    forall (V3 : VAT psegs m3 (V_A F) c4),
    forall (PB3 : u8ro psegs m3 (mv_prog c4) P3),
    forall (MI3' : mem_inv psegs m3),
    forall (PRE3 : u8_pre (V_A F) c4 P3),
    forall (FOK3 : flag_ok c4),
    forall (STK3 : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (LO3 : ac_lo F + 4096 <= ac_sp F),
    forall (ATL3 : ATOP <= ac_lo F),
    forall (VLO3 : V_A F + VSIZE <= ac_lo F),
    forall (PLO3 : mv_prog c4 + mv_prog_len c4 <= ac_lo F),
    forall (PLEN3 : 0 < mv_prog_len c4),
    forall (SHB3 : shbase_ok psegs m3),
    forall (SZV3 : shz0 psegs m3 (V_A F) VSIZE),
    forall (SZP3 : shz psegs m3 (mv_prog c4) (mv_prog_len c4)),
    forall (AMV3 : amem_rng (V_A F) VSIZE),
    forall (AMP3 : amem_rng (mv_prog c4) (mv_prog_len c4)),
    forall (IHV3 : 6533120 <= V_A F),
    forall (RST3 : ExecF.rng RNG3 (ac_lo F) (ac_sp F - ac_lo F)),
    forall (RIM3 : ExecF.rng RNG3 AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (RV3 : ExecF.rng RNG3 (V_A F) VSIZE),
    forall (RVS3 : ExecF.rng RNG3 (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))),
    forall (RP3 : ExecF.rng RNG3 (mv_prog c4) (mv_prog_len c4)),
    forall (RPS3 : ExecF.rng RNG3 (shadow_of (mv_prog c4)) (Z.of_nat (nshz (mv_prog c4) (mv_prog_len c4)))),
    forall (E5 : (choiceDA 255 (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).2).2 = D27.L5.u5_dsA d3 5),
    forall (EO : (ArmKitM1A.u16DA d3).1 = u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3),
    forall (EL : (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).1 = u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3),
    forall (EM : Z.of_N (choiceDA 255 (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).2).1 = u8_val (D27.L5.u5_vsA c4 4) P3 mod 255),
    forall (Q144 : rw_cells psegs m3 (ac_s1 F + 144) [C8 w144]),
    forall (Q152 : rw_cells psegs m3 (ac_s1 F + 152) [C8 w152]),
    forall (Q160 : rw_cells psegs m3 (ac_s1 F + 160) [C8 w160]),
    forall (Q168 : rw_cells psegs m3 (ac_s1 F + 168) [C8 w168]),
    forall (Q232 : rw_cells psegs m3 (ac_s1 F + 232) [C8 w232]),
    forall (Q360 : rw_cells psegs m3 (ac_s1 F + 360) [C8 w360]),
    forall (Q504 : rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (BR : 0 <= u8_val (flag_vmc c P) P < 256),
    forall (ML16 : ac_lo F + 16 <= ac_sp F),
    forall (MSB0 : 0 <= ac_s1 F),
    forall (MSBB : ac_s1 F + 536 <= 2 ^ 64),
    forall (MSPS : ac_sp F <= ac_s1 F),
    forall (MNR : 0 < zlength bs < 2 ^ 64),
    forall (MR144 : EX.rng RNG3 (ac_s1 F + 144) 32),
    forall (MR232 : EX.rng RNG3 (ac_s1 F + 232) 8),
    forall (MR360 : EX.rng RNG3 (ac_s1 F + 360) 8),
    forall (MR504 : EX.rng RNG3 (ac_s1 F + 504) 8),
    forall (m4 : mem),
    forall (y1 y12 y13 y14 y15 : word),
    forall (MU4 : munch (M27.W27mid (ac_s1 F) (V_A F) (ac_sp F)) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (MI4 : mem_inv psegs m4),
    forall (V4 : VAT psegs m4 (V_A F) (M27.L5.u5_vsA c4 5)),
    forall (PB4 : u8ro psegs m4 (mv_prog c4) P3),
    forall (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (SHB4 : shbase_ok psegs m4),
    forall (SZV4 : shz0 psegs m4 (V_A F) VSIZE),
    forall (SZP4 : shz psegs m4 (mv_prog c4) (mv_prog_len c4)),
    forall (D144 : rw_cells psegs m4 (ac_s1 F + 144) [C8 (wz (u8_val (M27.L5.u5_vsA c4 3) P3))]),
    forall (D152 : rw_cells psegs m4 (ac_s1 F + 152) [C8 (wz (u8_val (M27.L5.u5_vsA c4 2) P3))]),
    forall (D160 : rw_cells psegs m4 (ac_s1 F + 160) [C8 (wz (flag_val c P))]),
    forall (D168 : rw_cells psegs m4 (ac_s1 F + 168) [C8 (wz (1 + flag_val c P))]),
    let off : Z := (u8_val (L5.u5_vsA c4 0) P3 + 256 * u8_val (L5.u5_vsA c4 1) P3) mod zlength bs in
    forall (D232 : rw_cells psegs m4 (ac_s1 F + 232) [C8 (wz off)]),
    forall (D360 : rw_cells psegs m4 (ac_s1 F + 360) [C8 (wz (Z.of_N 27))]),
    forall (D504 : rw_cells psegs m4 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (MC4 : MemInvAc LIB hp AI glob_shzA F RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5)),
    forall (PSL4 : pslotsA F m4),
    forall (PS4 : L27.pscr27A F m4 j0 (wz (u8_val (M27.L5.u5_vsA c4 3) P3)) (wz (u8_val (M27.L5.u5_vsA c4 2) P3)) (wz (flag_val c P)) (wz (1 + flag_val c P)) (wz off) (wz (Z.of_N 27)) (wz (zlength bs)) j24),
    forall (PR34 : presFA AI F (winArmA F) m3 m4),
    forall (PRA4 : presFA AI F (winArmA F) m m4),
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) (L5.u5_dsA d3 5) (L5.u5_vsA c4 5)),
    forall (WF5 : vm_wf (L5.u5_dsA d3 5)),
    forall (K35 : AKitDefs.dkeepA d3 (L5.u5_dsA d3 5)),
    forall (MF35 : mf 0 d3 (L5.u5_dsA d3 5)),
    forall (DI35 : dinv d3 -> dinv (L5.u5_dsA d3 5)),
    forall (DI5 : dinv (L5.u5_dsA d3 5)),
    forall (MF05 : mf 1 d (L5.u5_dsA d3 5)),
    forall (AF05 : arm_frame d (L5.u5_dsA d3 5)),
    forall (MZ : u8_val (flag_vmc c P) P mod 3 = 1 \/ zlength bs <= AddrAU.dz_read_stage),
    forall (MEQ : (mode =? 1)%N = (u8_val (flag_vmc c P) P mod 3 =? 1)),
    forall (RO0 : 0 <= u8_val (L5.u5_vsA c4 0) P3 < 256),
    forall (RO1 : 0 <= u8_val (L5.u5_vsA c4 1) P3 < 256),
    let newn : Z := if u8_val (flag_vmc c P) P mod 3 =? 1 then if off =? 0 then 1 else off else zlength bs in
    forall (OFR : 0 <= off < zlength bs /\ off <= 65535),
    forall (NB1 : 1 <= newn <= zlength bs /\ newn <= AddrAU.dz_read_stage),
    forall (LZN : Z.of_nat (length (zfirstn newn bs)) = newn),
    forall (LZ6 : Z.of_nat (length (zfirstn newn bs)) <= AddrAU.dz_read_stage),
    forall (LZT : (N.of_nat (length (zfirstn newn bs)) + 0)%N = Z.to_N newn),
    forall (LA4 LBL4 : list ablk3),
    forall (errv4 : word),
    forall (MO4 : MemInvAo LIB hp AI glob_shzA F RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5) LA4 LBL4 errv4),
    forall (HP4 : AMalloc_iface.AHEAP AI (ac_L F) RNG3 (psa_m s3') (map to_ablock (ac_lb F ++ LA4 ++ LBL4) ++ ac_fk F) m4),
    forall (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (SZ4 : stk_shz0 psegs m4 (ac_sp F) ARM_STACK_A),
    forall (s6 : PStateA),
    forall (RNG6 : footprint),
    forall (FPLE6 : ITreeAU2.fp_le RNG3 RNG6),
    forall (z0 zz1 zz2 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 : word),
    forall (m6 : mem),
    forall (ZC6 : zalloc_siteA_r2.zsite_commonA AI glob_shzA F s3' s6 (L5.u5_dsA d3 5) LA4 LBL4 (ac_sp F) m4 m6 errv4),
    forall (VH6 : zalloc_siteA_r2.AS.vhull_okA RNG6 m6 (zalloc_siteA_r2.AS.V_A F)),
    forall (p : aptrA),
    forall (A : Z),
    let tb6 : Z := 16 + newn in
    forall (BR6 : ABase.ablock_range A tb6),
    forall (LIVE6 : zalloc_siteA_r2.DSt.d_live (L5.u5_dsA d3 5) + tb6 <= 4194304),
    let c6 : vmc := set_arena (L5.u5_vsA c4 5) A (mv_live (L5.u5_vsA c4 5) + tb6) in
    forall (V6 : zalloc_siteA_r2.VC.VAT psegs m6 (zalloc_siteA_r2.AS.V_A F) c6),
    let d6 : DS := A_zallocA.zgrantA (L5.u5_dsA d3 5) p tb6 in
    forall (REL6 : zalloc_siteA_r2.VR.vm_rel hp (zalloc_siteA_r2.AS.ac_pay F) (zalloc_siteA_r2.AS.ac_cfg F) d6 c6),
    forall (WF6 : zalloc_siteA_r2.VR.vm_wf d6),
    forall (CH6 : zalloc_siteA_r2.VR.arena_chain psegs m6 A (zalloc_siteA_r2.DSt.d_arena d6) ((p, A, tb6) :: LA4)),
    forall (SCR6 : zalloc_siteA_r2.AS.scratch_okA m6 d6 ((p, A, tb6) :: LA4)),
    forall (HP6 : AMalloc_iface.AHEAP AI (zalloc_siteA_r2.AS.ac_L F) RNG6 (zalloc_siteA_r2.MA.psa_m s6) (zalloc_siteA_r2.MI.LBa F ((p, A, tb6) :: LA4) LBL4) m6),
    forall (LR6 : LIB m6 (L5.u5_dsA d3 5) (zalloc_siteA_r2.AS.pws (L5.u5_vsA c4 5)) LA4 LBL4),
    forall (BLK6 : rw_cells psegs m6 (A + 16) [CB (Z.to_nat newn) (repeat (Z_to_bv 8 0) (Z.to_nat newn))]),
    forall (RA6 : ExecF.rng RNG6 A tb6),
    forall (RSA6 : ExecF.rng RNG6 (AsanEmbed.shad A) (AsanEmbed.shlen (tb6 + 7))),
    forall (FK6 : AFpZone.fpk (ac_L F) RNG RNG6),
    forall (FP6 : fpA F RNG6),
    forall (MI6 : mem_inv psegs m6),
    forall (STA6 : stk psegs m6 (zalloc_siteA_r2.AS.ac_lo F) (zalloc_siteA_r2.AS.ac_sp F)),
    forall (ERR6 : rw_cells psegs m6 RERRNO_A [C4 errv4]),
    forall (AUX6 : rauxv_okA m6 (zalloc_siteA_r2.AS.ac_ab F)),
    forall (SOE6 : zalloc_siteA_r2.MA.psa_so s6 = zalloc_siteA_r2.MA.psa_so s3'),
    forall (AEF6 : zalloc_siteA_r2.VR.aef_cells psegs PAEF_BLOCK PAEF_EXT m6 (L5.u5_dsA d3 5)),
    forall (SO6 : stdout_file m6 (zalloc_siteA_r2.MA.psa_so s6)),
    forall (PAY6 : bytes_at psegs m6 (zalloc_siteA_r2.AS.ac_pay F) (to_bytes (zalloc_siteA_r2.DSt.d_prog (L5.u5_dsA d3 5)))),
    forall (CFG6 : bytes_at psegs m6 (zalloc_siteA_r2.AS.ac_cfg F) (to_bytes (zalloc_siteA_r2.DSt.d_cfg (L5.u5_dsA d3 5)))),
    forall (UP6 : zalloc_siteA_r2.AS.astdout_ptr_cells m6),
    forall (RT6 : RtCellsA.rt_cellsA m6),
    forall (SZ6 : stk_shz0 psegs m6 (zalloc_siteA_r2.AS.ac_sp F) zalloc_siteA_r2.AS.ARM_STACK_A),
    forall (SW6 : stk_shw psegs m6 (zalloc_siteA_r2.AS.ac_sp F) zalloc_siteA_r2.AS.ARM_STACK_A),
    forall (SZV6 : shz0 psegs m6 (zalloc_siteA_r2.AS.V_A F) zalloc_siteA_r2.AS.A_V_SIZE),
    forall (GS6 : glob_shzA m6),
    forall (FRK6 : forall (A0 : Z) (cs : list cell), rw_cells psegs m4 A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2 ^ 47 -> rw_cells psegs m6 A0 cs),
    forall (PR46 : zalloc_siteA_r2.AS.presFA AI F (zalloc_siteA_r2.AS.winVA F) m4 m6),
    forall (ZP6 : zalloc_siteA_r2.ZA.zpresA AI (zalloc_siteA_r2.MI.LBa F LA4 LBL4) (ac_sp F) (zalloc_siteA_r2.AS.V_A F) m4 m6),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + zlength (d_cfg (L5.u5_dsA d3 5)) <= ac_pay F),
    forall (IB34 : ac_pay F + zlength (d_prog (L5.u5_dsA d3 5)) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (PEN4m : PenvA.penvA_m m4),
    forall (PEN4r : PenvA.penvA_rng RNG3),
    forall (PEN6r : PenvA.penvA_rng RNG6),
    forall (PEN6mK : forall (L' : ABase.alayout) (RNG' : footprint) (st' : AsanCtrl.astate) (LB' : list ABase.ablock), AMalloc_iface.AHEAP AI L' RNG' st' LB' m6 -> PenvA.penvA_m m6),
    forall (PSL6 : pslotsA F m6),
    forall (PS6 : L27.pscr27A F m6 j0 (wz (u8_val (M27.L5.u5_vsA c4 3) P3)) (wz (u8_val (M27.L5.u5_vsA c4 2) P3)) (wz (flag_val c P)) (wz (1 + flag_val c P)) (wz off) (wz (Z.of_N 27)) (wz (zlength bs)) j24),
    forall (PRA6 : presFA AI F (winArmA F) m m6),
    forall (EA6 : d_arena d6 = (p, tb6) :: d_arena (L5.u5_dsA d3 5)),
    forall (EH6 : d_h d6 = d_h (L5.u5_dsA d3 5)),
    forall (ET6 : d_t d6 = d_t (L5.u5_dsA d3 5)),
    forall (EB6 : d_blocks d6 = d_blocks (L5.u5_dsA d3 5)),
    forall (EP6 : d_prog d6 = d_prog (L5.u5_dsA d3 5)),
    forall (EC6 : d_cfg d6 = d_cfg (L5.u5_dsA d3 5)),
    forall (EL6 : d_live d6 = d_live (L5.u5_dsA d3 5) + tb6),
    forall (LRG6 : LIB m6 d6 (pws c6) ((p, A, tb6) :: LA4) LBL4),
    forall (MO6 : MemInvAo LIB hp AI glob_shzA F RNG6 d6 s6 m6 c6 ((p, A, tb6) :: LA4) LBL4 errv4),
    forall (DI6 : dinv d6),
    forall (MF06 : mf 1 d d6),
    forall (HB6 : In (to_ablock (p, A, tb6)) (LBa F ((p, A, tb6) :: LA4) LBL4)),
    forall (AB0 : 6533120 <= A),
    forall (AB1 : 0 <= tb6),
    forall (AB2 : A + tb6 <= ATOP),
    forall (KH35 : d_h (L5.u5_dsA d3 5) = d_h d3),
    forall (NE5 : nthN slot (d_h (L5.u5_dsA d3 5)) h_empty = e),
    forall (BAT6 : bytes_at psegs m6 pv (to_bytes bs)),
    forall (pb6 : aptrA),
    forall (Ab6 tbs : Z),
    forall (INA6 : In (pb6, Ab6, tbs) (lib_arenaA LA4)),
    forall (PSA6 : pv = Ab6 + 16),
    forall (TBB6 : 16 + zlength bs <= tbs),
    forall (HBS : In (to_ablock (pb6, Ab6, tbs)) (LBa F ((p, A, tb6) :: LA4) LBL4)),
    forall (BS0 : ABase.AIMG_HI <= Ab6),
    forall (BS1 : 0 <= tbs),
    forall (BS2 : Ab6 + tbs <= ATOP),
    forall (APART : A + tb6 <= Ab6 \/ Ab6 + tbs <= A),
    forall (SHP : shz psegs m6 pv newn),
    forall (AWP : Callee6a.asan_win m6 pv newn),
    forall (RP : ExecF.rng RNG6 pv newn),
    forall (WSP : CalleeF6a.win_shad_rng RNG6 pv newn),
    forall (SHQ : shz psegs m6 (A + 16) newn),
    forall (AWQ : Callee6a.asan_win m6 (A + 16) newn),
    forall (RQ : ExecF.rng RNG6 (A + 16) newn),
    forall (WSQ : CalleeF6a.win_shad_rng RNG6 (A + 16) newn),
    forall (BSP : bv_unsigned (wz (ac_sp F)) = ac_sp F),
    forall (RD : rdn psegs m6 (wa pv) (Z.to_nat newn) = Some (firstn (Z.to_nat newn) (skipn 0 (to_bytes bs)))),
    forall (MAPQ : MemRel.mapped m6 (A + 16) newn),
    forall (SZW : stk_shz0 psegs m6 (ac_sp F) Callee6a.AM_STK),
    forall (MAPS : MemRel.mapped m6 (ac_sp F - Callee6a.AM_STK) Callee6a.AM_STK),
    forall (FSTK6 : ExecF.rng RNG6 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG6 : ExecF.rng RNG6 AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (q0 q1 q2 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 : word),
    forall (m7 : mem),
    let bsc : list byte := firstn (Z.to_nat newn) (to_bytes bs) in
    forall (AG7 : MemRel.agree_out (stk_out (ac_sp F) Callee6a.AM_STK) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m6 (SymEx2Expr.zw (A + 16)) bsc) m7),
    forall (SZ7 : stk_shz0 Segs6a.s6a_segs m7 (ac_sp F) Callee6a.AM_STK),
    forall (GR7 : forall x : word, m6 x <> None -> m7 x <> None),
    forall (MI7 : mem_inv Segs6a.s6a_segs m7),
    forall (LTB : length bsc = Z.to_nat newn),
    forall (WB7 : forall x : word, ~ A + 16 <= bv_unsigned x < A + 16 + newn -> ~ MemRel.in_franges (stk_out (ac_sp F) Callee6a.AM_STK) (bv_unsigned x) -> m7 x = m6 x),
    forall (OUTS : forall a : Z, ~ ac_sp F - 4096 <= a < ac_sp F -> ~ shadow_of (ac_sp F - 4096) <= a < shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096) -> ~ MemRel.in_franges (stk_out (ac_sp F) Callee6a.AM_STK) a),
    forall (SZW6u : u8ro psegs m6 (shadow_of (ac_sp F - 4096)) (repeat (Z_to_bv 8 0) (nshz (ac_sp F - 4096) 4096))),
    forall (SZ7u : u8ro Segs6a.s6a_segs m7 (shadow_of (ac_sp F - 4096)) (repeat (Z_to_bv 8 0) (nshz (ac_sp F - 4096) 4096))),
    forall (SHL7 : 6533120 <= shadow_of (ac_sp F - 4096)),
    forall (E67 : forall a : Z, 0 <= a < 2 ^ 64 -> ~ A + 16 <= a < A + 16 + newn -> ~ ac_sp F - 4096 <= a < ac_sp F -> m7 (wa a) = m6 (wa a)),
    forall (HP6h : AMalloc_iface.AHEAP AI (ac_L F) RNG6 (psa_m s6) ({| ArmTopKitA.AB.ab_kind := ABase.ABHeap p; ArmTopKitA.AB.ab_addr := A; ArmTopKitA.AB.ab_size := tb6 |} :: LBa F LA4 LBL4) m6),
    forall (ZP67 : A_zallocA.zpresA AI (LBa F LA4 LBL4) (ac_sp F) (V_A F) m6 m7),
    forall (ZP47 : A_zallocA.zpresA AI (LBa F LA4 LBL4) (ac_sp F) (V_A F) m4 m7),
    let W7 : list (Z * Z) := [(A + 16, A + 16 + newn); (ac_sp F - 4096, ac_sp F); (shadow_of (ac_sp F - 4096), shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096))] in
    forall (MU67 : munch W7 m6 m7),
    forall (HP7 : AMalloc_iface.AHEAP AI (ac_L F) RNG6 (psa_m s6) ({| ArmTopKitA.AB.ab_kind := ABase.ABHeap p; ArmTopKitA.AB.ab_addr := A; ArmTopKitA.AB.ab_size := tb6 |} :: LBa F LA4 LBL4) m7),
    forall (BK6 : 6533120 <= A /\ A + tb6 <= 2147446784 \/ 17594333495296 <= A /\ A + tb6 <= ATOP),
    forall (BT6 : A + tb6 <= ATOP),
    forall (SZV7 : shz0 psegs m7 (V_A F) VSIZE),
    forall (RT7 : RtCellsA.rt_cellsA m7),
    forall (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (COM7 : A_sitesA.zsite_commonA AI glob_shzA F s3' s6 (L5.u5_dsA d3 5) LA4 LBL4 (ac_sp F) m4 m7 errv4),
    forall (VH7 : vhull_okA RNG6 m7 (V_A F)),
    forall (CH7o : arena_chain psegs m7 (mv_arena (L5.u5_vsA c4 5)) (d_arena (L5.u5_dsA d3 5)) LA4),
    forall (SCR7o : scratch_okA m7 (L5.u5_dsA d3 5) LA4),
    forall (LR7o : LIB m7 (L5.u5_dsA d3 5) (pws (L5.u5_vsA c4 5)) LA4 LBL4),
    forall (MI7' : mem_inv psegs m7),
    forall (STK7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (ERR7 : rw_cells psegs m7 RERRNO_A [C4 errv4]),
    forall (AUX7 : rauxv_okA m7 (ac_ab F)),
    forall (SOE7 : psa_so s6 = psa_so s3'),
    forall (AEF7 : aef_cells psegs PAEF_BLOCK PAEF_EXT m7 (L5.u5_dsA d3 5)),
    forall (SO7 : stdout_file m7 (psa_so s6)),
    forall (PAY7 : bytes_at psegs m7 (ac_pay F) (to_bytes (d_prog (L5.u5_dsA d3 5)))),
    forall (CFG7 : bytes_at psegs m7 (ac_cfg F) (to_bytes (d_cfg (L5.u5_dsA d3 5)))),
    forall (UP7 : astdout_ptr_cells m7),
    forall (RT7' : RtCellsA.rt_cellsA m7),
    forall (SZ07 : stk_shz0 psegs m7 (ac_sp F) ARM_STACK_A),
    forall (SW7 : stk_shw psegs m7 (ac_sp F) ARM_STACK_A),
    forall (SZV7' : shz0 psegs m7 (V_A F) A_V_SIZE),
    forall (GS7 : glob_shzA m7),
    forall (FRK7 : forall (A0 : Z) (cs : list cell), rw_cells psegs m4 A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2 ^ 47 -> rw_cells psegs m7 A0 cs),
    forall (PR47 : presFA AI F (winVA F) m4 m7),
    forall (ZP47' : A_zallocA.zpresA AI (LBa F LA4 LBL4) (ac_sp F) (V_A F) m4 m7),
    forall (cf : Z),
    forall (INF : In {| ArmTopKitA.AB.ab_kind := ABase.ABFake cf; ArmTopKitA.AB.ab_addr := ac_fr F; ArmTopKitA.AB.ab_size := AFake_iface.fk_fsize cf |} (ac_fk F)),
    forall (VSZ : A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize cf),
    forall (VAP : A + tb6 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cf <= A),
    forall (V7 : VAT psegs m7 (V_A F) c6),
    forall (CH7 : arena_chain psegs m7 (mv_arena c6) (d_arena d6) ((p, A, tb6) :: LA4)),
    forall (SCR7 : scratch_okA m7 d6 ((p, A, tb6) :: LA4)),
    forall (HP7g : AMalloc_iface.AHEAP AI (ac_L F) RNG6 (psa_m s6) (LBa F ((p, A, tb6) :: LA4) LBL4) m7),
    forall (LR7 : LIB m7 d6 (pws c6) ((p, A, tb6) :: LA4) LBL4),
    forall (PEN7m : PenvA.penvA_m m7),
    forall (MO7 : MemInvAo LIB hp AI glob_shzA F RNG6 d6 s6 m7 c6 ((p, A, tb6) :: LA4) LBL4 errv4),
    EX.evtF psegs RNG6 (fun ms' : machine_state => ImplA.implMDA RNG6 ((' (copy', lenr) <- (if (mode =? 0)%N then ret (set_nthN (Z.to_N off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) (Z.lxor (nthN (Z.to_N off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) 0) (1 + u8_val (D27.L5.u5_vsA c4 4) P3 mod 255)), 0) else if (mode =? 2)%N then fb <- dsl_fill (Z.to_N (if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs));; ret (firstn (Z.to_nat off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) ++ fb ++ skipn (Z.to_nat (off + (if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs))) (map byte_of (zfirstn newn bs) ++ repeatN 0 0), if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs) else ret (map byte_of (zfirstn newn bs) ++ repeatN 0 0, 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs));; znote psa_so set_so_psa (DslBytes.s "mutate kind=" ++ (if kf then DslBytes.s "zbuf" else DslBytes.s "raw") ++ DslBytes.s " mode=" ++ udecN mode ++ DslBytes.s " src=" ++ udecZ (zlength bs) ++ DslBytes.s " off=" ++ udecZ off ++ DslBytes.s " len=" ++ udecZ (if (mode =? 2)%N then lenr else 0) ++ DslBytes.s " mask=" ++ hex2 (1 + u8_val (D27.L5.u5_vsA c4 4) P3 mod 255) ++ nl);;; zreport psa_so set_so_psa (DslBytes.s "  out") 0 copy';;; dsl_hput Lz (z_killD zkill_def zkill_inf) (1 + flag_val c P) (Some (obj_of_kind (1 + flag_val c P) copy')) newn;;; ret DSL_OK) d6) s6 (fun (p0 : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p0.1 p0.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz W27.P27_RET_MC) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) q0 q1 q2 s0 (wz (ac_s1 F)) (wz (A + 16)) qa1 qa2 qa3 qa4 qa5 qa6 qa7 (wz (zlength bs)) (wz pv) (wz (A + 16)) (wz newn) (wz (Z.of_N 27)) (wz (shadow_of (ac_fr F))) (wz (u8_val (flag_vmc c P) P mod 3)) (wz (u8_val (M27.L5.u5_vsA c4 4) P3)) (wz (V_A F)) (wz (V_A F + 576)) q3 q4 q5 q6) FR3 (wz W27.P27_RET_MC) fc3 None m7 (seg_rom AImg.asegs)).
  Proof.
    intros F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO P PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 kf KFV mode MDV d2 c3 REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 W1 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 bs OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1 PD3 PLP3 P3 V3 PB3 MI3' PRE3 FOK3 STK3 LO3 ATL3 VLO3 PLO3 PLEN3 SHB3 SZV3 SZP3 AMV3 AMP3 IHV3 RST3 RIM3 RV3 RVS3 RP3 RPS3 E5 EO EL EM Q144 Q152 Q160 Q168 Q232 Q360 Q504 BR ML16 MSB0 MSBB MSPS MNR MR144 MR232 MR360 MR504 m4 y1 y12 y13 y14 y15 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4 D144 D152 D160 D168 off D232 D360 D504 MC4 PSL4 PS4 PR34 PRA4 REL5 WF5 K35 MF35 DI35 DI5 MF05 AF05 MZ MEQ RO0 RO1 newn OFR NB1 LZN LZ6 LZT LA4 LBL4 errv4 MO4 HP4 STK4 SZ4 s6 RNG6 FPLE6 z0 zz1 zz2 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 m6 ZC6 VH6 p A tb6 BR6 LIVE6 c6 V6 d6 REL6 WF6 CH6 SCR6 HP6 LR6 BLK6 RA6 RSA6 FK6 FP6 MI6 STA6 ERR6 AUX6 SOE6 AEF6 SO6 PAY6 CFG6 UP6 RT6 SZ6 SW6 SZV6 GS6 FRK6 PR46 ZP6 IB14 IB24 IB34 PEN4m PEN4r PEN6r PEN6mK PSL6 PS6 PRA6 EA6 EH6 ET6 EB6 EP6 EC6 EL6 LRG6 MO6 DI6 MF06 HB6 AB0 AB1 AB2 KH35 NE5 BAT6 pb6 Ab6 tbs INA6 PSA6 TBB6 HBS BS0 BS1 BS2 APART SHP AWP RP WSP SHQ AWQ RQ WSQ BSP RD MAPQ SZW MAPS FSTK6 FIMG6 q0 q1 q2 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 m7 bsc AG7 SZ7 GR7 MI7 LTB WB7 OUTS SZW6u SZ7u SHL7 E67 HP6h ZP67 ZP47 W7 MU67 HP7 BK6 BT6 SZV7 RT7 ST7 COM7 VH7 CH7o SCR7o LR7o MI7' STK7 ERR7 AUX7 SOE7 AEF7 SO7 PAY7 CFG7 UP7 RT7' SZ07 SW7 SZV7' GS7 FRK7 PR47 ZP47' cf INF VSZ VAP V7 CH7 SCR7 HP7g LR7 PEN7m MO7.
        assert (BW7 : bytes_at psegs m7 (A + 16) bsc).
        { assert (BW : bytes_at psegs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m6 (wz (A + 16)) bsc) (A + 16) bsc).
          { apply (A_ksiteA.bytes_at_of_rdnK _ (length bsc));
              [| clear - AB0; lia| rewrite LTB, Z2Nat.id by (clear - NB1; lia); clear - AB0 AB2 AH NB1; unfold tb6 in *; lia].
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec.rdn_wbytes_hit.
            change (wz (A + 16)) with (Mem.wa (A + 16)). rewrite Mem.wa_unsigned by (clear - AB0 AB1 AB2 AH; lia).
            rewrite LTB, Z2Nat.id by (clear - NB1; lia). clear - AB0 AB2 AH NB1. unfold tb6 in *. lia. }
          eapply ShadowKitA.bytes_at_agree; [exact BW| exact AG7|].
          intros i Hi. rewrite LTB in Hi. apply OUTS; [clear - Hi AB2 ALO ALS AL NB1; unfold ARM_STACK_A, tb6 in *; lia|].
          clear - Hi AB0 AB2 AH BK6 BT6 ALO ALS AL NB1 AB47 AAB. unfold ARM_STACK_A, tb6 in *.
          unfold shadow_of, SHB, nshz, HIGHMEM_LO in *.
          rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m4 m7 S1SP SLT47 NWs PR47 PSL4)
          as PSL7.
        pose proof (L27.pscr27_keepA AI F m4 m7 _ _ _ _ _ _ _ _ _ AOK S1SP SLT47 PR47 PS4) as PS7.
        assert (PRA7 : presFA AI F (winArmA F) m m7).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PRA4|].
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PR47].
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
        pose proof PS7 as (_ & Y144 & Y152 & Y160 & Y168 & Y232 & Y360 & Y504 & _).
        pose proof FP6 as (FSTK7 & _).
        assert (RX144 : EX.rng RNG6 (ac_s1 F + 144) 16) by (eapply EX.rng_sub; [exact FSTK7| clear - S1SP ALS ALO AL; unfold ARM_STACK_A in *; lia| clear - SLT; lia]).
        assert (RX88 : EX.rng RNG6 (ac_s1 F + 88) 8) by (eapply EX.rng_sub; [exact FSTK7| clear - S1SP ALS ALO AL; unfold ARM_STACK_A in *; lia| clear - SLT; lia]).
        pose proof (u8_val_range (L5.u5_vsA c4 2) P3) as RO2. pose proof (u8_val_range (L5.u5_vsA c4 3) P3) as RO3.
        pose proof (u8_val_range (L5.u5_vsA c4 4) P3) as RO4.
        assert (MDR : 0 <= u8_val (flag_vmc c P) P mod 3 <= 2)
          by (pose proof (Z.mod_pos_bound (u8_val (flag_vmc c P) P) 3 ltac:(lia)); clear - H; lia).
        assert (TBC : to_bytes (map byte_of (zfirstn newn bs) ++ repeatN 0%N 0) = bsc).
        { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.repeatN_repeat. cbn [N.to_nat repeat]. rewrite app_nil_r.
          unfold to_bytes, bsc, zfirstn. rewrite map_map, firstn_map. apply map_ext. intros b.
          apply bv_eq. rewrite !Z_to_bv_unsigned. unfold byte_of. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
          unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_mod. lia. }
        assert (CPR : Forall (fun b => 0 <= b < 256) (map byte_of (zfirstn newn bs) ++ repeatN 0%N 0)).
        { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.repeatN_repeat. cbn [N.to_nat repeat]. rewrite app_nil_r.
          apply Forall_map. apply Forall_forall. intros b _. apply byte_of_range. }
        assert (CPL : zlength (map byte_of (zfirstn newn bs) ++ repeatN 0%N 0) = newn).
        { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.repeatN_repeat. cbn [N.to_nat repeat]. rewrite app_nil_r.
          unfold zlength. rewrite length_map. exact LZN. }
        pose proof (hput_slotsA m7 (L5.u5_dsA d3 5) (pws c6) LA4 LBL4 p A tb6 LR7o ltac:(clear - NB1; unfold tb6; lia)
                      (fun b Hb => head_apartA _ _ _ F LA4 LBL4 m6 (p, A, tb6) b HP6 Hb)) as (HSA & HSC).
        pose proof (arena_len4A m7 _ (L5.u5_dsA d3 5) LA4 CH7o SCR7o) as AL4.
        assert (PLP6 : 0 < Z.of_nat (length (DState.d_prog d6))) by (rewrite (mf_prog _ _ _ MF06); exact PLP).
    exact (mut27_mcA F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 KFV MDV REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 bs OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1 PD3 PLP3 V3 PB3 MI3' PRE3 FOK3 STK3 LO3 ATL3 VLO3 PLO3 PLEN3 SHB3 SZV3 SZP3 AMV3 AMP3 IHV3 RST3 RIM3 RV3 RVS3 RP3 RPS3 E5 EO EL EM Q144 Q152 Q160 Q168 Q232 Q360 Q504 BR ML16 MSB0 MSBB MSPS MNR MR144 MR232 MR360 MR504 m4 y1 y12 y13 y14 y15 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4 D144 D152 D160 D168 D232 D360 D504 MC4 PSL4 PS4 PR34 PRA4 REL5 WF5 K35 MF35 DI35 DI5 MF05 AF05 MZ MEQ RO0 RO1 OFR NB1 LZN LZ6 LZT LA4 LBL4 errv4 MO4 HP4 STK4 SZ4 s6 RNG6 FPLE6 z0 zz1 zz2 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 m6 ZC6 VH6 p A BR6 LIVE6 V6 REL6 WF6 CH6 SCR6 HP6 LR6 BLK6 RA6 RSA6 FK6 FP6 MI6 STA6 ERR6 AUX6 SOE6 AEF6 SO6 PAY6 CFG6 UP6 RT6 SZ6 SW6 SZV6 GS6 FRK6 PR46 ZP6 IB14 IB24 IB34 PEN4m PEN4r PEN6r PEN6mK PSL6 PS6 PRA6 EA6 EH6 ET6 EB6 EP6 EC6 EL6 LRG6 MO6 DI6 MF06 HB6 AB0 AB1 AB2 KH35 NE5 BAT6 pb6 Ab6 tbs INA6 PSA6 TBB6 HBS BS0 BS1 BS2 APART SHP AWP RP WSP SHQ AWQ RQ WSQ BSP RD MAPQ SZW MAPS FSTK6 FIMG6 q0 q1 q2 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 m7 AG7 SZ7 GR7 MI7 LTB WB7 OUTS SZW6u SZ7u SHL7 E67 HP6h ZP67 ZP47 MU67 HP7 BK6 BT6 SZV7 RT7 ST7 COM7 VH7 CH7o SCR7o LR7o MI7' STK7 ERR7 AUX7 SOE7 AEF7 SO7 PAY7 CFG7 UP7 RT7' SZ07 SW7 SZV7' GS7 FRK7 PR47 ZP47' cf INF VSZ VAP V7 CH7 SCR7 HP7g LR7 PEN7m MO7 BW7 PSL7 PS7 PRA7 Y144 Y152 Y160 Y168 Y232 Y360 Y504 FSTK7 RX144 RX88 RO2 RO3 RO4 MDR TBC CPR CPL HSA HSC AL4 PLP6).
  Qed.
  Lemma mut27_growA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (SLT : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (FP : fpA F RNG),
    forall (c : vmc),
    forall (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (RV : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (FRM : frm0 fc),
    forall (ASITE : actx_siteA F),
    forall (MC0 : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (V : VAT psegs m (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (psa_so s)),
    let P : list byte := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegs m (ac_pay F) P),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (SPC : astdout_ptr_cells m),
    forall (MI : mem_inv psegs m),
    forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m),
    forall (VH : vhull_okA RNG m (V_A F)),
    forall (PEN : PenvA.penvA RNG m),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    let kf : bool := (flagD d).1 in
    forall (KFV : Z.b2z kf = flag_val c P),
    let mode : N := (choiceDA 3 (flagD d).2).1 in
    forall (MDV : Z.of_N mode = u8_val (flag_vmc c P) P mod 3),
    let d2 : DS := (choiceDA 3 (flagD d).2).2 in
    let c3 : vmc := set_pc (flag_vmc c P) (u8_pc (flag_vmc c P)) in
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c3),
    forall (WF2 : vm_wf d2),
    forall (K02 : AKitDefs.dkeepA d d2),
    forall (MF02 : mf 0 d d2),
    forall (DI2 : dinv d2),
    forall (FB : flag_val c P = 0 \/ flag_val c P = 1),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : forall b : ABase.ablock, In b (ac_fk F) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (VFK : exists c : Z, In {| ArmTopKitA.AB.ab_kind := ABase.ABFake c; ArmTopKitA.AB.ab_addr := ac_fr F; ArmTopKitA.AB.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ2 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (AMVa : amem_rng (V_A F) A_V_SIZE),
    forall (VIMa : 6533120 <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF2 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (ATR : atraces_okA (ac_L F)),
    forall (TOP47 : ABase.al_top (ac_L F) <= 2 ^ 47),
    forall (SLT47 : ac_s1 F + 536 <= 2 ^ 47),
    forall (V0 : VAT psegs m (V_A F) c),
    forall (PB0 : u8ro psegs m (mv_prog c) P),
    forall (MI0 : mem_inv psegs m),
    forall (PRE0 : u8_pre (V_A F) c P),
    forall (FOK0 : flag_ok c),
    forall (STK0 : stk psegs m (ac_lo F) (ac_sp F)),
    forall (LO4096 : ac_lo F + 4096 <= ac_sp F),
    forall (ATL : ATOP <= ac_lo F),
    forall (VLO : V_A F + VSIZE <= ac_lo F),
    forall (PLO : mv_prog c + mv_prog_len c <= ac_lo F),
    forall (PLEN : 0 < mv_prog_len c),
    forall (SHB0 : shbase_ok psegs m),
    forall (SZV0 : shz0 psegs m (V_A F) VSIZE),
    forall (SZP0 : shz psegs m (mv_prog c) (mv_prog_len c)),
    forall (AMV : amem_rng (V_A F) VSIZE),
    forall (AMP : amem_rng (mv_prog c) (mv_prog_len c)),
    forall (IHV : 6533120 <= V_A F),
    forall (RST : ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)),
    forall (RIM : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (RV1 : ExecF.rng RNG (V_A F) VSIZE),
    forall (RVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))),
    forall (RP1 : ExecF.rng RNG (mv_prog c) (mv_prog_len c)),
    forall (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (FIMGS : ExecF.rng RNG (shadow_of AddrAU.dz_read_stage) (shadow_of 6533120 - shadow_of AddrAU.dz_read_stage)),
    forall (FAKR : AFake_iface.afake_rng (ac_L F) RNG),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (j0 : list byte),
    forall (w144 w152 w160 w168 w232 w360 w504 : word),
    forall (j24 : list byte),
    forall (PS0 : L27.pscr27A F m j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (C504 : rw_cells psegs m (ac_s1 F + 504) [C8 w504]),
    forall (m1 m2 : mem),
    forall (z5 z13 z14 z15 z16 z17 : word),
    let W1 : list (Z * Z) := [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)] in
    forall (MU1 : munch W1 m m1),
    forall (WM1 : wmono psegs m m1),
    forall (MI1 : mem_inv psegs m1),
    forall (V1 : VAT psegs m1 (V_A F) c3),
    forall (PB1 : u8ro psegs m1 (mv_prog c) P),
    forall (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (SHB1 : shbase_ok psegs m1),
    forall (SZV1 : shz0 psegs m1 (V_A F) VSIZE),
    forall (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)),
    forall (MU2 : munch [(ac_s1 F + 504, ac_s1 F + 512)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (MI2 : mem_inv psegs m2),
    forall (C504' : rw_cells psegs m2 (ac_s1 F + 504) [C8 (wz 0)]),
    forall (HW1 : Forall (ArmTopKitA.VSw F) W1),
    forall (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m1 c3),
    forall (PR01 : presFA AI F (winVA F) m m1),
    forall (PS1 : L27.pscr27A F m1 j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (HW2 : Forall (L27.word_ivA F) [(ac_s1 F + 504, ac_s1 F + 512)]),
    forall (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m2 c3),
    forall (PS2 : L27.pscr27A F m2 j0 w144 w152 w160 w168 w232 w360 (wz 0) j24),
    forall (LA2 LBL2 : list ablk3),
    forall (errv2 : word),
    forall (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d2 s m2 c3 LA2 LBL2 errv2),
    forall (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SW2 : stk_shw psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SZ42 : shz0 psegs m2 (ac_s1 F + ASpFrame.A_SCR4) 32),
    forall (slot : N),
    forall (e : handle zobj),
    forall (d3 : DS),
    forall (s3' : PStateA),
    forall (RNG3 : footprint),
    forall (FPK3 : AFpZone.fpk (ac_L F) RNG RNG3),
    forall (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
    forall (FR3 : bvmap 5 word),
    forall (fc3 : bv 32),
    forall (m3 : mem),
    forall (c4 : vmc),
    forall (pv : Z),
    forall (FRM3 : frm0 fc3),
    forall (MC3 : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (bs : list Z),
    forall (OC3 : rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (SE3 : m3 (wa (shadow_of (ac_s1 F + 504))) = m2 (wa (shadow_of (ac_s1 F + 504)))),
    forall (SWV3 : wview psegs m2 (wa (shadow_of (ac_s1 F + 504))) <> None -> wview psegs m3 (wa (shadow_of (ac_s1 F + 504))) <> None),
    forall (PR23 : presFA AI F (A_hgetS.hgWinA F (ac_s1 F + 504)) m2 m3),
    forall (DI3 : dinv d3),
    forall (MF23 : A_ksiteS.mfA 1 d2 d3),
    forall (DH3 : d_h d3 = d_h d2),
    forall (PWS3 : pws c4 = pws c3),
    forall (AR3 : mv_arena c4 = mv_arena c3),
    forall (DA3 : d_arena d3 = d_arena d2),
    forall (PV : 0 < pv < 2 ^ 64),
    forall (SL : (slot < 16)%N),
    forall (NE : nthN slot (d_h d3) h_empty = e),
    forall (KE : h_kind e = 1 + flag_val c P),
    forall (PSV : nthN slot (pws c4) 0 = pv),
    forall (NR : 0 <= h_n e < 2 ^ 64),
    forall (VB : V_A F + A_V_SIZE <= ac_sp F),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (PSL1 : pslotsA F m1),
    forall (PSL2 : pslotsA F m2),
    forall (PSL3 : pslotsA F m3),
    forall (PS3 : L27.pscr27A F m3 j0 w144 w152 w160 w168 w232 w360 (wz (zlength bs)) j24),
    forall (FP3 : fpA F RNG3),
    forall (PRA3 : presFA AI F (winArmA F) m m3),
    forall (MF03 : mf 1 d d3),
    forall (AF03 : arm_frame d d3),
    forall (FSTK3 : ExecF.rng RNG3 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (MC3' : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (MO3 : MemInvAo LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4 LA3 LBL3 errv3),
    forall (MI3 : mem_inv psegs m3),
    forall (SKIP3 : forall x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 : word, x22 = wz (Z.of_N 27) -> x20 = wz 2 -> EX.evtF psegs RNG3 (fun ms' : machine_state => ImplA.implMDA RNG3 (retD DSL_SKIP d3) s3' (fun (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p.1 p.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz W27.P27_RET_HGET) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (u8_val (flag_vmc c P) P)) x22 (wz (shadow_of (ac_fr F))) x24 x25 (wz (V_A F)) (wz (V_A F + 576)) u3 u4 u5 u6) FR3 (wz W27.P27_SKIP) fc3 None m3 (seg_rom psegs))),
    forall (LL : LibRepA.lib_lawsA LIB LibRepA.hpA),
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c4),
    forall (WF3 : vm_wf d3),
    forall (LR3 : LIB m3 d3 (pws c4) LA3 LBL3),
    forall (IE : In e (d_h d3)),
    forall (o : zobj),
    forall (HPE : h_p e = Some o),
    forall (OB : o = ZO_raw bs \/ o = ZO_zbuf bs),
    forall (ZB : zobj_bytes o = bs),
    forall (HNE : h_n e = zlength bs),
    forall (BAT : bytes_at psegs m3 (nthN slot (pws c4) 0) (to_bytes bs)),
    forall (pb : aptrA),
    forall (Ab tb : Z),
    forall (INA : In (pb, Ab, tb) (lib_arenaA LA3)),
    forall (PSA : nthN slot (pws c4) 0 = Ab + 16),
    forall (TBB : 16 + zlength bs <= tb),
    forall (S1 : zlength bs <> 0),
    forall (PD3 : d_prog d3 = d_prog d),
    forall (PLP3 : 0 < Z.of_nat (length (d_prog d3))),
    let P3 : list byte := to_bytes (d_prog d3) in
    forall (V3 : VAT psegs m3 (V_A F) c4),
    forall (PB3 : u8ro psegs m3 (mv_prog c4) P3),
    forall (MI3' : mem_inv psegs m3),
    forall (PRE3 : u8_pre (V_A F) c4 P3),
    forall (FOK3 : flag_ok c4),
    forall (STK3 : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (LO3 : ac_lo F + 4096 <= ac_sp F),
    forall (ATL3 : ATOP <= ac_lo F),
    forall (VLO3 : V_A F + VSIZE <= ac_lo F),
    forall (PLO3 : mv_prog c4 + mv_prog_len c4 <= ac_lo F),
    forall (PLEN3 : 0 < mv_prog_len c4),
    forall (SHB3 : shbase_ok psegs m3),
    forall (SZV3 : shz0 psegs m3 (V_A F) VSIZE),
    forall (SZP3 : shz psegs m3 (mv_prog c4) (mv_prog_len c4)),
    forall (AMV3 : amem_rng (V_A F) VSIZE),
    forall (AMP3 : amem_rng (mv_prog c4) (mv_prog_len c4)),
    forall (IHV3 : 6533120 <= V_A F),
    forall (RST3 : ExecF.rng RNG3 (ac_lo F) (ac_sp F - ac_lo F)),
    forall (RIM3 : ExecF.rng RNG3 AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (RV3 : ExecF.rng RNG3 (V_A F) VSIZE),
    forall (RVS3 : ExecF.rng RNG3 (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))),
    forall (RP3 : ExecF.rng RNG3 (mv_prog c4) (mv_prog_len c4)),
    forall (RPS3 : ExecF.rng RNG3 (shadow_of (mv_prog c4)) (Z.of_nat (nshz (mv_prog c4) (mv_prog_len c4)))),
    forall (E5 : (choiceDA 255 (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).2).2 = D27.L5.u5_dsA d3 5),
    forall (EO : (ArmKitM1A.u16DA d3).1 = u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3),
    forall (EL : (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).1 = u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3),
    forall (EM : Z.of_N (choiceDA 255 (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).2).1 = u8_val (D27.L5.u5_vsA c4 4) P3 mod 255),
    forall (Q144 : rw_cells psegs m3 (ac_s1 F + 144) [C8 w144]),
    forall (Q152 : rw_cells psegs m3 (ac_s1 F + 152) [C8 w152]),
    forall (Q160 : rw_cells psegs m3 (ac_s1 F + 160) [C8 w160]),
    forall (Q168 : rw_cells psegs m3 (ac_s1 F + 168) [C8 w168]),
    forall (Q232 : rw_cells psegs m3 (ac_s1 F + 232) [C8 w232]),
    forall (Q360 : rw_cells psegs m3 (ac_s1 F + 360) [C8 w360]),
    forall (Q504 : rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (BR : 0 <= u8_val (flag_vmc c P) P < 256),
    forall (ML16 : ac_lo F + 16 <= ac_sp F),
    forall (MSB0 : 0 <= ac_s1 F),
    forall (MSBB : ac_s1 F + 536 <= 2 ^ 64),
    forall (MSPS : ac_sp F <= ac_s1 F),
    forall (MNR : 0 < zlength bs < 2 ^ 64),
    forall (MR144 : EX.rng RNG3 (ac_s1 F + 144) 32),
    forall (MR232 : EX.rng RNG3 (ac_s1 F + 232) 8),
    forall (MR360 : EX.rng RNG3 (ac_s1 F + 360) 8),
    forall (MR504 : EX.rng RNG3 (ac_s1 F + 504) 8),
    forall (m4 : mem),
    forall (y1 y12 y13 y14 y15 : word),
    forall (MU4 : munch (M27.W27mid (ac_s1 F) (V_A F) (ac_sp F)) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (MI4 : mem_inv psegs m4),
    forall (V4 : VAT psegs m4 (V_A F) (M27.L5.u5_vsA c4 5)),
    forall (PB4 : u8ro psegs m4 (mv_prog c4) P3),
    forall (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (SHB4 : shbase_ok psegs m4),
    forall (SZV4 : shz0 psegs m4 (V_A F) VSIZE),
    forall (SZP4 : shz psegs m4 (mv_prog c4) (mv_prog_len c4)),
    forall (D144 : rw_cells psegs m4 (ac_s1 F + 144) [C8 (wz (u8_val (M27.L5.u5_vsA c4 3) P3))]),
    forall (D152 : rw_cells psegs m4 (ac_s1 F + 152) [C8 (wz (u8_val (M27.L5.u5_vsA c4 2) P3))]),
    forall (D160 : rw_cells psegs m4 (ac_s1 F + 160) [C8 (wz (flag_val c P))]),
    forall (D168 : rw_cells psegs m4 (ac_s1 F + 168) [C8 (wz (1 + flag_val c P))]),
    let off : Z := (u8_val (L5.u5_vsA c4 0) P3 + 256 * u8_val (L5.u5_vsA c4 1) P3) mod zlength bs in
    forall (D232 : rw_cells psegs m4 (ac_s1 F + 232) [C8 (wz off)]),
    forall (D360 : rw_cells psegs m4 (ac_s1 F + 360) [C8 (wz (Z.of_N 27))]),
    forall (D504 : rw_cells psegs m4 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (MC4 : MemInvAc LIB hp AI glob_shzA F RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5)),
    forall (PSL4 : pslotsA F m4),
    forall (PS4 : L27.pscr27A F m4 j0 (wz (u8_val (M27.L5.u5_vsA c4 3) P3)) (wz (u8_val (M27.L5.u5_vsA c4 2) P3)) (wz (flag_val c P)) (wz (1 + flag_val c P)) (wz off) (wz (Z.of_N 27)) (wz (zlength bs)) j24),
    forall (PR34 : presFA AI F (winArmA F) m3 m4),
    forall (PRA4 : presFA AI F (winArmA F) m m4),
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) (L5.u5_dsA d3 5) (L5.u5_vsA c4 5)),
    forall (WF5 : vm_wf (L5.u5_dsA d3 5)),
    forall (K35 : AKitDefs.dkeepA d3 (L5.u5_dsA d3 5)),
    forall (MF35 : mf 0 d3 (L5.u5_dsA d3 5)),
    forall (DI35 : dinv d3 -> dinv (L5.u5_dsA d3 5)),
    forall (DI5 : dinv (L5.u5_dsA d3 5)),
    forall (MF05 : mf 1 d (L5.u5_dsA d3 5)),
    forall (AF05 : arm_frame d (L5.u5_dsA d3 5)),
    forall (MZ : u8_val (flag_vmc c P) P mod 3 = 1 \/ zlength bs <= AddrAU.dz_read_stage),
    forall (MEQ : (mode =? 1)%N = (u8_val (flag_vmc c P) P mod 3 =? 1)),
    forall (RO0 : 0 <= u8_val (L5.u5_vsA c4 0) P3 < 256),
    forall (RO1 : 0 <= u8_val (L5.u5_vsA c4 1) P3 < 256),
    let newn : Z := if u8_val (flag_vmc c P) P mod 3 =? 1 then if off =? 0 then 1 else off else zlength bs in
    forall (OFR : 0 <= off < zlength bs /\ off <= 65535),
    forall (NB1 : 1 <= newn <= zlength bs /\ newn <= AddrAU.dz_read_stage),
    forall (LZN : Z.of_nat (length (zfirstn newn bs)) = newn),
    forall (LZ6 : Z.of_nat (length (zfirstn newn bs)) <= AddrAU.dz_read_stage),
    forall (LZT : (N.of_nat (length (zfirstn newn bs)) + 0)%N = Z.to_N newn),
    forall (LA4 LBL4 : list ablk3),
    forall (errv4 : word),
    forall (MO4 : MemInvAo LIB hp AI glob_shzA F RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5) LA4 LBL4 errv4),
    forall (HP4 : AMalloc_iface.AHEAP AI (ac_L F) RNG3 (psa_m s3') (map to_ablock (ac_lb F ++ LA4 ++ LBL4) ++ ac_fk F) m4),
    forall (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (SZ4 : stk_shz0 psegs m4 (ac_sp F) ARM_STACK_A),
    forall (s6 : PStateA),
    forall (RNG6 : footprint),
    forall (FPLE6 : ITreeAU2.fp_le RNG3 RNG6),
    forall (z0 zz1 zz2 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 : word),
    forall (m6 : mem),
    forall (ZC6 : zalloc_siteA_r2.zsite_commonA AI glob_shzA F s3' s6 (L5.u5_dsA d3 5) LA4 LBL4 (ac_sp F) m4 m6 errv4),
    forall (VH6 : zalloc_siteA_r2.AS.vhull_okA RNG6 m6 (zalloc_siteA_r2.AS.V_A F)),
    forall (p : aptrA),
    forall (A : Z),
    let tb6 : Z := 16 + newn in
    forall (BR6 : ABase.ablock_range A tb6),
    forall (LIVE6 : zalloc_siteA_r2.DSt.d_live (L5.u5_dsA d3 5) + tb6 <= 4194304),
    let c6 : vmc := set_arena (L5.u5_vsA c4 5) A (mv_live (L5.u5_vsA c4 5) + tb6) in
    forall (V6 : zalloc_siteA_r2.VC.VAT psegs m6 (zalloc_siteA_r2.AS.V_A F) c6),
    let d6 : DS := A_zallocA.zgrantA (L5.u5_dsA d3 5) p tb6 in
    forall (REL6 : zalloc_siteA_r2.VR.vm_rel hp (zalloc_siteA_r2.AS.ac_pay F) (zalloc_siteA_r2.AS.ac_cfg F) d6 c6),
    forall (WF6 : zalloc_siteA_r2.VR.vm_wf d6),
    forall (CH6 : zalloc_siteA_r2.VR.arena_chain psegs m6 A (zalloc_siteA_r2.DSt.d_arena d6) ((p, A, tb6) :: LA4)),
    forall (SCR6 : zalloc_siteA_r2.AS.scratch_okA m6 d6 ((p, A, tb6) :: LA4)),
    forall (HP6 : AMalloc_iface.AHEAP AI (zalloc_siteA_r2.AS.ac_L F) RNG6 (zalloc_siteA_r2.MA.psa_m s6) (zalloc_siteA_r2.MI.LBa F ((p, A, tb6) :: LA4) LBL4) m6),
    forall (LR6 : LIB m6 (L5.u5_dsA d3 5) (zalloc_siteA_r2.AS.pws (L5.u5_vsA c4 5)) LA4 LBL4),
    forall (BLK6 : rw_cells psegs m6 (A + 16) [CB (Z.to_nat newn) (repeat (Z_to_bv 8 0) (Z.to_nat newn))]),
    forall (RA6 : ExecF.rng RNG6 A tb6),
    forall (RSA6 : ExecF.rng RNG6 (AsanEmbed.shad A) (AsanEmbed.shlen (tb6 + 7))),
    forall (FK6 : AFpZone.fpk (ac_L F) RNG RNG6),
    forall (FP6 : fpA F RNG6),
    forall (MI6 : mem_inv psegs m6),
    forall (STA6 : stk psegs m6 (zalloc_siteA_r2.AS.ac_lo F) (zalloc_siteA_r2.AS.ac_sp F)),
    forall (ERR6 : rw_cells psegs m6 RERRNO_A [C4 errv4]),
    forall (AUX6 : rauxv_okA m6 (zalloc_siteA_r2.AS.ac_ab F)),
    forall (SOE6 : zalloc_siteA_r2.MA.psa_so s6 = zalloc_siteA_r2.MA.psa_so s3'),
    forall (AEF6 : zalloc_siteA_r2.VR.aef_cells psegs PAEF_BLOCK PAEF_EXT m6 (L5.u5_dsA d3 5)),
    forall (SO6 : stdout_file m6 (zalloc_siteA_r2.MA.psa_so s6)),
    forall (PAY6 : bytes_at psegs m6 (zalloc_siteA_r2.AS.ac_pay F) (to_bytes (zalloc_siteA_r2.DSt.d_prog (L5.u5_dsA d3 5)))),
    forall (CFG6 : bytes_at psegs m6 (zalloc_siteA_r2.AS.ac_cfg F) (to_bytes (zalloc_siteA_r2.DSt.d_cfg (L5.u5_dsA d3 5)))),
    forall (UP6 : zalloc_siteA_r2.AS.astdout_ptr_cells m6),
    forall (RT6 : RtCellsA.rt_cellsA m6),
    forall (SZ6 : stk_shz0 psegs m6 (zalloc_siteA_r2.AS.ac_sp F) zalloc_siteA_r2.AS.ARM_STACK_A),
    forall (SW6 : stk_shw psegs m6 (zalloc_siteA_r2.AS.ac_sp F) zalloc_siteA_r2.AS.ARM_STACK_A),
    forall (SZV6 : shz0 psegs m6 (zalloc_siteA_r2.AS.V_A F) zalloc_siteA_r2.AS.A_V_SIZE),
    forall (GS6 : glob_shzA m6),
    forall (FRK6 : forall (A0 : Z) (cs : list cell), rw_cells psegs m4 A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2 ^ 47 -> rw_cells psegs m6 A0 cs),
    forall (PR46 : zalloc_siteA_r2.AS.presFA AI F (zalloc_siteA_r2.AS.winVA F) m4 m6),
    forall (ZP6 : zalloc_siteA_r2.ZA.zpresA AI (zalloc_siteA_r2.MI.LBa F LA4 LBL4) (ac_sp F) (zalloc_siteA_r2.AS.V_A F) m4 m6),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + zlength (d_cfg (L5.u5_dsA d3 5)) <= ac_pay F),
    forall (IB34 : ac_pay F + zlength (d_prog (L5.u5_dsA d3 5)) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (PEN4m : PenvA.penvA_m m4),
    forall (PEN4r : PenvA.penvA_rng RNG3),
    forall (PEN6r : PenvA.penvA_rng RNG6),
    forall (PEN6mK : forall (L' : ABase.alayout) (RNG' : footprint) (st' : AsanCtrl.astate) (LB' : list ABase.ablock), AMalloc_iface.AHEAP AI L' RNG' st' LB' m6 -> PenvA.penvA_m m6),
    forall (PSL6 : pslotsA F m6),
    forall (PS6 : L27.pscr27A F m6 j0 (wz (u8_val (M27.L5.u5_vsA c4 3) P3)) (wz (u8_val (M27.L5.u5_vsA c4 2) P3)) (wz (flag_val c P)) (wz (1 + flag_val c P)) (wz off) (wz (Z.of_N 27)) (wz (zlength bs)) j24),
    forall (PRA6 : presFA AI F (winArmA F) m m6),
    forall (EA6 : d_arena d6 = (p, tb6) :: d_arena (L5.u5_dsA d3 5)),
    forall (EH6 : d_h d6 = d_h (L5.u5_dsA d3 5)),
    forall (ET6 : d_t d6 = d_t (L5.u5_dsA d3 5)),
    forall (EB6 : d_blocks d6 = d_blocks (L5.u5_dsA d3 5)),
    forall (EP6 : d_prog d6 = d_prog (L5.u5_dsA d3 5)),
    forall (EC6 : d_cfg d6 = d_cfg (L5.u5_dsA d3 5)),
    forall (EL6 : d_live d6 = d_live (L5.u5_dsA d3 5) + tb6),
    forall (LRG6 : LIB m6 d6 (pws c6) ((p, A, tb6) :: LA4) LBL4),
    forall (MO6 : MemInvAo LIB hp AI glob_shzA F RNG6 d6 s6 m6 c6 ((p, A, tb6) :: LA4) LBL4 errv4),
    forall (DI6 : dinv d6),
    forall (MF06 : mf 1 d d6),
    forall (HB6 : In (to_ablock (p, A, tb6)) (LBa F ((p, A, tb6) :: LA4) LBL4)),
    forall (AB0 : 6533120 <= A),
    forall (AB1 : 0 <= tb6),
    forall (AB2 : A + tb6 <= ATOP),
    forall (KH35 : d_h (L5.u5_dsA d3 5) = d_h d3),
    forall (NE5 : nthN slot (d_h (L5.u5_dsA d3 5)) h_empty = e),
    forall (BAT6 : bytes_at psegs m6 pv (to_bytes bs)),
    forall (pb6 : aptrA),
    forall (Ab6 tbs : Z),
    forall (INA6 : In (pb6, Ab6, tbs) (lib_arenaA LA4)),
    forall (PSA6 : pv = Ab6 + 16),
    forall (TBB6 : 16 + zlength bs <= tbs),
    forall (HBS : In (to_ablock (pb6, Ab6, tbs)) (LBa F ((p, A, tb6) :: LA4) LBL4)),
    forall (BS0 : ABase.AIMG_HI <= Ab6),
    forall (BS1 : 0 <= tbs),
    forall (BS2 : Ab6 + tbs <= ATOP),
    forall (APART : A + tb6 <= Ab6 \/ Ab6 + tbs <= A),
    forall (SHP : shz psegs m6 pv newn),
    forall (AWP : Callee6a.asan_win m6 pv newn),
    forall (RP : ExecF.rng RNG6 pv newn),
    forall (WSP : CalleeF6a.win_shad_rng RNG6 pv newn),
    forall (SHQ : shz psegs m6 (A + 16) newn),
    forall (AWQ : Callee6a.asan_win m6 (A + 16) newn),
    forall (RQ : ExecF.rng RNG6 (A + 16) newn),
    forall (WSQ : CalleeF6a.win_shad_rng RNG6 (A + 16) newn),
    forall (BSP : bv_unsigned (wz (ac_sp F)) = ac_sp F),
    forall (RD : rdn psegs m6 (wa pv) (Z.to_nat newn) = Some (firstn (Z.to_nat newn) (skipn 0 (to_bytes bs)))),
    forall (MAPQ : MemRel.mapped m6 (A + 16) newn),
    forall (SZW : stk_shz0 psegs m6 (ac_sp F) Callee6a.AM_STK),
    forall (MAPS : MemRel.mapped m6 (ac_sp F - Callee6a.AM_STK) Callee6a.AM_STK),
    forall (FSTK6 : ExecF.rng RNG6 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG6 : ExecF.rng RNG6 AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (q0 q1 q2 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 : word),
    forall (m7 : mem),
    let bsc : list byte := firstn (Z.to_nat newn) (to_bytes bs) in
    forall (AG7 : MemRel.agree_out (stk_out (ac_sp F) Callee6a.AM_STK) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m6 (SymEx2Expr.zw (A + 16)) bsc) m7),
    forall (SZ7 : stk_shz0 Segs6a.s6a_segs m7 (ac_sp F) Callee6a.AM_STK),
    forall (GR7 : forall x : word, m6 x <> None -> m7 x <> None),
    forall (MI7 : mem_inv Segs6a.s6a_segs m7),
    forall (LTB : length bsc = Z.to_nat newn),
    forall (WB7 : forall x : word, ~ A + 16 <= bv_unsigned x < A + 16 + newn -> ~ MemRel.in_franges (stk_out (ac_sp F) Callee6a.AM_STK) (bv_unsigned x) -> m7 x = m6 x),
    forall (OUTS : forall a : Z, ~ ac_sp F - 4096 <= a < ac_sp F -> ~ shadow_of (ac_sp F - 4096) <= a < shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096) -> ~ MemRel.in_franges (stk_out (ac_sp F) Callee6a.AM_STK) a),
    forall (SZW6u : u8ro psegs m6 (shadow_of (ac_sp F - 4096)) (repeat (Z_to_bv 8 0) (nshz (ac_sp F - 4096) 4096))),
    forall (SZ7u : u8ro Segs6a.s6a_segs m7 (shadow_of (ac_sp F - 4096)) (repeat (Z_to_bv 8 0) (nshz (ac_sp F - 4096) 4096))),
    forall (SHL7 : 6533120 <= shadow_of (ac_sp F - 4096)),
    forall (E67 : forall a : Z, 0 <= a < 2 ^ 64 -> ~ A + 16 <= a < A + 16 + newn -> ~ ac_sp F - 4096 <= a < ac_sp F -> m7 (wa a) = m6 (wa a)),
    forall (HP6h : AMalloc_iface.AHEAP AI (ac_L F) RNG6 (psa_m s6) ({| ArmTopKitA.AB.ab_kind := ABase.ABHeap p; ArmTopKitA.AB.ab_addr := A; ArmTopKitA.AB.ab_size := tb6 |} :: LBa F LA4 LBL4) m6),
    forall (ZP67 : A_zallocA.zpresA AI (LBa F LA4 LBL4) (ac_sp F) (V_A F) m6 m7),
    forall (ZP47 : A_zallocA.zpresA AI (LBa F LA4 LBL4) (ac_sp F) (V_A F) m4 m7),
    let W7 : list (Z * Z) := [(A + 16, A + 16 + newn); (ac_sp F - 4096, ac_sp F); (shadow_of (ac_sp F - 4096), shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096))] in
    forall (MU67 : munch W7 m6 m7),
    forall (HP7 : AMalloc_iface.AHEAP AI (ac_L F) RNG6 (psa_m s6) ({| ArmTopKitA.AB.ab_kind := ABase.ABHeap p; ArmTopKitA.AB.ab_addr := A; ArmTopKitA.AB.ab_size := tb6 |} :: LBa F LA4 LBL4) m7),
    forall (BK6 : 6533120 <= A /\ A + tb6 <= 2147446784 \/ 17594333495296 <= A /\ A + tb6 <= ATOP),
    forall (BT6 : A + tb6 <= ATOP),
    forall (SZV7 : shz0 psegs m7 (V_A F) VSIZE),
    forall (RT7 : RtCellsA.rt_cellsA m7),
    forall (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (COM7 : A_sitesA.zsite_commonA AI glob_shzA F s3' s6 (L5.u5_dsA d3 5) LA4 LBL4 (ac_sp F) m4 m7 errv4),
    forall (VH7 : vhull_okA RNG6 m7 (V_A F)),
    forall (CH7o : arena_chain psegs m7 (mv_arena (L5.u5_vsA c4 5)) (d_arena (L5.u5_dsA d3 5)) LA4),
    forall (SCR7o : scratch_okA m7 (L5.u5_dsA d3 5) LA4),
    forall (LR7o : LIB m7 (L5.u5_dsA d3 5) (pws (L5.u5_vsA c4 5)) LA4 LBL4),
    forall (MI7' : mem_inv psegs m7),
    forall (STK7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (ERR7 : rw_cells psegs m7 RERRNO_A [C4 errv4]),
    forall (AUX7 : rauxv_okA m7 (ac_ab F)),
    forall (SOE7 : psa_so s6 = psa_so s3'),
    forall (AEF7 : aef_cells psegs PAEF_BLOCK PAEF_EXT m7 (L5.u5_dsA d3 5)),
    forall (SO7 : stdout_file m7 (psa_so s6)),
    forall (PAY7 : bytes_at psegs m7 (ac_pay F) (to_bytes (d_prog (L5.u5_dsA d3 5)))),
    forall (CFG7 : bytes_at psegs m7 (ac_cfg F) (to_bytes (d_cfg (L5.u5_dsA d3 5)))),
    forall (UP7 : astdout_ptr_cells m7),
    forall (RT7' : RtCellsA.rt_cellsA m7),
    forall (SZ07 : stk_shz0 psegs m7 (ac_sp F) ARM_STACK_A),
    forall (SW7 : stk_shw psegs m7 (ac_sp F) ARM_STACK_A),
    forall (SZV7' : shz0 psegs m7 (V_A F) A_V_SIZE),
    forall (GS7 : glob_shzA m7),
    forall (FRK7 : forall (A0 : Z) (cs : list cell), rw_cells psegs m4 A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2 ^ 47 -> rw_cells psegs m7 A0 cs),
    forall (PR47 : presFA AI F (winVA F) m4 m7),
    forall (ZP47' : A_zallocA.zpresA AI (LBa F LA4 LBL4) (ac_sp F) (V_A F) m4 m7),
    EX.evtF psegs RNG6 (fun ms' : machine_state => ImplA.implMDA RNG6 ((' (copy', lenr) <- (if (mode =? 0)%N then ret (set_nthN (Z.to_N off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) (Z.lxor (nthN (Z.to_N off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) 0) (1 + u8_val (D27.L5.u5_vsA c4 4) P3 mod 255)), 0) else if (mode =? 2)%N then fb <- dsl_fill (Z.to_N (if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs));; ret (firstn (Z.to_nat off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) ++ fb ++ skipn (Z.to_nat (off + (if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs))) (map byte_of (zfirstn newn bs) ++ repeatN 0 0), if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs) else ret (map byte_of (zfirstn newn bs) ++ repeatN 0 0, 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs));; znote psa_so set_so_psa (DslBytes.s "mutate kind=" ++ (if kf then DslBytes.s "zbuf" else DslBytes.s "raw") ++ DslBytes.s " mode=" ++ udecN mode ++ DslBytes.s " src=" ++ udecZ (zlength bs) ++ DslBytes.s " off=" ++ udecZ off ++ DslBytes.s " len=" ++ udecZ (if (mode =? 2)%N then lenr else 0) ++ DslBytes.s " mask=" ++ hex2 (1 + u8_val (D27.L5.u5_vsA c4 4) P3 mod 255) ++ nl);;; zreport psa_so set_so_psa (DslBytes.s "  out") 0 copy';;; dsl_hput Lz (z_killD zkill_def zkill_inf) (1 + flag_val c P) (Some (obj_of_kind (1 + flag_val c P) copy')) newn;;; ret DSL_OK) d6) s6 (fun (p0 : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p0.1 p0.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz W27.P27_RET_MC) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) q0 q1 q2 s0 (wz (ac_s1 F)) (wz (A + 16)) qa1 qa2 qa3 qa4 qa5 qa6 qa7 (wz (zlength bs)) (wz pv) (wz (A + 16)) (wz newn) (wz (Z.of_N 27)) (wz (shadow_of (ac_fr F))) (wz (u8_val (flag_vmc c P) P mod 3)) (wz (u8_val (M27.L5.u5_vsA c4 4) P3)) (wz (V_A F)) (wz (V_A F + 576)) q3 q4 q5 q6) FR3 (wz W27.P27_RET_MC) fc3 None m7 (seg_rom AImg.asegs)).
  Proof.
    intros F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO P PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 kf KFV mode MDV d2 c3 REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 W1 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 bs OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1 PD3 PLP3 P3 V3 PB3 MI3' PRE3 FOK3 STK3 LO3 ATL3 VLO3 PLO3 PLEN3 SHB3 SZV3 SZP3 AMV3 AMP3 IHV3 RST3 RIM3 RV3 RVS3 RP3 RPS3 E5 EO EL EM Q144 Q152 Q160 Q168 Q232 Q360 Q504 BR ML16 MSB0 MSBB MSPS MNR MR144 MR232 MR360 MR504 m4 y1 y12 y13 y14 y15 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4 D144 D152 D160 D168 off D232 D360 D504 MC4 PSL4 PS4 PR34 PRA4 REL5 WF5 K35 MF35 DI35 DI5 MF05 AF05 MZ MEQ RO0 RO1 newn OFR NB1 LZN LZ6 LZT LA4 LBL4 errv4 MO4 HP4 STK4 SZ4 s6 RNG6 FPLE6 z0 zz1 zz2 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 m6 ZC6 VH6 p A tb6 BR6 LIVE6 c6 V6 d6 REL6 WF6 CH6 SCR6 HP6 LR6 BLK6 RA6 RSA6 FK6 FP6 MI6 STA6 ERR6 AUX6 SOE6 AEF6 SO6 PAY6 CFG6 UP6 RT6 SZ6 SW6 SZV6 GS6 FRK6 PR46 ZP6 IB14 IB24 IB34 PEN4m PEN4r PEN6r PEN6mK PSL6 PS6 PRA6 EA6 EH6 ET6 EB6 EP6 EC6 EL6 LRG6 MO6 DI6 MF06 HB6 AB0 AB1 AB2 KH35 NE5 BAT6 pb6 Ab6 tbs INA6 PSA6 TBB6 HBS BS0 BS1 BS2 APART SHP AWP RP WSP SHQ AWQ RQ WSQ BSP RD MAPQ SZW MAPS FSTK6 FIMG6 q0 q1 q2 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 m7 bsc AG7 SZ7 GR7 MI7 LTB WB7 OUTS SZW6u SZ7u SHL7 E67 HP6h ZP67 ZP47 W7 MU67 HP7 BK6 BT6 SZV7 RT7 ST7 COM7 VH7 CH7o SCR7o LR7o MI7' STK7 ERR7 AUX7 SOE7 AEF7 SO7 PAY7 CFG7 UP7 RT7' SZ07 SW7 SZV7' GS7 FRK7 PR47 ZP47'.
        pose proof VFK as (cf & INF & VSZ).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP6 HB6
                      (A_minvA.In_LBa_fk F ((p, A, tb6) :: LA4) LBL4 _ INF) ltac:(unfold to_ablock; discriminate)) as VAP.
        unfold to_ablock in VAP.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size fst snd] in VAP.
        assert (V7 : VAT psegs m7 (V_A F) c6).
        { unfold VAT in V6 |- *. eapply A_keepWA.rw_cells_agreeK; [exact V6|].
          intros a Ha. rewrite vcells_size in Ha. apply E67;
            clear - Ha VB VIMa VAB VLO AB0 AB2 AH ALS ALO AL NB1 BK6 BT6 AB47 VAP VSZ;
            unfold VSIZE, A_V_SIZE, V_A, A_V_OFF, ARM_STACK_A, tb6 in *; lia. }
        assert (CH7 : arena_chain psegs m7 (mv_arena c6) (d_arena d6) ((p, A, tb6) :: LA4)).
        { change (mv_arena c6) with A. rewrite EA6 in CH6 |- *. cbn [arena_chain] in CH6 |- *.
          destruct CH6 as (Q1 & Q2 & Q3 & AP & TR & next & RC & CHt).
          repeat (split; [first [reflexivity| assumption]|]). exists next. split.
          - eapply A_keepWA.rw_cells_agreeK; [exact RC|]. intros a Ha.
            cbn [cells_size csize Nat.add] in Ha. apply E67; clear - Ha AB0 AB2 AH ALS ALO AL NB1; unfold ARM_STACK_A, tb6 in *; lia.
          - eapply A_sitesA.arena_chain_keepA; [| exact CHt].
            intros b A0 cs Hb B1 B2 RCb. eapply A_keepWA.rw_cells_agreeK; [exact RCb|]. intros a Ha.
            pose proof (head_apartA _ _ _ F LA4 LBL4 m6 (p, A, tb6) b HP6 Hb) as APb.
            assert (HBb : In (to_ablock b) (LBa F ((p, A, tb6) :: LA4) LBL4))
              by (apply A_minvA.In_LBa_l; apply in_or_app; right; apply in_or_app; left; right; exact Hb).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP6 HBb)
              as (Bb0 & Bb1 & Bb2).
            unfold to_ablock in Bb0, Bb1, Bb2.
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in Bb0, Bb1, Bb2.
            unfold ab3_addr, ab3_size in APb, B1, B2. cbn [fst snd] in APb.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Bb0.
            apply E67; clear - Ha B1 B2 APb Bb0 Bb1 Bb2 AH ALS ALO AL NB1; unfold ARM_STACK_A, tb6 in *; lia. }
        pose proof (A_sitesA.scratch_okA_grow m7 (L5.u5_dsA d3 5) d6 LA4 (p, A, tb6) SCR7o ET6) as SCR7.
        assert (HP7g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG6 (psa_m s6)
                         (LBa F ((p, A, tb6) :: LA4) LBL4) m7).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HP7].
          unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc. apply Permutation_middle. }
        assert (LR7 : LIB m7 d6 (pws c6) ((p, A, tb6) :: LA4) LBL4)
          by exact (LR_ARENA m7 d6 (pws c6) LA4 LBL4 (L5.u5_dsA d3 5) p A tb6 EA6 EH6 ET6 EB6 LR7o).
        assert (PEN7m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m7).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
          all: first [ exact ASITE | exact ZP47 | exact HP4 | exact HP7g | exact PEN4m
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS)
                     | exact ACI_GOTSTD | exact ACI_STDC
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS) ]. }
        assert (MO7 : MemInvAo LIB hp AI glob_shzA F RNG6 d6 s6 m7 c6 ((p, A, tb6) :: LA4) LBL4 errv4).
        { split; [exact V7|]. split; [exact REL6|]. split; [exact WF6|]. split; [exact CH7|]. split; [exact SCR7|].
          split; [exact HP7g|]. split; [exact LR7|]. split; [exact (aef_cells_zgrantA27 _ _ _ _ AEF7)|]. split; [exact SO7|].
          split; [exact PAY7|]. split; [exact CFG7|]. split; [exact IB14|]. split; [exact IB24|]. split; [exact IB34|].
          split; [exact ERR7|]. split; [exact UP7|]. split; [exact MI7|]. split; [exact STK7|]. split; [exact AUX7|].
          split; [exact RT7|]. split; [exact SZ07|]. split; [exact SW7|]. split; [exact SZV7'|]. split; [exact GS7|].
          split; [exact VH7|]. split; [exact PEN7m| exact PEN6r]. }
    exact (mut27_growBA F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 KFV MDV REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 bs OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1 PD3 PLP3 V3 PB3 MI3' PRE3 FOK3 STK3 LO3 ATL3 VLO3 PLO3 PLEN3 SHB3 SZV3 SZP3 AMV3 AMP3 IHV3 RST3 RIM3 RV3 RVS3 RP3 RPS3 E5 EO EL EM Q144 Q152 Q160 Q168 Q232 Q360 Q504 BR ML16 MSB0 MSBB MSPS MNR MR144 MR232 MR360 MR504 m4 y1 y12 y13 y14 y15 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4 D144 D152 D160 D168 D232 D360 D504 MC4 PSL4 PS4 PR34 PRA4 REL5 WF5 K35 MF35 DI35 DI5 MF05 AF05 MZ MEQ RO0 RO1 OFR NB1 LZN LZ6 LZT LA4 LBL4 errv4 MO4 HP4 STK4 SZ4 s6 RNG6 FPLE6 z0 zz1 zz2 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 m6 ZC6 VH6 p A BR6 LIVE6 V6 REL6 WF6 CH6 SCR6 HP6 LR6 BLK6 RA6 RSA6 FK6 FP6 MI6 STA6 ERR6 AUX6 SOE6 AEF6 SO6 PAY6 CFG6 UP6 RT6 SZ6 SW6 SZV6 GS6 FRK6 PR46 ZP6 IB14 IB24 IB34 PEN4m PEN4r PEN6r PEN6mK PSL6 PS6 PRA6 EA6 EH6 ET6 EB6 EP6 EC6 EL6 LRG6 MO6 DI6 MF06 HB6 AB0 AB1 AB2 KH35 NE5 BAT6 pb6 Ab6 tbs INA6 PSA6 TBB6 HBS BS0 BS1 BS2 APART SHP AWP RP WSP SHQ AWQ RQ WSQ BSP RD MAPQ SZW MAPS FSTK6 FIMG6 q0 q1 q2 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 m7 AG7 SZ7 GR7 MI7 LTB WB7 OUTS SZW6u SZ7u SHL7 E67 HP6h ZP67 ZP47 MU67 HP7 BK6 BT6 SZV7 RT7 ST7 COM7 VH7 CH7o SCR7o LR7o MI7' STK7 ERR7 AUX7 SOE7 AEF7 SO7 PAY7 CFG7 UP7 RT7' SZ07 SW7 SZV7' GS7 FRK7 PR47 ZP47' cf INF VSZ VAP V7 CH7 SCR7 HP7g LR7 PEN7m MO7).
  Qed.
  Lemma mut27_grantBA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (SLT : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (FP : fpA F RNG),
    forall (c : vmc),
    forall (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (RV : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (FRM : frm0 fc),
    forall (ASITE : actx_siteA F),
    forall (MC0 : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (V : VAT psegs m (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (psa_so s)),
    let P : list byte := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegs m (ac_pay F) P),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (SPC : astdout_ptr_cells m),
    forall (MI : mem_inv psegs m),
    forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m),
    forall (VH : vhull_okA RNG m (V_A F)),
    forall (PEN : PenvA.penvA RNG m),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    let kf : bool := (flagD d).1 in
    forall (KFV : Z.b2z kf = flag_val c P),
    let mode : N := (choiceDA 3 (flagD d).2).1 in
    forall (MDV : Z.of_N mode = u8_val (flag_vmc c P) P mod 3),
    let d2 : DS := (choiceDA 3 (flagD d).2).2 in
    let c3 : vmc := set_pc (flag_vmc c P) (u8_pc (flag_vmc c P)) in
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c3),
    forall (WF2 : vm_wf d2),
    forall (K02 : AKitDefs.dkeepA d d2),
    forall (MF02 : mf 0 d d2),
    forall (DI2 : dinv d2),
    forall (FB : flag_val c P = 0 \/ flag_val c P = 1),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : forall b : ABase.ablock, In b (ac_fk F) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (VFK : exists c : Z, In {| ArmTopKitA.AB.ab_kind := ABase.ABFake c; ArmTopKitA.AB.ab_addr := ac_fr F; ArmTopKitA.AB.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ2 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (AMVa : amem_rng (V_A F) A_V_SIZE),
    forall (VIMa : 6533120 <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF2 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (ATR : atraces_okA (ac_L F)),
    forall (TOP47 : ABase.al_top (ac_L F) <= 2 ^ 47),
    forall (SLT47 : ac_s1 F + 536 <= 2 ^ 47),
    forall (V0 : VAT psegs m (V_A F) c),
    forall (PB0 : u8ro psegs m (mv_prog c) P),
    forall (MI0 : mem_inv psegs m),
    forall (PRE0 : u8_pre (V_A F) c P),
    forall (FOK0 : flag_ok c),
    forall (STK0 : stk psegs m (ac_lo F) (ac_sp F)),
    forall (LO4096 : ac_lo F + 4096 <= ac_sp F),
    forall (ATL : ATOP <= ac_lo F),
    forall (VLO : V_A F + VSIZE <= ac_lo F),
    forall (PLO : mv_prog c + mv_prog_len c <= ac_lo F),
    forall (PLEN : 0 < mv_prog_len c),
    forall (SHB0 : shbase_ok psegs m),
    forall (SZV0 : shz0 psegs m (V_A F) VSIZE),
    forall (SZP0 : shz psegs m (mv_prog c) (mv_prog_len c)),
    forall (AMV : amem_rng (V_A F) VSIZE),
    forall (AMP : amem_rng (mv_prog c) (mv_prog_len c)),
    forall (IHV : 6533120 <= V_A F),
    forall (RST : ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)),
    forall (RIM : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (RV1 : ExecF.rng RNG (V_A F) VSIZE),
    forall (RVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))),
    forall (RP1 : ExecF.rng RNG (mv_prog c) (mv_prog_len c)),
    forall (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (FIMGS : ExecF.rng RNG (shadow_of AddrAU.dz_read_stage) (shadow_of 6533120 - shadow_of AddrAU.dz_read_stage)),
    forall (FAKR : AFake_iface.afake_rng (ac_L F) RNG),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (j0 : list byte),
    forall (w144 w152 w160 w168 w232 w360 w504 : word),
    forall (j24 : list byte),
    forall (PS0 : L27.pscr27A F m j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (C504 : rw_cells psegs m (ac_s1 F + 504) [C8 w504]),
    forall (m1 m2 : mem),
    forall (z5 z13 z14 z15 z16 z17 : word),
    let W1 : list (Z * Z) := [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)] in
    forall (MU1 : munch W1 m m1),
    forall (WM1 : wmono psegs m m1),
    forall (MI1 : mem_inv psegs m1),
    forall (V1 : VAT psegs m1 (V_A F) c3),
    forall (PB1 : u8ro psegs m1 (mv_prog c) P),
    forall (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (SHB1 : shbase_ok psegs m1),
    forall (SZV1 : shz0 psegs m1 (V_A F) VSIZE),
    forall (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)),
    forall (MU2 : munch [(ac_s1 F + 504, ac_s1 F + 512)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (MI2 : mem_inv psegs m2),
    forall (C504' : rw_cells psegs m2 (ac_s1 F + 504) [C8 (wz 0)]),
    forall (HW1 : Forall (ArmTopKitA.VSw F) W1),
    forall (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m1 c3),
    forall (PR01 : presFA AI F (winVA F) m m1),
    forall (PS1 : L27.pscr27A F m1 j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (HW2 : Forall (L27.word_ivA F) [(ac_s1 F + 504, ac_s1 F + 512)]),
    forall (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m2 c3),
    forall (PS2 : L27.pscr27A F m2 j0 w144 w152 w160 w168 w232 w360 (wz 0) j24),
    forall (LA2 LBL2 : list ablk3),
    forall (errv2 : word),
    forall (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d2 s m2 c3 LA2 LBL2 errv2),
    forall (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SW2 : stk_shw psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SZ42 : shz0 psegs m2 (ac_s1 F + ASpFrame.A_SCR4) 32),
    forall (slot : N),
    forall (e : handle zobj),
    forall (d3 : DS),
    forall (s3' : PStateA),
    forall (RNG3 : footprint),
    forall (FPK3 : AFpZone.fpk (ac_L F) RNG RNG3),
    forall (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
    forall (FR3 : bvmap 5 word),
    forall (fc3 : bv 32),
    forall (m3 : mem),
    forall (c4 : vmc),
    forall (pv : Z),
    forall (FRM3 : frm0 fc3),
    forall (MC3 : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (bs : list Z),
    forall (OC3 : rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (SE3 : m3 (wa (shadow_of (ac_s1 F + 504))) = m2 (wa (shadow_of (ac_s1 F + 504)))),
    forall (SWV3 : wview psegs m2 (wa (shadow_of (ac_s1 F + 504))) <> None -> wview psegs m3 (wa (shadow_of (ac_s1 F + 504))) <> None),
    forall (PR23 : presFA AI F (A_hgetS.hgWinA F (ac_s1 F + 504)) m2 m3),
    forall (DI3 : dinv d3),
    forall (MF23 : A_ksiteS.mfA 1 d2 d3),
    forall (DH3 : d_h d3 = d_h d2),
    forall (PWS3 : pws c4 = pws c3),
    forall (AR3 : mv_arena c4 = mv_arena c3),
    forall (DA3 : d_arena d3 = d_arena d2),
    forall (PV : 0 < pv < 2 ^ 64),
    forall (SL : (slot < 16)%N),
    forall (NE : nthN slot (d_h d3) h_empty = e),
    forall (KE : h_kind e = 1 + flag_val c P),
    forall (PSV : nthN slot (pws c4) 0 = pv),
    forall (NR : 0 <= h_n e < 2 ^ 64),
    forall (VB : V_A F + A_V_SIZE <= ac_sp F),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (PSL1 : pslotsA F m1),
    forall (PSL2 : pslotsA F m2),
    forall (PSL3 : pslotsA F m3),
    forall (PS3 : L27.pscr27A F m3 j0 w144 w152 w160 w168 w232 w360 (wz (zlength bs)) j24),
    forall (FP3 : fpA F RNG3),
    forall (PRA3 : presFA AI F (winArmA F) m m3),
    forall (MF03 : mf 1 d d3),
    forall (AF03 : arm_frame d d3),
    forall (FSTK3 : ExecF.rng RNG3 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (MC3' : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (MO3 : MemInvAo LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4 LA3 LBL3 errv3),
    forall (MI3 : mem_inv psegs m3),
    forall (SKIP3 : forall x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 : word, x22 = wz (Z.of_N 27) -> x20 = wz 2 -> EX.evtF psegs RNG3 (fun ms' : machine_state => ImplA.implMDA RNG3 (retD DSL_SKIP d3) s3' (fun (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p.1 p.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz W27.P27_RET_HGET) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (u8_val (flag_vmc c P) P)) x22 (wz (shadow_of (ac_fr F))) x24 x25 (wz (V_A F)) (wz (V_A F + 576)) u3 u4 u5 u6) FR3 (wz W27.P27_SKIP) fc3 None m3 (seg_rom psegs))),
    forall (LL : LibRepA.lib_lawsA LIB LibRepA.hpA),
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c4),
    forall (WF3 : vm_wf d3),
    forall (LR3 : LIB m3 d3 (pws c4) LA3 LBL3),
    forall (IE : In e (d_h d3)),
    forall (o : zobj),
    forall (HPE : h_p e = Some o),
    forall (OB : o = ZO_raw bs \/ o = ZO_zbuf bs),
    forall (ZB : zobj_bytes o = bs),
    forall (HNE : h_n e = zlength bs),
    forall (BAT : bytes_at psegs m3 (nthN slot (pws c4) 0) (to_bytes bs)),
    forall (pb : aptrA),
    forall (Ab tb : Z),
    forall (INA : In (pb, Ab, tb) (lib_arenaA LA3)),
    forall (PSA : nthN slot (pws c4) 0 = Ab + 16),
    forall (TBB : 16 + zlength bs <= tb),
    forall (S1 : zlength bs <> 0),
    forall (PD3 : d_prog d3 = d_prog d),
    forall (PLP3 : 0 < Z.of_nat (length (d_prog d3))),
    let P3 : list byte := to_bytes (d_prog d3) in
    forall (V3 : VAT psegs m3 (V_A F) c4),
    forall (PB3 : u8ro psegs m3 (mv_prog c4) P3),
    forall (MI3' : mem_inv psegs m3),
    forall (PRE3 : u8_pre (V_A F) c4 P3),
    forall (FOK3 : flag_ok c4),
    forall (STK3 : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (LO3 : ac_lo F + 4096 <= ac_sp F),
    forall (ATL3 : ATOP <= ac_lo F),
    forall (VLO3 : V_A F + VSIZE <= ac_lo F),
    forall (PLO3 : mv_prog c4 + mv_prog_len c4 <= ac_lo F),
    forall (PLEN3 : 0 < mv_prog_len c4),
    forall (SHB3 : shbase_ok psegs m3),
    forall (SZV3 : shz0 psegs m3 (V_A F) VSIZE),
    forall (SZP3 : shz psegs m3 (mv_prog c4) (mv_prog_len c4)),
    forall (AMV3 : amem_rng (V_A F) VSIZE),
    forall (AMP3 : amem_rng (mv_prog c4) (mv_prog_len c4)),
    forall (IHV3 : 6533120 <= V_A F),
    forall (RST3 : ExecF.rng RNG3 (ac_lo F) (ac_sp F - ac_lo F)),
    forall (RIM3 : ExecF.rng RNG3 AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (RV3 : ExecF.rng RNG3 (V_A F) VSIZE),
    forall (RVS3 : ExecF.rng RNG3 (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))),
    forall (RP3 : ExecF.rng RNG3 (mv_prog c4) (mv_prog_len c4)),
    forall (RPS3 : ExecF.rng RNG3 (shadow_of (mv_prog c4)) (Z.of_nat (nshz (mv_prog c4) (mv_prog_len c4)))),
    forall (E5 : (choiceDA 255 (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).2).2 = D27.L5.u5_dsA d3 5),
    forall (EO : (ArmKitM1A.u16DA d3).1 = u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3),
    forall (EL : (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).1 = u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3),
    forall (EM : Z.of_N (choiceDA 255 (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).2).1 = u8_val (D27.L5.u5_vsA c4 4) P3 mod 255),
    forall (Q144 : rw_cells psegs m3 (ac_s1 F + 144) [C8 w144]),
    forall (Q152 : rw_cells psegs m3 (ac_s1 F + 152) [C8 w152]),
    forall (Q160 : rw_cells psegs m3 (ac_s1 F + 160) [C8 w160]),
    forall (Q168 : rw_cells psegs m3 (ac_s1 F + 168) [C8 w168]),
    forall (Q232 : rw_cells psegs m3 (ac_s1 F + 232) [C8 w232]),
    forall (Q360 : rw_cells psegs m3 (ac_s1 F + 360) [C8 w360]),
    forall (Q504 : rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (BR : 0 <= u8_val (flag_vmc c P) P < 256),
    forall (ML16 : ac_lo F + 16 <= ac_sp F),
    forall (MSB0 : 0 <= ac_s1 F),
    forall (MSBB : ac_s1 F + 536 <= 2 ^ 64),
    forall (MSPS : ac_sp F <= ac_s1 F),
    forall (MNR : 0 < zlength bs < 2 ^ 64),
    forall (MR144 : EX.rng RNG3 (ac_s1 F + 144) 32),
    forall (MR232 : EX.rng RNG3 (ac_s1 F + 232) 8),
    forall (MR360 : EX.rng RNG3 (ac_s1 F + 360) 8),
    forall (MR504 : EX.rng RNG3 (ac_s1 F + 504) 8),
    forall (m4 : mem),
    forall (y1 y12 y13 y14 y15 : word),
    forall (MU4 : munch (M27.W27mid (ac_s1 F) (V_A F) (ac_sp F)) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (MI4 : mem_inv psegs m4),
    forall (V4 : VAT psegs m4 (V_A F) (M27.L5.u5_vsA c4 5)),
    forall (PB4 : u8ro psegs m4 (mv_prog c4) P3),
    forall (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (SHB4 : shbase_ok psegs m4),
    forall (SZV4 : shz0 psegs m4 (V_A F) VSIZE),
    forall (SZP4 : shz psegs m4 (mv_prog c4) (mv_prog_len c4)),
    forall (D144 : rw_cells psegs m4 (ac_s1 F + 144) [C8 (wz (u8_val (M27.L5.u5_vsA c4 3) P3))]),
    forall (D152 : rw_cells psegs m4 (ac_s1 F + 152) [C8 (wz (u8_val (M27.L5.u5_vsA c4 2) P3))]),
    forall (D160 : rw_cells psegs m4 (ac_s1 F + 160) [C8 (wz (flag_val c P))]),
    forall (D168 : rw_cells psegs m4 (ac_s1 F + 168) [C8 (wz (1 + flag_val c P))]),
    let off : Z := (u8_val (L5.u5_vsA c4 0) P3 + 256 * u8_val (L5.u5_vsA c4 1) P3) mod zlength bs in
    forall (D232 : rw_cells psegs m4 (ac_s1 F + 232) [C8 (wz off)]),
    forall (D360 : rw_cells psegs m4 (ac_s1 F + 360) [C8 (wz (Z.of_N 27))]),
    forall (D504 : rw_cells psegs m4 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (MC4 : MemInvAc LIB hp AI glob_shzA F RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5)),
    forall (PSL4 : pslotsA F m4),
    forall (PS4 : L27.pscr27A F m4 j0 (wz (u8_val (M27.L5.u5_vsA c4 3) P3)) (wz (u8_val (M27.L5.u5_vsA c4 2) P3)) (wz (flag_val c P)) (wz (1 + flag_val c P)) (wz off) (wz (Z.of_N 27)) (wz (zlength bs)) j24),
    forall (PR34 : presFA AI F (winArmA F) m3 m4),
    forall (PRA4 : presFA AI F (winArmA F) m m4),
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) (L5.u5_dsA d3 5) (L5.u5_vsA c4 5)),
    forall (WF5 : vm_wf (L5.u5_dsA d3 5)),
    forall (K35 : AKitDefs.dkeepA d3 (L5.u5_dsA d3 5)),
    forall (MF35 : mf 0 d3 (L5.u5_dsA d3 5)),
    forall (DI35 : dinv d3 -> dinv (L5.u5_dsA d3 5)),
    forall (DI5 : dinv (L5.u5_dsA d3 5)),
    forall (MF05 : mf 1 d (L5.u5_dsA d3 5)),
    forall (AF05 : arm_frame d (L5.u5_dsA d3 5)),
    forall (MZ : u8_val (flag_vmc c P) P mod 3 = 1 \/ zlength bs <= AddrAU.dz_read_stage),
    forall (MEQ : (mode =? 1)%N = (u8_val (flag_vmc c P) P mod 3 =? 1)),
    forall (RO0 : 0 <= u8_val (L5.u5_vsA c4 0) P3 < 256),
    forall (RO1 : 0 <= u8_val (L5.u5_vsA c4 1) P3 < 256),
    let newn : Z := if u8_val (flag_vmc c P) P mod 3 =? 1 then if off =? 0 then 1 else off else zlength bs in
    forall (OFR : 0 <= off < zlength bs /\ off <= 65535),
    forall (NB1 : 1 <= newn <= zlength bs /\ newn <= AddrAU.dz_read_stage),
    forall (LZN : Z.of_nat (length (zfirstn newn bs)) = newn),
    forall (LZ6 : Z.of_nat (length (zfirstn newn bs)) <= AddrAU.dz_read_stage),
    forall (LZT : (N.of_nat (length (zfirstn newn bs)) + 0)%N = Z.to_N newn),
    forall (LA4 LBL4 : list ablk3),
    forall (errv4 : word),
    forall (MO4 : MemInvAo LIB hp AI glob_shzA F RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5) LA4 LBL4 errv4),
    forall (HP4 : AMalloc_iface.AHEAP AI (ac_L F) RNG3 (psa_m s3') (map to_ablock (ac_lb F ++ LA4 ++ LBL4) ++ ac_fk F) m4),
    forall (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (SZ4 : stk_shz0 psegs m4 (ac_sp F) ARM_STACK_A),
    forall (s6 : PStateA),
    forall (RNG6 : footprint),
    forall (FPLE6 : ITreeAU2.fp_le RNG3 RNG6),
    forall (z0 zz1 zz2 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 : word),
    forall (m6 : mem),
    forall (ZC6 : zalloc_siteA_r2.zsite_commonA AI glob_shzA F s3' s6 (L5.u5_dsA d3 5) LA4 LBL4 (ac_sp F) m4 m6 errv4),
    forall (VH6 : zalloc_siteA_r2.AS.vhull_okA RNG6 m6 (zalloc_siteA_r2.AS.V_A F)),
    forall (p : aptrA),
    forall (A : Z),
    let tb6 : Z := 16 + newn in
    forall (BR6 : ABase.ablock_range A tb6),
    forall (LIVE6 : zalloc_siteA_r2.DSt.d_live (L5.u5_dsA d3 5) + tb6 <= 4194304),
    let c6 : vmc := set_arena (L5.u5_vsA c4 5) A (mv_live (L5.u5_vsA c4 5) + tb6) in
    forall (V6 : zalloc_siteA_r2.VC.VAT psegs m6 (zalloc_siteA_r2.AS.V_A F) c6),
    let d6 : DS := A_zallocA.zgrantA (L5.u5_dsA d3 5) p tb6 in
    forall (REL6 : zalloc_siteA_r2.VR.vm_rel hp (zalloc_siteA_r2.AS.ac_pay F) (zalloc_siteA_r2.AS.ac_cfg F) d6 c6),
    forall (WF6 : zalloc_siteA_r2.VR.vm_wf d6),
    forall (CH6 : zalloc_siteA_r2.VR.arena_chain psegs m6 A (zalloc_siteA_r2.DSt.d_arena d6) ((p, A, tb6) :: LA4)),
    forall (SCR6 : zalloc_siteA_r2.AS.scratch_okA m6 d6 ((p, A, tb6) :: LA4)),
    forall (HP6 : AMalloc_iface.AHEAP AI (zalloc_siteA_r2.AS.ac_L F) RNG6 (zalloc_siteA_r2.MA.psa_m s6) (zalloc_siteA_r2.MI.LBa F ((p, A, tb6) :: LA4) LBL4) m6),
    forall (LR6 : LIB m6 (L5.u5_dsA d3 5) (zalloc_siteA_r2.AS.pws (L5.u5_vsA c4 5)) LA4 LBL4),
    forall (BLK6 : rw_cells psegs m6 (A + 16) [CB (Z.to_nat newn) (repeat (Z_to_bv 8 0) (Z.to_nat newn))]),
    forall (RA6 : ExecF.rng RNG6 A tb6),
    forall (RSA6 : ExecF.rng RNG6 (AsanEmbed.shad A) (AsanEmbed.shlen (tb6 + 7))),
    forall (FK6 : AFpZone.fpk (ac_L F) RNG RNG6),
    forall (FP6 : fpA F RNG6),
    forall (MI6 : mem_inv psegs m6),
    forall (STA6 : stk psegs m6 (zalloc_siteA_r2.AS.ac_lo F) (zalloc_siteA_r2.AS.ac_sp F)),
    forall (ERR6 : rw_cells psegs m6 RERRNO_A [C4 errv4]),
    forall (AUX6 : rauxv_okA m6 (zalloc_siteA_r2.AS.ac_ab F)),
    forall (SOE6 : zalloc_siteA_r2.MA.psa_so s6 = zalloc_siteA_r2.MA.psa_so s3'),
    forall (AEF6 : zalloc_siteA_r2.VR.aef_cells psegs PAEF_BLOCK PAEF_EXT m6 (L5.u5_dsA d3 5)),
    forall (SO6 : stdout_file m6 (zalloc_siteA_r2.MA.psa_so s6)),
    forall (PAY6 : bytes_at psegs m6 (zalloc_siteA_r2.AS.ac_pay F) (to_bytes (zalloc_siteA_r2.DSt.d_prog (L5.u5_dsA d3 5)))),
    forall (CFG6 : bytes_at psegs m6 (zalloc_siteA_r2.AS.ac_cfg F) (to_bytes (zalloc_siteA_r2.DSt.d_cfg (L5.u5_dsA d3 5)))),
    forall (UP6 : zalloc_siteA_r2.AS.astdout_ptr_cells m6),
    forall (RT6 : RtCellsA.rt_cellsA m6),
    forall (SZ6 : stk_shz0 psegs m6 (zalloc_siteA_r2.AS.ac_sp F) zalloc_siteA_r2.AS.ARM_STACK_A),
    forall (SW6 : stk_shw psegs m6 (zalloc_siteA_r2.AS.ac_sp F) zalloc_siteA_r2.AS.ARM_STACK_A),
    forall (SZV6 : shz0 psegs m6 (zalloc_siteA_r2.AS.V_A F) zalloc_siteA_r2.AS.A_V_SIZE),
    forall (GS6 : glob_shzA m6),
    forall (FRK6 : forall (A0 : Z) (cs : list cell), rw_cells psegs m4 A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2 ^ 47 -> rw_cells psegs m6 A0 cs),
    forall (PR46 : zalloc_siteA_r2.AS.presFA AI F (zalloc_siteA_r2.AS.winVA F) m4 m6),
    forall (ZP6 : zalloc_siteA_r2.ZA.zpresA AI (zalloc_siteA_r2.MI.LBa F LA4 LBL4) (ac_sp F) (zalloc_siteA_r2.AS.V_A F) m4 m6),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + zlength (d_cfg (L5.u5_dsA d3 5)) <= ac_pay F),
    forall (IB34 : ac_pay F + zlength (d_prog (L5.u5_dsA d3 5)) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (PEN4m : PenvA.penvA_m m4),
    forall (PEN4r : PenvA.penvA_rng RNG3),
    forall (PEN6r : PenvA.penvA_rng RNG6),
    forall (PEN6mK : forall (L' : ABase.alayout) (RNG' : footprint) (st' : AsanCtrl.astate) (LB' : list ABase.ablock), AMalloc_iface.AHEAP AI L' RNG' st' LB' m6 -> PenvA.penvA_m m6),
    forall (PSL6 : pslotsA F m6),
    forall (PS6 : L27.pscr27A F m6 j0 (wz (u8_val (M27.L5.u5_vsA c4 3) P3)) (wz (u8_val (M27.L5.u5_vsA c4 2) P3)) (wz (flag_val c P)) (wz (1 + flag_val c P)) (wz off) (wz (Z.of_N 27)) (wz (zlength bs)) j24),
    forall (PRA6 : presFA AI F (winArmA F) m m6),
    forall (EA6 : d_arena d6 = (p, tb6) :: d_arena (L5.u5_dsA d3 5)),
    forall (EH6 : d_h d6 = d_h (L5.u5_dsA d3 5)),
    forall (ET6 : d_t d6 = d_t (L5.u5_dsA d3 5)),
    forall (EB6 : d_blocks d6 = d_blocks (L5.u5_dsA d3 5)),
    forall (EP6 : d_prog d6 = d_prog (L5.u5_dsA d3 5)),
    forall (EC6 : d_cfg d6 = d_cfg (L5.u5_dsA d3 5)),
    forall (EL6 : d_live d6 = d_live (L5.u5_dsA d3 5) + tb6),
    forall (LRG6 : LIB m6 d6 (pws c6) ((p, A, tb6) :: LA4) LBL4),
    forall (MO6 : MemInvAo LIB hp AI glob_shzA F RNG6 d6 s6 m6 c6 ((p, A, tb6) :: LA4) LBL4 errv4),
    forall (DI6 : dinv d6),
    forall (MF06 : mf 1 d d6),
    forall (HB6 : In (to_ablock (p, A, tb6)) (LBa F ((p, A, tb6) :: LA4) LBL4)),
    forall (AB0 : 6533120 <= A),
    forall (AB1 : 0 <= tb6),
    forall (AB2 : A + tb6 <= ATOP),
    forall (KH35 : d_h (L5.u5_dsA d3 5) = d_h d3),
    forall (NE5 : nthN slot (d_h (L5.u5_dsA d3 5)) h_empty = e),
    forall (BAT6 : bytes_at psegs m6 pv (to_bytes bs)),
    forall (pb6 : aptrA),
    forall (Ab6 tbs : Z),
    forall (INA6 : In (pb6, Ab6, tbs) (lib_arenaA LA4)),
    forall (PSA6 : pv = Ab6 + 16),
    forall (TBB6 : 16 + zlength bs <= tbs),
    forall (HBS : In (to_ablock (pb6, Ab6, tbs)) (LBa F ((p, A, tb6) :: LA4) LBL4)),
    forall (BS0 : ABase.AIMG_HI <= Ab6),
    forall (BS1 : 0 <= tbs),
    forall (BS2 : Ab6 + tbs <= ATOP),
    forall (APART : A + tb6 <= Ab6 \/ Ab6 + tbs <= A),
    forall (SHP : shz psegs m6 pv newn),
    forall (AWP : Callee6a.asan_win m6 pv newn),
    forall (RP : ExecF.rng RNG6 pv newn),
    forall (WSP : CalleeF6a.win_shad_rng RNG6 pv newn),
    forall (SHQ : shz psegs m6 (A + 16) newn),
    forall (AWQ : Callee6a.asan_win m6 (A + 16) newn),
    forall (RQ : ExecF.rng RNG6 (A + 16) newn),
    forall (WSQ : CalleeF6a.win_shad_rng RNG6 (A + 16) newn),
    forall (BSP : bv_unsigned (wz (ac_sp F)) = ac_sp F),
    forall (RD : rdn psegs m6 (wa pv) (Z.to_nat newn) = Some (firstn (Z.to_nat newn) (skipn 0 (to_bytes bs)))),
    forall (MAPQ : MemRel.mapped m6 (A + 16) newn),
    forall (SZW : stk_shz0 psegs m6 (ac_sp F) Callee6a.AM_STK),
    forall (MAPS : MemRel.mapped m6 (ac_sp F - Callee6a.AM_STK) Callee6a.AM_STK),
    forall (FSTK6 : ExecF.rng RNG6 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG6 : ExecF.rng RNG6 AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (q0 q1 q2 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 : word),
    forall (m7 : mem),
    let bsc : list byte := firstn (Z.to_nat newn) (to_bytes bs) in
    forall (AG7 : MemRel.agree_out (stk_out (ac_sp F) Callee6a.AM_STK) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m6 (SymEx2Expr.zw (A + 16)) bsc) m7),
    forall (SZ7 : stk_shz0 Segs6a.s6a_segs m7 (ac_sp F) Callee6a.AM_STK),
    forall (GR7 : forall x : word, m6 x <> None -> m7 x <> None),
    forall (MI7 : mem_inv Segs6a.s6a_segs m7),
    forall (LTB : length bsc = Z.to_nat newn),
    forall (WB7 : forall x : word, ~ A + 16 <= bv_unsigned x < A + 16 + newn -> ~ MemRel.in_franges (stk_out (ac_sp F) Callee6a.AM_STK) (bv_unsigned x) -> m7 x = m6 x),
    forall (OUTS : forall a : Z, ~ ac_sp F - 4096 <= a < ac_sp F -> ~ shadow_of (ac_sp F - 4096) <= a < shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096) -> ~ MemRel.in_franges (stk_out (ac_sp F) Callee6a.AM_STK) a),
    forall (SZW6u : u8ro psegs m6 (shadow_of (ac_sp F - 4096)) (repeat (Z_to_bv 8 0) (nshz (ac_sp F - 4096) 4096))),
    forall (SZ7u : u8ro Segs6a.s6a_segs m7 (shadow_of (ac_sp F - 4096)) (repeat (Z_to_bv 8 0) (nshz (ac_sp F - 4096) 4096))),
    forall (SHL7 : 6533120 <= shadow_of (ac_sp F - 4096)),
    forall (E67 : forall a : Z, 0 <= a < 2 ^ 64 -> ~ A + 16 <= a < A + 16 + newn -> ~ ac_sp F - 4096 <= a < ac_sp F -> m7 (wa a) = m6 (wa a)),
    EX.evtF psegs RNG6 (fun ms' : machine_state => ImplA.implMDA RNG6 ((' (copy', lenr) <- (if (mode =? 0)%N then ret (set_nthN (Z.to_N off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) (Z.lxor (nthN (Z.to_N off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) 0) (1 + u8_val (D27.L5.u5_vsA c4 4) P3 mod 255)), 0) else if (mode =? 2)%N then fb <- dsl_fill (Z.to_N (if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs));; ret (firstn (Z.to_nat off) (map byte_of (zfirstn newn bs) ++ repeatN 0 0) ++ fb ++ skipn (Z.to_nat (off + (if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs))) (map byte_of (zfirstn newn bs) ++ repeatN 0 0), if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs) else ret (map byte_of (zfirstn newn bs) ++ repeatN 0 0, 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs));; znote psa_so set_so_psa (DslBytes.s "mutate kind=" ++ (if kf then DslBytes.s "zbuf" else DslBytes.s "raw") ++ DslBytes.s " mode=" ++ udecN mode ++ DslBytes.s " src=" ++ udecZ (zlength bs) ++ DslBytes.s " off=" ++ udecZ off ++ DslBytes.s " len=" ++ udecZ (if (mode =? 2)%N then lenr else 0) ++ DslBytes.s " mask=" ++ hex2 (1 + u8_val (D27.L5.u5_vsA c4 4) P3 mod 255) ++ nl);;; zreport psa_so set_so_psa (DslBytes.s "  out") 0 copy';;; dsl_hput Lz (z_killD zkill_def zkill_inf) (1 + flag_val c P) (Some (obj_of_kind (1 + flag_val c P) copy')) newn;;; ret DSL_OK) d6) s6 (fun (p0 : Z * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG'0 (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG'0 /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p0.1 p0.2) s'0 RNG'0 ms'') ms'0) ms') (MS (mkR (wz W27.P27_RET_MC) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) q0 q1 q2 s0 (wz (ac_s1 F)) (wz (A + 16)) qa1 qa2 qa3 qa4 qa5 qa6 qa7 (wz (zlength bs)) (wz pv) (wz (A + 16)) (wz newn) (wz (Z.of_N 27)) (wz (shadow_of (ac_fr F))) (wz (u8_val (flag_vmc c P) P mod 3)) (wz (u8_val (M27.L5.u5_vsA c4 4) P3)) (wz (V_A F)) (wz (V_A F + 576)) q3 q4 q5 q6) FR3 (wz W27.P27_RET_MC) fc3 None m7 (seg_rom AImg.asegs)).
  Proof.
    intros F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO P PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 kf KFV mode MDV d2 c3 REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 W1 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 bs OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1 PD3 PLP3 P3 V3 PB3 MI3' PRE3 FOK3 STK3 LO3 ATL3 VLO3 PLO3 PLEN3 SHB3 SZV3 SZP3 AMV3 AMP3 IHV3 RST3 RIM3 RV3 RVS3 RP3 RPS3 E5 EO EL EM Q144 Q152 Q160 Q168 Q232 Q360 Q504 BR ML16 MSB0 MSBB MSPS MNR MR144 MR232 MR360 MR504 m4 y1 y12 y13 y14 y15 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4 D144 D152 D160 D168 off D232 D360 D504 MC4 PSL4 PS4 PR34 PRA4 REL5 WF5 K35 MF35 DI35 DI5 MF05 AF05 MZ MEQ RO0 RO1 newn OFR NB1 LZN LZ6 LZT LA4 LBL4 errv4 MO4 HP4 STK4 SZ4 s6 RNG6 FPLE6 z0 zz1 zz2 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 m6 ZC6 VH6 p A tb6 BR6 LIVE6 c6 V6 d6 REL6 WF6 CH6 SCR6 HP6 LR6 BLK6 RA6 RSA6 FK6 FP6 MI6 STA6 ERR6 AUX6 SOE6 AEF6 SO6 PAY6 CFG6 UP6 RT6 SZ6 SW6 SZV6 GS6 FRK6 PR46 ZP6 IB14 IB24 IB34 PEN4m PEN4r PEN6r PEN6mK PSL6 PS6 PRA6 EA6 EH6 ET6 EB6 EP6 EC6 EL6 LRG6 MO6 DI6 MF06 HB6 AB0 AB1 AB2 KH35 NE5 BAT6 pb6 Ab6 tbs INA6 PSA6 TBB6 HBS BS0 BS1 BS2 APART SHP AWP RP WSP SHQ AWQ RQ WSQ BSP RD MAPQ SZW MAPS FSTK6 FIMG6 q0 q1 q2 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 m7 bsc AG7 SZ7 GR7 MI7 LTB WB7 OUTS SZW6u SZ7u SHL7 E67.
        assert (HP6h : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG6 (psa_m s6)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A tb6 :: LBa F LA4 LBL4) m6).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HP6].
          unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc.
          apply Permutation_sym, Permutation_middle. }
        assert (ZP67 : A_zallocA.zpresA AI (LBa F LA4 LBL4) (ac_sp F) (V_A F) m6 m7).
        { intros a Ha HC NV. split; [| intros WV; apply (ShadowKitA.wmono_grow psegs _ _ GR7); exact WV].
          pose proof (A_zallocA.client_lo AI _ _ _ _ _ (ac_sp F) a HP4 HC) as CL.
          apply E67; [exact Ha| |clear - CL NV Ha ALS ALO AL AH; unfold ARM_STACK_A in *; lia].
          intros HB'. eapply (A_zallocA.blk_not_client AI _ _ _ _ _ p A tb6 (ac_sp F) a HP6h);
            [clear - HB' NB1; unfold tb6 in *; lia| clear - HB' AB2 ALO ALS AL NB1; unfold tb6, ARM_STACK_A in *; lia| exact HC]. }
        assert (ZP47 : A_zallocA.zpresA AI (LBa F LA4 LBL4) (ac_sp F) (V_A F) m4 m7).
        { intros a Ha HC NV. destruct (ZP6 a Ha HC NV) as [E1' W1']. destruct (ZP67 a Ha HC NV) as [E2' W2'].
          split; [congruence| auto]. }
        set (W7 := [(A + 16, A + 16 + newn); (ac_sp F - 4096, ac_sp F);
                    (shadow_of (ac_sp F - 4096), shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096))]).
        assert (MU67 : munch W7 m6 m7).
        { intros x Hx. unfold W7 in Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
          apply WB7; [first [clear - H1; lia| lia]| apply OUTS; [first [clear - H2; lia| lia]| first [clear - H3; lia| lia]]]. }
        assert (HP7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG6 (psa_m s6)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A tb6 :: LBa F LA4 LBL4) m7).
        { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m6 m7 W7 HP6h MU67
                    (ShadowKitA.wmono_grow psegs _ _ GR7) _).
          unfold W7. constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
          - right; left. eexists. split; [left; reflexivity| cbn; clear - NB1; unfold tb6; lia].
          - left; left. clear - ALS ALO AL AH AB47 AAB S1SP. unfold ARM_STACK_A in *. lia.
          - right; right; left. clear - ALS ALO AL AH AB47 AAB S1SP. unfold ARM_STACK_A in *.
            unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
              rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
              rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
        pose proof BR6 as (BK6 & _ & BT6 & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK6.
        assert (SZV7 : shz0 psegs m7 (V_A F) VSIZE).
        { pose proof SZV6 as X. unfold A_V_SIZE in X. unfold shz0, u8ro in X |- *.
          eapply A_zallocA.bytes_at_keep; [exact X|]. intros i Hi. rewrite repeat_length in Hi.
          pose proof (A_minvA.nshz_val (V_A F) VSIZE ltac:(clear - VB VIMa; unfold V_A, A_V_OFF, A_V_SIZE in *; lia) ltac:(unfold VSIZE; lia)) as NV.
          unfold Mem.mrd. rewrite E67; [reflexivity| | |];
            clear - Hi NV VB VIMa VAB AB0 AB2 AH SHL7 ALS ALO AL NB1 BK6 BT6 AB47 VLO;
            unfold shadow_of, SHB in *; rewrite Z.shiftr_div_pow2 in * by (unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia);
            change (2 ^ 3) with 8 in *; unfold VSIZE, A_V_SIZE, ARM_STACK_A, tb6 in *; Z.div_mod_to_equations; lia. }
        pose proof (RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP6 HP7 RT6) as RT7.
        pose proof (A_keepWA.stk_growK m6 m7 (ac_lo F) (ac_sp F) STA6 GR7) as ST7.
        destruct (A_sitesA.zkeep_minvA LIB hp AI glob_shzA LR_FRAMEc
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS)
                    ACI_GOTSTD ACI_STDC
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS)
                    F RNG3 RNG6 (L5.u5_dsA d3 5) s3' s6 m4 m7 (L5.u5_vsA c4 5) LA4 LBL4 errv4 (ac_sp F) _ ASITE MO4
                    ltac:(clear - ALS; unfold ARM_STACK_A in *; lia) ltac:(lia) FPLE6 MI7 ST7 SOE6 RT7 SZV7 ZP47 HP7
                    (fun x Hx => or_intror Hx))
          as (COM7 & VH7 & CH7o & SCR7o & LR7o).
        pose proof COM7 as (MI7' & STK7 & ERR7 & AUX7 & SOE7 & AEF7 & SO7 & PAY7 & CFG7 & UP7 & RT7' & SZ07 & SW7 & SZV7'
                            & GS7 & FRK7 & PR47 & ZP47').
    exact (mut27_growA F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 KFV MDV REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 bs OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1 PD3 PLP3 V3 PB3 MI3' PRE3 FOK3 STK3 LO3 ATL3 VLO3 PLO3 PLEN3 SHB3 SZV3 SZP3 AMV3 AMP3 IHV3 RST3 RIM3 RV3 RVS3 RP3 RPS3 E5 EO EL EM Q144 Q152 Q160 Q168 Q232 Q360 Q504 BR ML16 MSB0 MSBB MSPS MNR MR144 MR232 MR360 MR504 m4 y1 y12 y13 y14 y15 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4 D144 D152 D160 D168 D232 D360 D504 MC4 PSL4 PS4 PR34 PRA4 REL5 WF5 K35 MF35 DI35 DI5 MF05 AF05 MZ MEQ RO0 RO1 OFR NB1 LZN LZ6 LZT LA4 LBL4 errv4 MO4 HP4 STK4 SZ4 s6 RNG6 FPLE6 z0 zz1 zz2 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 m6 ZC6 VH6 p A BR6 LIVE6 V6 REL6 WF6 CH6 SCR6 HP6 LR6 BLK6 RA6 RSA6 FK6 FP6 MI6 STA6 ERR6 AUX6 SOE6 AEF6 SO6 PAY6 CFG6 UP6 RT6 SZ6 SW6 SZV6 GS6 FRK6 PR46 ZP6 IB14 IB24 IB34 PEN4m PEN4r PEN6r PEN6mK PSL6 PS6 PRA6 EA6 EH6 ET6 EB6 EP6 EC6 EL6 LRG6 MO6 DI6 MF06 HB6 AB0 AB1 AB2 KH35 NE5 BAT6 pb6 Ab6 tbs INA6 PSA6 TBB6 HBS BS0 BS1 BS2 APART SHP AWP RP WSP SHQ AWQ RQ WSQ BSP RD MAPQ SZW MAPS FSTK6 FIMG6 q0 q1 q2 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 m7 AG7 SZ7 GR7 MI7 LTB WB7 OUTS SZW6u SZ7u SHL7 E67 HP6h ZP67 ZP47 MU67 HP7 BK6 BT6 SZV7 RT7 ST7 COM7 VH7 CH7o SCR7o LR7o MI7' STK7 ERR7 AUX7 SOE7 AEF7 SO7 PAY7 CFG7 UP7 RT7' SZ07 SW7 SZV7' GS7 FRK7 PR47 ZP47').
  Qed.
  Lemma mut27_grantA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (SLT : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (FP : fpA F RNG),
    forall (c : vmc),
    forall (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (RV : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (FRM : frm0 fc),
    forall (ASITE : actx_siteA F),
    forall (MC0 : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (V : VAT psegs m (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (psa_so s)),
    let P : list byte := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegs m (ac_pay F) P),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (SPC : astdout_ptr_cells m),
    forall (MI : mem_inv psegs m),
    forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m),
    forall (VH : vhull_okA RNG m (V_A F)),
    forall (PEN : PenvA.penvA RNG m),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    let kf : bool := (flagD d).1 in
    forall (KFV : Z.b2z kf = flag_val c P),
    let mode : N := (choiceDA 3 (flagD d).2).1 in
    forall (MDV : Z.of_N mode = u8_val (flag_vmc c P) P mod 3),
    let d2 : DS := (choiceDA 3 (flagD d).2).2 in
    let c3 : vmc := set_pc (flag_vmc c P) (u8_pc (flag_vmc c P)) in
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c3),
    forall (WF2 : vm_wf d2),
    forall (K02 : AKitDefs.dkeepA d d2),
    forall (MF02 : mf 0 d d2),
    forall (DI2 : dinv d2),
    forall (FB : flag_val c P = 0 \/ flag_val c P = 1),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : forall b : ABase.ablock, In b (ac_fk F) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (VFK : exists c : Z, In {| ArmTopKitA.AB.ab_kind := ABase.ABFake c; ArmTopKitA.AB.ab_addr := ac_fr F; ArmTopKitA.AB.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ2 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (AMVa : amem_rng (V_A F) A_V_SIZE),
    forall (VIMa : 6533120 <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF2 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (ATR : atraces_okA (ac_L F)),
    forall (TOP47 : ABase.al_top (ac_L F) <= 2 ^ 47),
    forall (SLT47 : ac_s1 F + 536 <= 2 ^ 47),
    forall (V0 : VAT psegs m (V_A F) c),
    forall (PB0 : u8ro psegs m (mv_prog c) P),
    forall (MI0 : mem_inv psegs m),
    forall (PRE0 : u8_pre (V_A F) c P),
    forall (FOK0 : flag_ok c),
    forall (STK0 : stk psegs m (ac_lo F) (ac_sp F)),
    forall (LO4096 : ac_lo F + 4096 <= ac_sp F),
    forall (ATL : ATOP <= ac_lo F),
    forall (VLO : V_A F + VSIZE <= ac_lo F),
    forall (PLO : mv_prog c + mv_prog_len c <= ac_lo F),
    forall (PLEN : 0 < mv_prog_len c),
    forall (SHB0 : shbase_ok psegs m),
    forall (SZV0 : shz0 psegs m (V_A F) VSIZE),
    forall (SZP0 : shz psegs m (mv_prog c) (mv_prog_len c)),
    forall (AMV : amem_rng (V_A F) VSIZE),
    forall (AMP : amem_rng (mv_prog c) (mv_prog_len c)),
    forall (IHV : 6533120 <= V_A F),
    forall (RST : ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)),
    forall (RIM : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (RV1 : ExecF.rng RNG (V_A F) VSIZE),
    forall (RVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))),
    forall (RP1 : ExecF.rng RNG (mv_prog c) (mv_prog_len c)),
    forall (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (FIMGS : ExecF.rng RNG (shadow_of AddrAU.dz_read_stage) (shadow_of 6533120 - shadow_of AddrAU.dz_read_stage)),
    forall (FAKR : AFake_iface.afake_rng (ac_L F) RNG),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (j0 : list byte),
    forall (w144 w152 w160 w168 w232 w360 w504 : word),
    forall (j24 : list byte),
    forall (PS0 : L27.pscr27A F m j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (C504 : rw_cells psegs m (ac_s1 F + 504) [C8 w504]),
    forall (m1 m2 : mem),
    forall (z5 z13 z14 z15 z16 z17 : word),
    let W1 : list (Z * Z) := [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)] in
    forall (MU1 : munch W1 m m1),
    forall (WM1 : wmono psegs m m1),
    forall (MI1 : mem_inv psegs m1),
    forall (V1 : VAT psegs m1 (V_A F) c3),
    forall (PB1 : u8ro psegs m1 (mv_prog c) P),
    forall (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (SHB1 : shbase_ok psegs m1),
    forall (SZV1 : shz0 psegs m1 (V_A F) VSIZE),
    forall (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)),
    forall (MU2 : munch [(ac_s1 F + 504, ac_s1 F + 512)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (MI2 : mem_inv psegs m2),
    forall (C504' : rw_cells psegs m2 (ac_s1 F + 504) [C8 (wz 0)]),
    forall (HW1 : Forall (ArmTopKitA.VSw F) W1),
    forall (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m1 c3),
    forall (PR01 : presFA AI F (winVA F) m m1),
    forall (PS1 : L27.pscr27A F m1 j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (HW2 : Forall (L27.word_ivA F) [(ac_s1 F + 504, ac_s1 F + 512)]),
    forall (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m2 c3),
    forall (PS2 : L27.pscr27A F m2 j0 w144 w152 w160 w168 w232 w360 (wz 0) j24),
    forall (LA2 LBL2 : list ablk3),
    forall (errv2 : word),
    forall (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d2 s m2 c3 LA2 LBL2 errv2),
    forall (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SW2 : stk_shw psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SZ42 : shz0 psegs m2 (ac_s1 F + ASpFrame.A_SCR4) 32),
    forall (slot : N),
    forall (e : handle zobj),
    forall (d3 : DS),
    forall (s3' : PStateA),
    forall (RNG3 : footprint),
    forall (FPK3 : AFpZone.fpk (ac_L F) RNG RNG3),
    forall (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
    forall (FR3 : bvmap 5 word),
    forall (fc3 : bv 32),
    forall (m3 : mem),
    forall (c4 : vmc),
    forall (pv : Z),
    forall (FRM3 : frm0 fc3),
    forall (MC3 : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (bs : list Z),
    forall (OC3 : rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (SE3 : m3 (wa (shadow_of (ac_s1 F + 504))) = m2 (wa (shadow_of (ac_s1 F + 504)))),
    forall (SWV3 : wview psegs m2 (wa (shadow_of (ac_s1 F + 504))) <> None -> wview psegs m3 (wa (shadow_of (ac_s1 F + 504))) <> None),
    forall (PR23 : presFA AI F (A_hgetS.hgWinA F (ac_s1 F + 504)) m2 m3),
    forall (DI3 : dinv d3),
    forall (MF23 : A_ksiteS.mfA 1 d2 d3),
    forall (DH3 : d_h d3 = d_h d2),
    forall (PWS3 : pws c4 = pws c3),
    forall (AR3 : mv_arena c4 = mv_arena c3),
    forall (DA3 : d_arena d3 = d_arena d2),
    forall (PV : 0 < pv < 2 ^ 64),
    forall (SL : (slot < 16)%N),
    forall (NE : nthN slot (d_h d3) h_empty = e),
    forall (KE : h_kind e = 1 + flag_val c P),
    forall (PSV : nthN slot (pws c4) 0 = pv),
    forall (NR : 0 <= h_n e < 2 ^ 64),
    forall (VB : V_A F + A_V_SIZE <= ac_sp F),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (PSL1 : pslotsA F m1),
    forall (PSL2 : pslotsA F m2),
    forall (PSL3 : pslotsA F m3),
    forall (PS3 : L27.pscr27A F m3 j0 w144 w152 w160 w168 w232 w360 (wz (zlength bs)) j24),
    forall (FP3 : fpA F RNG3),
    forall (PRA3 : presFA AI F (winArmA F) m m3),
    forall (MF03 : mf 1 d d3),
    forall (AF03 : arm_frame d d3),
    forall (FSTK3 : ExecF.rng RNG3 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (MC3' : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (MO3 : MemInvAo LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4 LA3 LBL3 errv3),
    forall (MI3 : mem_inv psegs m3),
    forall (SKIP3 : forall x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 : word, x22 = wz (Z.of_N 27) -> x20 = wz 2 -> EX.evtF psegs RNG3 (fun ms' : machine_state => ImplA.implMDA RNG3 (retD DSL_SKIP d3) s3' (fun (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p.1 p.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz W27.P27_RET_HGET) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (u8_val (flag_vmc c P) P)) x22 (wz (shadow_of (ac_fr F))) x24 x25 (wz (V_A F)) (wz (V_A F + 576)) u3 u4 u5 u6) FR3 (wz W27.P27_SKIP) fc3 None m3 (seg_rom psegs))),
    forall (LL : LibRepA.lib_lawsA LIB LibRepA.hpA),
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c4),
    forall (WF3 : vm_wf d3),
    forall (LR3 : LIB m3 d3 (pws c4) LA3 LBL3),
    forall (IE : In e (d_h d3)),
    forall (o : zobj),
    forall (HPE : h_p e = Some o),
    forall (OB : o = ZO_raw bs \/ o = ZO_zbuf bs),
    forall (ZB : zobj_bytes o = bs),
    forall (HNE : h_n e = zlength bs),
    forall (BAT : bytes_at psegs m3 (nthN slot (pws c4) 0) (to_bytes bs)),
    forall (pb : aptrA),
    forall (Ab tb : Z),
    forall (INA : In (pb, Ab, tb) (lib_arenaA LA3)),
    forall (PSA : nthN slot (pws c4) 0 = Ab + 16),
    forall (TBB : 16 + zlength bs <= tb),
    forall (S1 : zlength bs <> 0),
    forall (PD3 : d_prog d3 = d_prog d),
    forall (PLP3 : 0 < Z.of_nat (length (d_prog d3))),
    let P3 : list byte := to_bytes (d_prog d3) in
    forall (V3 : VAT psegs m3 (V_A F) c4),
    forall (PB3 : u8ro psegs m3 (mv_prog c4) P3),
    forall (MI3' : mem_inv psegs m3),
    forall (PRE3 : u8_pre (V_A F) c4 P3),
    forall (FOK3 : flag_ok c4),
    forall (STK3 : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (LO3 : ac_lo F + 4096 <= ac_sp F),
    forall (ATL3 : ATOP <= ac_lo F),
    forall (VLO3 : V_A F + VSIZE <= ac_lo F),
    forall (PLO3 : mv_prog c4 + mv_prog_len c4 <= ac_lo F),
    forall (PLEN3 : 0 < mv_prog_len c4),
    forall (SHB3 : shbase_ok psegs m3),
    forall (SZV3 : shz0 psegs m3 (V_A F) VSIZE),
    forall (SZP3 : shz psegs m3 (mv_prog c4) (mv_prog_len c4)),
    forall (AMV3 : amem_rng (V_A F) VSIZE),
    forall (AMP3 : amem_rng (mv_prog c4) (mv_prog_len c4)),
    forall (IHV3 : 6533120 <= V_A F),
    forall (RST3 : ExecF.rng RNG3 (ac_lo F) (ac_sp F - ac_lo F)),
    forall (RIM3 : ExecF.rng RNG3 AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (RV3 : ExecF.rng RNG3 (V_A F) VSIZE),
    forall (RVS3 : ExecF.rng RNG3 (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))),
    forall (RP3 : ExecF.rng RNG3 (mv_prog c4) (mv_prog_len c4)),
    forall (RPS3 : ExecF.rng RNG3 (shadow_of (mv_prog c4)) (Z.of_nat (nshz (mv_prog c4) (mv_prog_len c4)))),
    forall (E5 : (choiceDA 255 (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).2).2 = D27.L5.u5_dsA d3 5),
    forall (EO : (ArmKitM1A.u16DA d3).1 = u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3),
    forall (EL : (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).1 = u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3),
    forall (EM : Z.of_N (choiceDA 255 (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).2).1 = u8_val (D27.L5.u5_vsA c4 4) P3 mod 255),
    forall (Q144 : rw_cells psegs m3 (ac_s1 F + 144) [C8 w144]),
    forall (Q152 : rw_cells psegs m3 (ac_s1 F + 152) [C8 w152]),
    forall (Q160 : rw_cells psegs m3 (ac_s1 F + 160) [C8 w160]),
    forall (Q168 : rw_cells psegs m3 (ac_s1 F + 168) [C8 w168]),
    forall (Q232 : rw_cells psegs m3 (ac_s1 F + 232) [C8 w232]),
    forall (Q360 : rw_cells psegs m3 (ac_s1 F + 360) [C8 w360]),
    forall (Q504 : rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (BR : 0 <= u8_val (flag_vmc c P) P < 256),
    forall (ML16 : ac_lo F + 16 <= ac_sp F),
    forall (MSB0 : 0 <= ac_s1 F),
    forall (MSBB : ac_s1 F + 536 <= 2 ^ 64),
    forall (MSPS : ac_sp F <= ac_s1 F),
    forall (MNR : 0 < zlength bs < 2 ^ 64),
    forall (MR144 : EX.rng RNG3 (ac_s1 F + 144) 32),
    forall (MR232 : EX.rng RNG3 (ac_s1 F + 232) 8),
    forall (MR360 : EX.rng RNG3 (ac_s1 F + 360) 8),
    forall (MR504 : EX.rng RNG3 (ac_s1 F + 504) 8),
    forall (m4 : mem),
    forall (y1 y12 y13 y14 y15 : word),
    forall (MU4 : munch (M27.W27mid (ac_s1 F) (V_A F) (ac_sp F)) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (MI4 : mem_inv psegs m4),
    forall (V4 : VAT psegs m4 (V_A F) (M27.L5.u5_vsA c4 5)),
    forall (PB4 : u8ro psegs m4 (mv_prog c4) P3),
    forall (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (SHB4 : shbase_ok psegs m4),
    forall (SZV4 : shz0 psegs m4 (V_A F) VSIZE),
    forall (SZP4 : shz psegs m4 (mv_prog c4) (mv_prog_len c4)),
    forall (D144 : rw_cells psegs m4 (ac_s1 F + 144) [C8 (wz (u8_val (M27.L5.u5_vsA c4 3) P3))]),
    forall (D152 : rw_cells psegs m4 (ac_s1 F + 152) [C8 (wz (u8_val (M27.L5.u5_vsA c4 2) P3))]),
    forall (D160 : rw_cells psegs m4 (ac_s1 F + 160) [C8 (wz (flag_val c P))]),
    forall (D168 : rw_cells psegs m4 (ac_s1 F + 168) [C8 (wz (1 + flag_val c P))]),
    let off : Z := (u8_val (L5.u5_vsA c4 0) P3 + 256 * u8_val (L5.u5_vsA c4 1) P3) mod zlength bs in
    forall (D232 : rw_cells psegs m4 (ac_s1 F + 232) [C8 (wz off)]),
    forall (D360 : rw_cells psegs m4 (ac_s1 F + 360) [C8 (wz (Z.of_N 27))]),
    forall (D504 : rw_cells psegs m4 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (MC4 : MemInvAc LIB hp AI glob_shzA F RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5)),
    forall (PSL4 : pslotsA F m4),
    forall (PS4 : L27.pscr27A F m4 j0 (wz (u8_val (M27.L5.u5_vsA c4 3) P3)) (wz (u8_val (M27.L5.u5_vsA c4 2) P3)) (wz (flag_val c P)) (wz (1 + flag_val c P)) (wz off) (wz (Z.of_N 27)) (wz (zlength bs)) j24),
    forall (PR34 : presFA AI F (winArmA F) m3 m4),
    forall (PRA4 : presFA AI F (winArmA F) m m4),
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) (L5.u5_dsA d3 5) (L5.u5_vsA c4 5)),
    forall (WF5 : vm_wf (L5.u5_dsA d3 5)),
    forall (K35 : AKitDefs.dkeepA d3 (L5.u5_dsA d3 5)),
    forall (MF35 : mf 0 d3 (L5.u5_dsA d3 5)),
    forall (DI35 : dinv d3 -> dinv (L5.u5_dsA d3 5)),
    forall (DI5 : dinv (L5.u5_dsA d3 5)),
    forall (MF05 : mf 1 d (L5.u5_dsA d3 5)),
    forall (AF05 : arm_frame d (L5.u5_dsA d3 5)),
    forall (MZ : u8_val (flag_vmc c P) P mod 3 = 1 \/ zlength bs <= AddrAU.dz_read_stage),
    forall (MEQ : (mode =? 1)%N = (u8_val (flag_vmc c P) P mod 3 =? 1)),
    forall (RO0 : 0 <= u8_val (L5.u5_vsA c4 0) P3 < 256),
    forall (RO1 : 0 <= u8_val (L5.u5_vsA c4 1) P3 < 256),
    let newn : Z := if u8_val (flag_vmc c P) P mod 3 =? 1 then if off =? 0 then 1 else off else zlength bs in
    forall (OFR : 0 <= off < zlength bs /\ off <= 65535),
    forall (NB1 : 1 <= newn <= zlength bs /\ newn <= AddrAU.dz_read_stage),
    forall (LZN : Z.of_nat (length (zfirstn newn bs)) = newn),
    forall (LZ6 : Z.of_nat (length (zfirstn newn bs)) <= AddrAU.dz_read_stage),
    forall (LZT : (N.of_nat (length (zfirstn newn bs)) + 0)%N = Z.to_N newn),
    forall (LA4 LBL4 : list ablk3),
    forall (errv4 : word),
    forall (MO4 : MemInvAo LIB hp AI glob_shzA F RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5) LA4 LBL4 errv4),
    forall (HP4 : AMalloc_iface.AHEAP AI (ac_L F) RNG3 (psa_m s3') (map to_ablock (ac_lb F ++ LA4 ++ LBL4) ++ ac_fk F) m4),
    forall (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (SZ4 : stk_shz0 psegs m4 (ac_sp F) ARM_STACK_A),
    forall (d6 : DS),
    forall (s6 : PStateA),
    forall (RNG6 : footprint),
    forall (FPLE6 : ITreeAU2.fp_le RNG3 RNG6),
    forall (z0 zz1 zz2 za0 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 : word),
    forall (m6 : mem),
    forall (ZC6 : zalloc_siteA_r2.zsite_commonA AI glob_shzA F s3' s6 (L5.u5_dsA d3 5) LA4 LBL4 (ac_sp F) m4 m6 errv4),
    forall (VH6 : zalloc_siteA_r2.AS.vhull_okA RNG6 m6 (zalloc_siteA_r2.AS.V_A F)),
    forall (ZR6 : exists (p : aptrA) (A : Z), d6 = zalloc_siteA_r2.ZA.zgrantA (L5.u5_dsA d3 5) p (16 + newn) /\ za0 = wz (A + 16) /\ ABase.ablock_range A (16 + newn) /\ zalloc_siteA_r2.DSt.d_live (L5.u5_dsA d3 5) + (16 + newn) <= 4194304 /\ zalloc_siteA_r2.VC.VAT psegs m6 (zalloc_siteA_r2.AS.V_A F) (zalloc_siteA_r2.VC.set_arena (L5.u5_vsA c4 5) A (zalloc_siteA_r2.VC.mv_live (L5.u5_vsA c4 5) + (16 + newn))) /\ zalloc_siteA_r2.VR.vm_rel hp (zalloc_siteA_r2.AS.ac_pay F) (zalloc_siteA_r2.AS.ac_cfg F) d6 (zalloc_siteA_r2.VC.set_arena (L5.u5_vsA c4 5) A (zalloc_siteA_r2.VC.mv_live (L5.u5_vsA c4 5) + (16 + newn))) /\ zalloc_siteA_r2.VR.vm_wf d6 /\ zalloc_siteA_r2.VR.arena_chain psegs m6 A (zalloc_siteA_r2.DSt.d_arena d6) ((p, A, 16 + newn) :: LA4) /\ zalloc_siteA_r2.AS.scratch_okA m6 d6 ((p, A, 16 + newn) :: LA4) /\ AMalloc_iface.AHEAP AI (zalloc_siteA_r2.AS.ac_L F) RNG6 (zalloc_siteA_r2.MA.psa_m s6) (zalloc_siteA_r2.MI.LBa F ((p, A, 16 + newn) :: LA4) LBL4) m6 /\ LIB m6 (L5.u5_dsA d3 5) (zalloc_siteA_r2.AS.pws (L5.u5_vsA c4 5)) LA4 LBL4 /\ rw_cells psegs m6 (A + 16) [CB (Z.to_nat newn) (repeat (Z_to_bv 8 0) (Z.to_nat newn))] /\ ExecF.rng RNG6 A (16 + newn) /\ ExecF.rng RNG6 (AsanEmbed.shad A) (AsanEmbed.shlen (16 + newn + 7))),
    forall (FK6 : AFpZone.fpk (ac_L F) RNG RNG6),
    forall (FP6 : fpA F RNG6),
    forall (MI6 : mem_inv psegs m6),
    forall (STA6 : stk psegs m6 (zalloc_siteA_r2.AS.ac_lo F) (zalloc_siteA_r2.AS.ac_sp F)),
    forall (ERR6 : rw_cells psegs m6 RERRNO_A [C4 errv4]),
    forall (AUX6 : rauxv_okA m6 (zalloc_siteA_r2.AS.ac_ab F)),
    forall (SOE6 : zalloc_siteA_r2.MA.psa_so s6 = zalloc_siteA_r2.MA.psa_so s3'),
    forall (AEF6 : zalloc_siteA_r2.VR.aef_cells psegs PAEF_BLOCK PAEF_EXT m6 (L5.u5_dsA d3 5)),
    forall (SO6 : stdout_file m6 (zalloc_siteA_r2.MA.psa_so s6)),
    forall (PAY6 : bytes_at psegs m6 (zalloc_siteA_r2.AS.ac_pay F) (to_bytes (zalloc_siteA_r2.DSt.d_prog (L5.u5_dsA d3 5)))),
    forall (CFG6 : bytes_at psegs m6 (zalloc_siteA_r2.AS.ac_cfg F) (to_bytes (zalloc_siteA_r2.DSt.d_cfg (L5.u5_dsA d3 5)))),
    forall (UP6 : zalloc_siteA_r2.AS.astdout_ptr_cells m6),
    forall (RT6 : RtCellsA.rt_cellsA m6),
    forall (SZ6 : stk_shz0 psegs m6 (zalloc_siteA_r2.AS.ac_sp F) zalloc_siteA_r2.AS.ARM_STACK_A),
    forall (SW6 : stk_shw psegs m6 (zalloc_siteA_r2.AS.ac_sp F) zalloc_siteA_r2.AS.ARM_STACK_A),
    forall (SZV6 : shz0 psegs m6 (zalloc_siteA_r2.AS.V_A F) zalloc_siteA_r2.AS.A_V_SIZE),
    forall (GS6 : glob_shzA m6),
    forall (FRK6 : forall (A0 : Z) (cs : list cell), rw_cells psegs m4 A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2 ^ 47 -> rw_cells psegs m6 A0 cs),
    forall (PR46 : zalloc_siteA_r2.AS.presFA AI F (zalloc_siteA_r2.AS.winVA F) m4 m6),
    forall (ZP6 : zalloc_siteA_r2.ZA.zpresA AI (zalloc_siteA_r2.MI.LBa F LA4 LBL4) (ac_sp F) (zalloc_siteA_r2.AS.V_A F) m4 m6),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + zlength (d_cfg (L5.u5_dsA d3 5)) <= ac_pay F),
    forall (IB34 : ac_pay F + zlength (d_prog (L5.u5_dsA d3 5)) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (PEN4m : PenvA.penvA_m m4),
    forall (PEN4r : PenvA.penvA_rng RNG3),
    forall (PEN6r : PenvA.penvA_rng RNG6),
    forall (PEN6mK : forall (L' : ABase.alayout) (RNG' : footprint) (st' : AsanCtrl.astate) (LB' : list ABase.ablock), AMalloc_iface.AHEAP AI L' RNG' st' LB' m6 -> PenvA.penvA_m m6),
    forall (PSL6 : pslotsA F m6),
    forall (PS6 : L27.pscr27A F m6 j0 (wz (u8_val (M27.L5.u5_vsA c4 3) P3)) (wz (u8_val (M27.L5.u5_vsA c4 2) P3)) (wz (flag_val c P)) (wz (1 + flag_val c P)) (wz off) (wz (Z.of_N 27)) (wz (zlength bs)) j24),
    forall (PRA6 : presFA AI F (winArmA F) m m6),
    ImplA.implMDA RNG6 (ret (if (true, d6).1 then Some (map byte_of (zfirstn newn bs) ++ repeatN 0 0) else None) (true, d6).2) s6 (fun (r : option (list Z) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => ImplA.implMDA RNG' (match r.1 with | Some copy => ' (copy', lenr) <- (if (mode =? 0)%N then ret (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) (1 + u8_val (D27.L5.u5_vsA c4 4) P3 mod 255)), 0) else if (mode =? 2)%N then fb <- dsl_fill (Z.to_N (if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs));; ret (firstn (Z.to_nat off) copy ++ fb ++ skipn (Z.to_nat (off + (if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs))) copy, if newn - off <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then newn - off else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs) else ret (copy, 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs));; znote psa_so set_so_psa (DslBytes.s "mutate kind=" ++ (if kf then DslBytes.s "zbuf" else DslBytes.s "raw") ++ DslBytes.s " mode=" ++ udecN mode ++ DslBytes.s " src=" ++ udecZ (zlength bs) ++ DslBytes.s " off=" ++ udecZ off ++ DslBytes.s " len=" ++ udecZ (if (mode =? 2)%N then lenr else 0) ++ DslBytes.s " mask=" ++ hex2 (1 + u8_val (D27.L5.u5_vsA c4 4) P3 mod 255) ++ nl);;; zreport psa_so set_so_psa (DslBytes.s "  out") 0 copy';;; dsl_hput Lz (z_killD zkill_def zkill_inf) (1 + flag_val c P) (Some (obj_of_kind (1 + flag_val c P) copy')) newn;;; ret DSL_OK | None => ret DSL_SKIP end r.2) s' (fun (p : Z * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG'0 (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG'0 /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p.1 p.2) s'0 RNG'0 ms'') ms'0) ms') (MS (mkR (wz M27.W27.P27_RET_ZA) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) z0 zz1 zz2 s0 (wz (ac_s1 F)) za0 za1 za2 za3 za4 za5 za6 za7 (wz (zlength bs)) (wz pv) (wz 2) (wz newn) (wz (Z.of_N 27)) (wz (shadow_of (ac_fr F))) (wz (u8_val (flag_vmc c P) P mod 3)) (wz (u8_val (M27.L5.u5_vsA c4 4) P3)) (wz (V_A F)) (wz (V_A F + 576)) zz3 zz4 zz5 zz6) FR3 (wz W27.P27_RET_ZA) fc3 None m6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO P PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 kf KFV mode MDV d2 c3 REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 W1 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 bs OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1 PD3 PLP3 P3 V3 PB3 MI3' PRE3 FOK3 STK3 LO3 ATL3 VLO3 PLO3 PLEN3 SHB3 SZV3 SZP3 AMV3 AMP3 IHV3 RST3 RIM3 RV3 RVS3 RP3 RPS3 E5 EO EL EM Q144 Q152 Q160 Q168 Q232 Q360 Q504 BR ML16 MSB0 MSBB MSPS MNR MR144 MR232 MR360 MR504 m4 y1 y12 y13 y14 y15 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4 D144 D152 D160 D168 off D232 D360 D504 MC4 PSL4 PS4 PR34 PRA4 REL5 WF5 K35 MF35 DI35 DI5 MF05 AF05 MZ MEQ RO0 RO1 newn OFR NB1 LZN LZ6 LZT LA4 LBL4 errv4 MO4 HP4 STK4 SZ4 d6 s6 RNG6 FPLE6 z0 zz1 zz2 za0 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 m6 ZC6 VH6 ZR6 FK6 FP6 MI6 STA6 ERR6 AUX6 SOE6 AEF6 SO6 PAY6 CFG6 UP6 RT6 SZ6 SW6 SZV6 GS6 FRK6 PR46 ZP6 IB14 IB24 IB34 PEN4m PEN4r PEN6r PEN6mK PSL6 PS6 PRA6.
        destruct ZR6 as (p & A & -> & -> & BR6 & LIVE6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & LR6 & BLK6 & RA6 & RSA6).
        set (tb6 := 16 + newn) in *.
        set (c6 := set_arena (L5.u5_vsA c4 5) A (mv_live (L5.u5_vsA c4 5) + tb6)) in *.
        set (d6 := A_zallocA.zgrantA (L5.u5_dsA d3 5) p tb6) in *.
        pose proof (A_sitesA.zgrantA_fields (L5.u5_dsA d3 5) p tb6) as (EA6 & EH6 & ET6 & EB6 & EP6 & EC6 & EL6).
        fold d6 in EA6, EH6, ET6, EB6, EP6, EC6, EL6.
        assert (LRG6 : LIB m6 d6 (pws c6) ((p, A, tb6) :: LA4) LBL4)
          by exact (LR_ARENA m6 d6 (pws c6) LA4 LBL4 (L5.u5_dsA d3 5) p A tb6 EA6 EH6 ET6 EB6 LR6).
        assert (MO6 : MemInvAo LIB hp AI glob_shzA F RNG6 d6 s6 m6 c6 ((p, A, tb6) :: LA4) LBL4 errv4).
        { split; [exact V6|]. split; [exact REL6|]. split; [exact WF6|]. split; [exact CH6|]. split; [exact SCR6|].
          split; [exact HP6|]. split; [exact LRG6|]. split; [exact (aef_cells_zgrantA27 _ _ _ _ AEF6)|]. split; [exact SO6|].
          split; [exact PAY6|]. split; [exact CFG6|]. split; [exact IB14|]. split; [exact IB24|]. split; [exact IB34|].
          split; [exact ERR6|]. split; [exact UP6|]. split; [exact MI6|]. split; [exact STA6|]. split; [exact AUX6|].
          split; [exact RT6|]. split; [exact SZ6|]. split; [exact SW6|]. split; [exact SZV6|]. split; [exact GS6|].
          split; [exact VH6|]. split; [exact (PEN6mK _ _ _ _ HP6)| exact PEN6r]. }
        assert (DI6 : dinv d6) by (apply A_sitesA.zgrantA_dinv; [exact DI5| clear - NB1; unfold tb6; lia| exact LIVE6]).
        assert (MF06 : mf 1 d d6).
        { replace 1 with (1 + 0) by reflexivity. eapply mf_trans; [exact MF05| apply mf_zgrant27A| lia| lia].
          exact (mf_pcfe _ _ _ MF05). }
        assert (HB6 : In (to_ablock (p, A, tb6)) (LBa F ((p, A, tb6) :: LA4) LBL4))
          by (apply A_minvA.In_LBa_l; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP6 HB6)
          as (AB0 & AB1 & AB2).
        unfold to_ablock in AB0, AB1, AB2.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size fst snd] in AB0, AB1, AB2.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AB0.
        pose proof K35 as (_ & _ & _ & KH35 & _).
        assert (NE5 : nthN slot (d_h (L5.u5_dsA d3 5)) h_empty = e) by (rewrite KH35; exact NE).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_bytesA _ _ LL m6 (L5.u5_dsA d3 5) (pws (L5.u5_vsA c4 5)) LA4 LBL4
                    slot o bs LR6 SL ltac:(rewrite NE5; exact HPE) OB) as (_ & BAT6 & (pb6 & Ab6 & tbs & INA6 & PSA6 & TBB6)).
        rewrite (L5.u5_pwsA c4 5), PSV in BAT6, PSA6.
        assert (HBS : In (to_ablock (pb6, Ab6, tbs)) (LBa F ((p, A, tb6) :: LA4) LBL4))
          by (apply A_minvA.In_LBa_l; apply in_or_app; right; apply in_or_app; left; right; exact (A_minvA.In_lib_arenaA _ _ INA6)).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP6 HBS)
          as (BS0 & BS1 & BS2).
        unfold to_ablock in BS0, BS1, BS2.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size fst snd] in BS0, BS1, BS2.
        pose proof (head_apartA _ _ _ F LA4 LBL4 m6 (p, A, tb6) (pb6, Ab6, tbs) HP6 (A_minvA.In_lib_arenaA _ _ INA6)) as APART.
        unfold ab3_addr, ab3_size in APART. cbn [fst snd] in APART.
        destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ pb6 Ab6 tbs pv newn HP6 HBS ltac:(clear - PSA6; lia)
                    ltac:(clear - PSA6 TBB6 NB1; lia) ltac:(clear - NB1; lia)) as (SHP & AWP & RP & WSP).
        destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ p A tb6 (A + 16) newn HP6 HB6 ltac:(clear; lia)
                    ltac:(clear; unfold tb6; lia) ltac:(clear - NB1; lia)) as (SHQ & AWQ & RQ & WSQ).
        cbv beta. cbn [fst snd].
        apply implMDA_retD'. apply EX.evtF_done. cbv beta. cbn [fst snd]. cbv iota.
        apply A_zallocA.implMDA_prefix.
        eapply (W27.au27_zr FR3 fc3 _ RNG6 m6 (A + 16) newn); [clear - AB0 AB1 AB2 AH; lia| clear - NB1; lia| intros X; exfalso; clear - AB0 X; lia| intros _].
        assert (BSP : bv_unsigned (wz (ac_sp F)) = ac_sp F)
          by (change (wz (ac_sp F)) with (Mem.wa (ac_sp F)); apply Mem.wa_unsigned; clear - AB47 AAB S1SP ALO ALS AL; unfold ARM_STACK_A in *; lia).
        pose proof (Mem.bytes_at_rdn psegs m6 pv (to_bytes bs) 0 (Z.to_nat newn) BAT6
                      ltac:(unfold to_bytes; rewrite length_map; clear - NB1; unfold zlength in *; lia)) as RD.
        cbn [skipn] in RD. rewrite Z.add_0_r in RD.
        pose proof (A_zallocA.cells_mapped m6 (A + 16) _ BLK6 ltac:(clear - AB0; lia)) as MAPQ.
        cbn [cells_size csize] in MAPQ. rewrite Nat.add_0_r, Z2Nat.id in MAPQ by (clear - NB1; lia).
        assert (SZW : stk_shz0 psegs m6 (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK).
        { unfold stk_shz0 in SZ6 |- *.
          eapply (ShadowKitA.shz0_sub psegs m6 (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SZ6];
            clear - ALS ALO AL AB47 AAB S1SP; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *; lia. }
        pose proof (A_zallocA.stk_mapped m6 (ac_lo F) (ac_sp F) (ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK)
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK STA6
                      ltac:(clear - ALO AL; lia) ltac:(clear - ALS ALO AL; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *; lia)
                      ltac:(clear; lia)) as MAPS.
        pose proof FP6 as (FSTK6 & _ & FIMG6 & _).
        eapply EX.evtF_cut.
        { eapply (AMC RNG6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR3 fc3 m6 (A + 16) pv (Z.to_nat newn)
                    (firstn (Z.to_nat newn) (to_bytes bs))); rewrite ?BSP, ?Z2Nat.id by (clear - NB1; lia).
          - exact RD.
          - clear - AB0. lia.
          - clear - AB0 AB2 AH NB1. unfold tb6 in *. lia.
          - clear - PV. lia.
          - clear - PSA6 TBB6 NB1 BS2 AH. unfold zlength in *. lia.
          - clear - APART PSA6 TBB6 NB1. unfold tb6 in *. lia.
          - exact MAPQ.
          - intros _. split; [exact SHP|]. split; [exact SHQ|]. split; [exact AWP| exact AWQ].
          - exact RT6.
          - exact MI6.
          - clear - ALS ALO AL. unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO in *. lia.
          - clear - AB47 AAB S1SP. lia.
          - exact SZW.
          - exact MAPS.
          - clear - AB2 ALO ALS AL. unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. lia.
          - clear - BS2 PSA6 TBB6 NB1 ALO ALS AL.
            unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, zlength in *. lia.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - exact FIMG6.
          - eapply EX.rng_sub; [exact FSTK6| |]; clear - ALS ALO AL SLT S1SP; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *; lia.
          - exact RP.
          - exact RQ.
          - intros _. exact (conj WSP WSQ). }
        intros ms7 PO7.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memcpyF_post in PO7.
        destruct PO7 as (q0 & q1 & q2 & qa1 & qa2 & qa3 & qa4 & qa5 & qa6 & qa7 & q3 & q4 & q5 & q6 & m7 & -> & AG7 & SZ7 & GR7 & MI7).
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W27.P27_RET_MC) by (unfold W27.P27_RET_MC; cbn; lia).
        rewrite BSP in AG7, SZ7.
        set (bsc := firstn (Z.to_nat newn) (to_bytes bs)) in *.
        assert (LTB : length bsc = Z.to_nat newn).
        { unfold bsc. rewrite length_firstn. unfold to_bytes. rewrite length_map. clear - NB1. unfold zlength in *. lia. }
        assert (WB7 : forall x : word, ~ (A + 16 <= bv_unsigned x < A + 16 + newn) ->
                  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges
                      (stk_out (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK)
                      (bv_unsigned x) -> m7 x = m6 x).
        { intros x H1 H2. rewrite (AG7 x H2).
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.wbytes_inside;
            [clear - AB0; lia| rewrite LTB, Z2Nat.id by (clear - NB1; lia); clear - AB0 AB2 AH NB1; unfold tb6 in *; lia
            | rewrite LTB, Z2Nat.id by (clear - NB1; lia); exact H1]. }
        assert (OUTS : forall a, ~ (ac_sp F - 4096 <= a < ac_sp F) ->
                  ~ (shadow_of (ac_sp F - 4096) <= a < shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096)) ->
                  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges
                      (stk_out (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK) a).
        { intros a H1 H2. unfold stk_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]. intros [HH|[HH|[]]]; lia. }
        pose proof SZW as SZW6u. pose proof SZ7 as SZ7u.
        unfold stk_shz0, shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in SZW6u, SZ7u.
        assert (SHL7 : AddrAU.img_hi <= shadow_of (ac_sp F - 4096)).
        { clear - ALS ALO AL. unfold ARM_STACK_A in *. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia.
          change (2 ^ 3) with 8. vm_compute AddrAU.img_hi. Z.div_mod_to_equations. lia. }
        assert (E67 : forall a, 0 <= a < 2^64 -> ~ (A + 16 <= a < A + 16 + newn) -> ~ (ac_sp F - 4096 <= a < ac_sp F) ->
                  m7 (Mem.wa a) = m6 (Mem.wa a)).
        { intros a Ha NQ NS.
          destruct (Z_lt_le_dec a (shadow_of (ac_sp F - 4096))) as [L2|L2];
            [| destruct (Z_lt_le_dec a (shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096))) as [L3|L3]].
          - apply WB7; rewrite Mem.wa_unsigned by (first [clear - Ha; lia| lia]);
              [exact NQ| apply OUTS; [first [clear - NS; lia| lia]| first [clear - L2; lia| lia]]].
          - eapply A_zallocA.zero_window_eq;
              [exact SZW6u| exact SZ7u| first [clear - Ha L2 L3; lia| lia]| exact SHL7| first [clear - Ha L2 L3; lia| lia]].
          - apply WB7; rewrite Mem.wa_unsigned by (first [clear - Ha; lia| lia]);
              [exact NQ| apply OUTS; [first [clear - NS; lia| lia]| first [clear - L3; lia| lia]]]. }
    exact (mut27_grantBA F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 KFV MDV REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 bs OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1 PD3 PLP3 V3 PB3 MI3' PRE3 FOK3 STK3 LO3 ATL3 VLO3 PLO3 PLEN3 SHB3 SZV3 SZP3 AMV3 AMP3 IHV3 RST3 RIM3 RV3 RVS3 RP3 RPS3 E5 EO EL EM Q144 Q152 Q160 Q168 Q232 Q360 Q504 BR ML16 MSB0 MSBB MSPS MNR MR144 MR232 MR360 MR504 m4 y1 y12 y13 y14 y15 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4 D144 D152 D160 D168 D232 D360 D504 MC4 PSL4 PS4 PR34 PRA4 REL5 WF5 K35 MF35 DI35 DI5 MF05 AF05 MZ MEQ RO0 RO1 OFR NB1 LZN LZ6 LZT LA4 LBL4 errv4 MO4 HP4 STK4 SZ4 s6 RNG6 FPLE6 z0 zz1 zz2 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 m6 ZC6 VH6 p A BR6 LIVE6 V6 REL6 WF6 CH6 SCR6 HP6 LR6 BLK6 RA6 RSA6 FK6 FP6 MI6 STA6 ERR6 AUX6 SOE6 AEF6 SO6 PAY6 CFG6 UP6 RT6 SZ6 SW6 SZV6 GS6 FRK6 PR46 ZP6 IB14 IB24 IB34 PEN4m PEN4r PEN6r PEN6mK PSL6 PS6 PRA6 EA6 EH6 ET6 EB6 EP6 EC6 EL6 LRG6 MO6 DI6 MF06 HB6 AB0 AB1 AB2 KH35 NE5 BAT6 pb6 Ab6 tbs INA6 PSA6 TBB6 HBS BS0 BS1 BS2 APART SHP AWP RP WSP SHQ AWQ RQ WSQ BSP RD MAPQ SZW MAPS FSTK6 FIMG6 q0 q1 q2 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 m7 AG7 SZ7 GR7 MI7 LTB WB7 OUTS SZW6u SZ7u SHL7 E67).
  Qed.
  Lemma mut27_zaA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (SLT : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (FP : fpA F RNG),
    forall (c : vmc),
    forall (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (RV : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (FRM : frm0 fc),
    forall (ASITE : actx_siteA F),
    forall (MC0 : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (V : VAT psegs m (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (psa_so s)),
    let P : list byte := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegs m (ac_pay F) P),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (SPC : astdout_ptr_cells m),
    forall (MI : mem_inv psegs m),
    forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m),
    forall (VH : vhull_okA RNG m (V_A F)),
    forall (PEN : PenvA.penvA RNG m),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    let kf : bool := (flagD d).1 in
    forall (KFV : Z.b2z kf = flag_val c P),
    let mode : N := (choiceDA 3 (flagD d).2).1 in
    forall (MDV : Z.of_N mode = u8_val (flag_vmc c P) P mod 3),
    let d2 : DS := (choiceDA 3 (flagD d).2).2 in
    let c3 : vmc := set_pc (flag_vmc c P) (u8_pc (flag_vmc c P)) in
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c3),
    forall (WF2 : vm_wf d2),
    forall (K02 : AKitDefs.dkeepA d d2),
    forall (MF02 : mf 0 d d2),
    forall (DI2 : dinv d2),
    forall (FB : flag_val c P = 0 \/ flag_val c P = 1),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : forall b : ABase.ablock, In b (ac_fk F) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (VFK : exists c : Z, In {| ArmTopKitA.AB.ab_kind := ABase.ABFake c; ArmTopKitA.AB.ab_addr := ac_fr F; ArmTopKitA.AB.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ2 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (AMVa : amem_rng (V_A F) A_V_SIZE),
    forall (VIMa : 6533120 <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF2 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (ATR : atraces_okA (ac_L F)),
    forall (TOP47 : ABase.al_top (ac_L F) <= 2 ^ 47),
    forall (SLT47 : ac_s1 F + 536 <= 2 ^ 47),
    forall (V0 : VAT psegs m (V_A F) c),
    forall (PB0 : u8ro psegs m (mv_prog c) P),
    forall (MI0 : mem_inv psegs m),
    forall (PRE0 : u8_pre (V_A F) c P),
    forall (FOK0 : flag_ok c),
    forall (STK0 : stk psegs m (ac_lo F) (ac_sp F)),
    forall (LO4096 : ac_lo F + 4096 <= ac_sp F),
    forall (ATL : ATOP <= ac_lo F),
    forall (VLO : V_A F + VSIZE <= ac_lo F),
    forall (PLO : mv_prog c + mv_prog_len c <= ac_lo F),
    forall (PLEN : 0 < mv_prog_len c),
    forall (SHB0 : shbase_ok psegs m),
    forall (SZV0 : shz0 psegs m (V_A F) VSIZE),
    forall (SZP0 : shz psegs m (mv_prog c) (mv_prog_len c)),
    forall (AMV : amem_rng (V_A F) VSIZE),
    forall (AMP : amem_rng (mv_prog c) (mv_prog_len c)),
    forall (IHV : 6533120 <= V_A F),
    forall (RST : ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)),
    forall (RIM : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (RV1 : ExecF.rng RNG (V_A F) VSIZE),
    forall (RVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))),
    forall (RP1 : ExecF.rng RNG (mv_prog c) (mv_prog_len c)),
    forall (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (FIMGS : ExecF.rng RNG (shadow_of AddrAU.dz_read_stage) (shadow_of 6533120 - shadow_of AddrAU.dz_read_stage)),
    forall (FAKR : AFake_iface.afake_rng (ac_L F) RNG),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (j0 : list byte),
    forall (w144 w152 w160 w168 w232 w360 w504 : word),
    forall (j24 : list byte),
    forall (PS0 : L27.pscr27A F m j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (C504 : rw_cells psegs m (ac_s1 F + 504) [C8 w504]),
    forall (m1 m2 : mem),
    forall (z5 z13 z14 z15 z16 z17 : word),
    let W1 : list (Z * Z) := [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)] in
    forall (MU1 : munch W1 m m1),
    forall (WM1 : wmono psegs m m1),
    forall (MI1 : mem_inv psegs m1),
    forall (V1 : VAT psegs m1 (V_A F) c3),
    forall (PB1 : u8ro psegs m1 (mv_prog c) P),
    forall (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (SHB1 : shbase_ok psegs m1),
    forall (SZV1 : shz0 psegs m1 (V_A F) VSIZE),
    forall (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)),
    forall (MU2 : munch [(ac_s1 F + 504, ac_s1 F + 512)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (MI2 : mem_inv psegs m2),
    forall (C504' : rw_cells psegs m2 (ac_s1 F + 504) [C8 (wz 0)]),
    forall (HW1 : Forall (ArmTopKitA.VSw F) W1),
    forall (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m1 c3),
    forall (PR01 : presFA AI F (winVA F) m m1),
    forall (PS1 : L27.pscr27A F m1 j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (HW2 : Forall (L27.word_ivA F) [(ac_s1 F + 504, ac_s1 F + 512)]),
    forall (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m2 c3),
    forall (PS2 : L27.pscr27A F m2 j0 w144 w152 w160 w168 w232 w360 (wz 0) j24),
    forall (LA2 LBL2 : list ablk3),
    forall (errv2 : word),
    forall (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d2 s m2 c3 LA2 LBL2 errv2),
    forall (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SW2 : stk_shw psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SZ42 : shz0 psegs m2 (ac_s1 F + ASpFrame.A_SCR4) 32),
    forall (slot : N),
    forall (e : handle zobj),
    forall (d3 : DS),
    forall (s3' : PStateA),
    forall (RNG3 : footprint),
    forall (FPK3 : AFpZone.fpk (ac_L F) RNG RNG3),
    forall (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
    forall (FR3 : bvmap 5 word),
    forall (fc3 : bv 32),
    forall (m3 : mem),
    forall (c4 : vmc),
    forall (pv : Z),
    forall (FRM3 : frm0 fc3),
    forall (MC3 : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (bs : list Z),
    forall (OC3 : rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (SE3 : m3 (wa (shadow_of (ac_s1 F + 504))) = m2 (wa (shadow_of (ac_s1 F + 504)))),
    forall (SWV3 : wview psegs m2 (wa (shadow_of (ac_s1 F + 504))) <> None -> wview psegs m3 (wa (shadow_of (ac_s1 F + 504))) <> None),
    forall (PR23 : presFA AI F (A_hgetS.hgWinA F (ac_s1 F + 504)) m2 m3),
    forall (DI3 : dinv d3),
    forall (MF23 : A_ksiteS.mfA 1 d2 d3),
    forall (DH3 : d_h d3 = d_h d2),
    forall (PWS3 : pws c4 = pws c3),
    forall (AR3 : mv_arena c4 = mv_arena c3),
    forall (DA3 : d_arena d3 = d_arena d2),
    forall (PV : 0 < pv < 2 ^ 64),
    forall (SL : (slot < 16)%N),
    forall (NE : nthN slot (d_h d3) h_empty = e),
    forall (KE : h_kind e = 1 + flag_val c P),
    forall (PSV : nthN slot (pws c4) 0 = pv),
    forall (NR : 0 <= h_n e < 2 ^ 64),
    forall (VB : V_A F + A_V_SIZE <= ac_sp F),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (PSL1 : pslotsA F m1),
    forall (PSL2 : pslotsA F m2),
    forall (PSL3 : pslotsA F m3),
    forall (PS3 : L27.pscr27A F m3 j0 w144 w152 w160 w168 w232 w360 (wz (zlength bs)) j24),
    forall (FP3 : fpA F RNG3),
    forall (PRA3 : presFA AI F (winArmA F) m m3),
    forall (MF03 : mf 1 d d3),
    forall (AF03 : arm_frame d d3),
    forall (FSTK3 : ExecF.rng RNG3 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (MC3' : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (MO3 : MemInvAo LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4 LA3 LBL3 errv3),
    forall (MI3 : mem_inv psegs m3),
    forall (SKIP3 : forall x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 : word, x22 = wz (Z.of_N 27) -> x20 = wz 2 -> EX.evtF psegs RNG3 (fun ms' : machine_state => ImplA.implMDA RNG3 (retD DSL_SKIP d3) s3' (fun (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p.1 p.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz W27.P27_RET_HGET) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (u8_val (flag_vmc c P) P)) x22 (wz (shadow_of (ac_fr F))) x24 x25 (wz (V_A F)) (wz (V_A F + 576)) u3 u4 u5 u6) FR3 (wz W27.P27_SKIP) fc3 None m3 (seg_rom psegs))),
    forall (LL : LibRepA.lib_lawsA LIB LibRepA.hpA),
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c4),
    forall (WF3 : vm_wf d3),
    forall (LR3 : LIB m3 d3 (pws c4) LA3 LBL3),
    forall (IE : In e (d_h d3)),
    forall (o : zobj),
    forall (HPE : h_p e = Some o),
    forall (OB : o = ZO_raw bs \/ o = ZO_zbuf bs),
    forall (ZB : zobj_bytes o = bs),
    forall (HNE : h_n e = zlength bs),
    forall (BAT : bytes_at psegs m3 (nthN slot (pws c4) 0) (to_bytes bs)),
    forall (pb : aptrA),
    forall (Ab tb : Z),
    forall (INA : In (pb, Ab, tb) (lib_arenaA LA3)),
    forall (PSA : nthN slot (pws c4) 0 = Ab + 16),
    forall (TBB : 16 + zlength bs <= tb),
    forall (S1 : zlength bs <> 0),
    forall (PD3 : d_prog d3 = d_prog d),
    forall (PLP3 : 0 < Z.of_nat (length (d_prog d3))),
    let P3 : list byte := to_bytes (d_prog d3) in
    forall (V3 : VAT psegs m3 (V_A F) c4),
    forall (PB3 : u8ro psegs m3 (mv_prog c4) P3),
    forall (MI3' : mem_inv psegs m3),
    forall (PRE3 : u8_pre (V_A F) c4 P3),
    forall (FOK3 : flag_ok c4),
    forall (STK3 : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (LO3 : ac_lo F + 4096 <= ac_sp F),
    forall (ATL3 : ATOP <= ac_lo F),
    forall (VLO3 : V_A F + VSIZE <= ac_lo F),
    forall (PLO3 : mv_prog c4 + mv_prog_len c4 <= ac_lo F),
    forall (PLEN3 : 0 < mv_prog_len c4),
    forall (SHB3 : shbase_ok psegs m3),
    forall (SZV3 : shz0 psegs m3 (V_A F) VSIZE),
    forall (SZP3 : shz psegs m3 (mv_prog c4) (mv_prog_len c4)),
    forall (AMV3 : amem_rng (V_A F) VSIZE),
    forall (AMP3 : amem_rng (mv_prog c4) (mv_prog_len c4)),
    forall (IHV3 : 6533120 <= V_A F),
    forall (RST3 : ExecF.rng RNG3 (ac_lo F) (ac_sp F - ac_lo F)),
    forall (RIM3 : ExecF.rng RNG3 AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (RV3 : ExecF.rng RNG3 (V_A F) VSIZE),
    forall (RVS3 : ExecF.rng RNG3 (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))),
    forall (RP3 : ExecF.rng RNG3 (mv_prog c4) (mv_prog_len c4)),
    forall (RPS3 : ExecF.rng RNG3 (shadow_of (mv_prog c4)) (Z.of_nat (nshz (mv_prog c4) (mv_prog_len c4)))),
    forall (E5 : (choiceDA 255 (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).2).2 = D27.L5.u5_dsA d3 5),
    forall (EO : (ArmKitM1A.u16DA d3).1 = u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3),
    forall (EL : (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).1 = u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3),
    forall (EM : Z.of_N (choiceDA 255 (ArmKitM1A.u16DA (ArmKitM1A.u16DA d3).2).2).1 = u8_val (D27.L5.u5_vsA c4 4) P3 mod 255),
    forall (Q144 : rw_cells psegs m3 (ac_s1 F + 144) [C8 w144]),
    forall (Q152 : rw_cells psegs m3 (ac_s1 F + 152) [C8 w152]),
    forall (Q160 : rw_cells psegs m3 (ac_s1 F + 160) [C8 w160]),
    forall (Q168 : rw_cells psegs m3 (ac_s1 F + 168) [C8 w168]),
    forall (Q232 : rw_cells psegs m3 (ac_s1 F + 232) [C8 w232]),
    forall (Q360 : rw_cells psegs m3 (ac_s1 F + 360) [C8 w360]),
    forall (Q504 : rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (BR : 0 <= u8_val (flag_vmc c P) P < 256),
    forall (ML16 : ac_lo F + 16 <= ac_sp F),
    forall (MSB0 : 0 <= ac_s1 F),
    forall (MSBB : ac_s1 F + 536 <= 2 ^ 64),
    forall (MSPS : ac_sp F <= ac_s1 F),
    forall (MNR : 0 < zlength bs < 2 ^ 64),
    forall (MR144 : EX.rng RNG3 (ac_s1 F + 144) 32),
    forall (MR232 : EX.rng RNG3 (ac_s1 F + 232) 8),
    forall (MR360 : EX.rng RNG3 (ac_s1 F + 360) 8),
    forall (MR504 : EX.rng RNG3 (ac_s1 F + 504) 8),
    forall (m4 : mem),
    forall (y1 y12 y13 y14 y15 : word),
    forall (MU4 : munch (M27.W27mid (ac_s1 F) (V_A F) (ac_sp F)) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (MI4 : mem_inv psegs m4),
    forall (V4 : VAT psegs m4 (V_A F) (M27.L5.u5_vsA c4 5)),
    forall (PB4 : u8ro psegs m4 (mv_prog c4) P3),
    forall (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (SHB4 : shbase_ok psegs m4),
    forall (SZV4 : shz0 psegs m4 (V_A F) VSIZE),
    forall (SZP4 : shz psegs m4 (mv_prog c4) (mv_prog_len c4)),
    forall (D144 : rw_cells psegs m4 (ac_s1 F + 144) [C8 (wz (u8_val (M27.L5.u5_vsA c4 3) P3))]),
    forall (D152 : rw_cells psegs m4 (ac_s1 F + 152) [C8 (wz (u8_val (M27.L5.u5_vsA c4 2) P3))]),
    forall (D160 : rw_cells psegs m4 (ac_s1 F + 160) [C8 (wz (flag_val c P))]),
    forall (D168 : rw_cells psegs m4 (ac_s1 F + 168) [C8 (wz (1 + flag_val c P))]),
    forall (D232 : rw_cells psegs m4 (ac_s1 F + 232) [C8 (wz ((u8_val (M27.L5.u5_vsA c4 0) P3 + 256 * u8_val (M27.L5.u5_vsA c4 1) P3) mod zlength bs))]),
    forall (D360 : rw_cells psegs m4 (ac_s1 F + 360) [C8 (wz (Z.of_N 27))]),
    forall (D504 : rw_cells psegs m4 (ac_s1 F + 504) [C8 (wz (zlength bs))]),
    forall (MC4 : MemInvAc LIB hp AI glob_shzA F RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5)),
    forall (PSL4 : pslotsA F m4),
    forall (PS4 : L27.pscr27A F m4 j0 (wz (u8_val (M27.L5.u5_vsA c4 3) P3)) (wz (u8_val (M27.L5.u5_vsA c4 2) P3)) (wz (flag_val c P)) (wz (1 + flag_val c P)) (wz ((u8_val (M27.L5.u5_vsA c4 0) P3 + 256 * u8_val (M27.L5.u5_vsA c4 1) P3) mod zlength bs)) (wz (Z.of_N 27)) (wz (zlength bs)) j24),
    forall (PR34 : presFA AI F (winArmA F) m3 m4),
    forall (PRA4 : presFA AI F (winArmA F) m m4),
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) (L5.u5_dsA d3 5) (L5.u5_vsA c4 5)),
    forall (WF5 : vm_wf (L5.u5_dsA d3 5)),
    forall (K35 : AKitDefs.dkeepA d3 (L5.u5_dsA d3 5)),
    forall (MF35 : mf 0 d3 (L5.u5_dsA d3 5)),
    forall (DI35 : dinv d3 -> dinv (L5.u5_dsA d3 5)),
    forall (DI5 : dinv (L5.u5_dsA d3 5)),
    forall (MF05 : mf 1 d (L5.u5_dsA d3 5)),
    forall (AF05 : arm_frame d (L5.u5_dsA d3 5)),
    u8_val (flag_vmc c P) P mod 3 = 1 \/ zlength bs <= AddrAU.dz_read_stage -> ExecF.evtF psegs RNG3 (fun ms' : machine_state => ImplA.implMDA RNG3 ((c0 <- dsl_dup (amallocD RESV) Lz (zfirstn (if (mode =? 1)%N then if (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs =? 0 then 1 else (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs else zlength bs) bs) 0;; match c0 with | Some copy => ' (copy', lenr) <- (if (mode =? 0)%N then ret (set_nthN (Z.to_N ((u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs)) copy (Z.lxor (nthN (Z.to_N ((u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs)) copy 0) (1 + u8_val (D27.L5.u5_vsA c4 4) P3 mod 255)), 0) else if (mode =? 2)%N then fb <- dsl_fill (Z.to_N (if (if (mode =? 1)%N then if (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs =? 0 then 1 else (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs else zlength bs) - (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then (if (mode =? 1)%N then if (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs =? 0 then 1 else (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs else zlength bs) - (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs));; ret (firstn (Z.to_nat ((u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs)) copy ++ fb ++ skipn (Z.to_nat ((u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs + (if (if (mode =? 1)%N then if (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs =? 0 then 1 else (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs else zlength bs) - (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then (if (mode =? 1)%N then if (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs =? 0 then 1 else (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs else zlength bs) - (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs))) copy, if (if (mode =? 1)%N then if (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs =? 0 then 1 else (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs else zlength bs) - (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs <? 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs then (if (mode =? 1)%N then if (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs =? 0 then 1 else (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs else zlength bs) - (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs else 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs) else ret (copy, 1 + (u8_val (D27.L5.u5_vsA c4 2) P3 + 256 * u8_val (D27.L5.u5_vsA c4 3) P3) mod zlength bs));; znote psa_so set_so_psa (DslBytes.s "mutate kind=" ++ (if kf then DslBytes.s "zbuf" else DslBytes.s "raw") ++ DslBytes.s " mode=" ++ udecN mode ++ DslBytes.s " src=" ++ udecZ (zlength bs) ++ DslBytes.s " off=" ++ udecZ ((u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs) ++ DslBytes.s " len=" ++ udecZ (if (mode =? 2)%N then lenr else 0) ++ DslBytes.s " mask=" ++ hex2 (1 + u8_val (D27.L5.u5_vsA c4 4) P3 mod 255) ++ nl);;; zreport psa_so set_so_psa (DslBytes.s "  out") 0 copy';;; dsl_hput Lz (z_killD zkill_def zkill_inf) (1 + flag_val c P) (Some (obj_of_kind (1 + flag_val c P) copy')) (if (mode =? 1)%N then if (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs =? 0 then 1 else (u8_val (D27.L5.u5_vsA c4 0) P3 + 256 * u8_val (D27.L5.u5_vsA c4 1) P3) mod zlength bs else zlength bs);;; ret DSL_OK | None => ret DSL_SKIP end) (D27.L5.u5_dsA d3 5)) s3' (fun (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p.1 p.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz M27.W27.P27_RET_ZA) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 (wz (ac_s1 F)) (wz (V_A F)) (wz (if u8_val (flag_vmc c P) P mod 3 =? 1 then if (u8_val (M27.L5.u5_vsA c4 0) P3 + 256 * u8_val (M27.L5.u5_vsA c4 1) P3) mod zlength bs =? 0 then 1 else (u8_val (M27.L5.u5_vsA c4 0) P3 + 256 * u8_val (M27.L5.u5_vsA c4 1) P3) mod zlength bs else zlength bs)) y12 y13 y14 y15 b6 b7 (wz (zlength bs)) (wz pv) (wz 2) (wz (if u8_val (flag_vmc c P) P mod 3 =? 1 then if (u8_val (M27.L5.u5_vsA c4 0) P3 + 256 * u8_val (M27.L5.u5_vsA c4 1) P3) mod zlength bs =? 0 then 1 else (u8_val (M27.L5.u5_vsA c4 0) P3 + 256 * u8_val (M27.L5.u5_vsA c4 1) P3) mod zlength bs else zlength bs)) (wz (Z.of_N 27)) (wz (shadow_of (ac_fr F))) (wz (u8_val (flag_vmc c P) P mod 3)) (wz (u8_val (M27.L5.u5_vsA c4 4) P3)) (wz (V_A F)) (wz (V_A F + 576)) u3 u4 u5 u6) FR3 (wz AddrAU.f_dsl_zalloc) fc3 None m4 (seg_rom psegs)).
  Proof.
    intros F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO P PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 kf KFV mode MDV d2 c3 REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 W1 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 bs OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1 PD3 PLP3 P3 V3 PB3 MI3' PRE3 FOK3 STK3 LO3 ATL3 VLO3 PLO3 PLEN3 SHB3 SZV3 SZP3 AMV3 AMP3 IHV3 RST3 RIM3 RV3 RVS3 RP3 RPS3 E5 EO EL EM Q144 Q152 Q160 Q168 Q232 Q360 Q504 BR ML16 MSB0 MSBB MSPS MNR MR144 MR232 MR360 MR504 m4 y1 y12 y13 y14 y15 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4 D144 D152 D160 D168 D232 D360 D504 MC4 PSL4 PS4 PR34 PRA4 REL5 WF5 K35 MF35 DI35 DI5 MF05 AF05.
        intros MZ.
        assert (MEQ : (mode =? 1)%N = (u8_val (flag_vmc c P) P mod 3 =? 1)).
        { rewrite <- MDV. destruct (N.eqb_spec mode 1) as [->|NE1]; [reflexivity|].
          symmetry. apply Z.eqb_neq. intros X. apply NE1. clear - X. lia. }
        rewrite MEQ.
        pose proof (u8_val_range (L5.u5_vsA c4 0) P3) as RO0. pose proof (u8_val_range (L5.u5_vsA c4 1) P3) as RO1.
        set (off := (u8_val (L5.u5_vsA c4 0) P3 + 256 * u8_val (L5.u5_vsA c4 1) P3) mod zlength bs) in *.
        set (newn := if u8_val (flag_vmc c P) P mod 3 =? 1 then (if off =? 0 then 1 else off) else zlength bs) in *.
        assert (OFR : 0 <= off < zlength bs /\ off <= 65535).
        { unfold off. clear - RO0 RO1 MNR.
          pose proof (Z.mod_pos_bound (u8_val (L5.u5_vsA c4 0) P3 + 256 * u8_val (L5.u5_vsA c4 1) P3) (zlength bs) ltac:(lia)).
          pose proof (Z.mod_le (u8_val (L5.u5_vsA c4 0) P3 + 256 * u8_val (L5.u5_vsA c4 1) P3) (zlength bs) ltac:(lia) ltac:(lia)).
          lia. }
        assert (NB1 : 1 <= newn <= zlength bs /\ newn <= 65536).
        { unfold newn. clear - OFR MZ MNR. destruct (Z.eqb_spec (u8_val (flag_vmc c P) P mod 3) 1) as [M1|M1].
          - destruct (Z.eqb_spec off 0); lia.
          - destruct MZ as [MZ|MZ]; [contradiction| lia]. }
        apply EX.evtF_done. cbv beta.
        apply implMDA_bindD_cps.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup. cbv zeta. rewrite lengthN_natA.
        assert (LZN : Z.of_nat (length (zfirstn newn bs)) = newn)
          by (pose proof (zlength_zfirstnA bs newn ltac:(clear - NB1; lia)) as X; unfold zlength in X; exact X).
        assert (LZ6 : Z.of_nat (length (zfirstn newn bs)) <= 65536) by (clear - LZN NB1; lia).
        rewrite (dup_guard_falseA (length (zfirstn newn bs)) LZ6). cbv iota.
        assert (LZT : (N.of_nat (length (zfirstn newn bs)) + 0)%N = Z.to_N newn) by (clear - LZN; lia).
        rewrite LZT.
        apply implMDA_bindD_cps.
        destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5)) MC4)
          as (LA4 & LBL4 & errv4 & MO4).
        pose proof MO4 as (_ & _ & _ & _ & _ & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK4 & _ & _ & SZ4 & _).
        eapply IK.implMDA_mono.
        { eapply (ZSITE MSETF LR_FRAMEc LR_ARENA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS)
                    ACI_GOTSTD ACI_STDC
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS)
                    F RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5) LA4 LBL4 errv4 (ac_sp F) newn FR3 fc3).
          - exact ASITE.
          - exact FP3.
          - exact MO4.
          - exact RV.
          - exact STK4.
          - unfold A_zallocA.ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK, ARM_STACK_A in *. lia.
          - lia.
          - clear - A32. Z.div_mod_to_equations. lia.
          - unfold stk_shz0 in SZ4 |- *.
            eapply (ShadowKitA.shz0_sub psegs m4 (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SZ4];
              clear - ALS ALO AL AB47 AAB S1SP;
              unfold ARM_STACK_A, A_zallocA.ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in *; lia.
          - clear - NB1. lia. }
        cbv beta. intros [ok d6] s6 RNG6 ms6 [FPLE6 PO6].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zalloc_siteA_r2.zallocA_siteA_post in PO6.
        destruct PO6 as (z0 & zz1 & zz2 & za0 & za1 & za2 & za3 & za4 & za5 & za6 & za7 & zz3 & zz4 & zz5 & zz6 & m6 & -> & ZC6 & VH6 & ZR6).
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W27.P27_RET_ZA) by (unfold W27.P27_RET_ZA; cbn; lia).
        assert (FK6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG6)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK3|
              apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le; exact FPLE6]).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.fpA_monoA F RNG3 RNG6 FPLE6 FP3) as FP6.
        pose proof ZC6 as (MI6 & STA6 & ERR6 & AUX6 & SOE6 & AEF6 & SO6 & PAY6 & CFG6 & UP6 & RT6 & SZ6 & SW6 & SZV6 & GS6
                           & FRK6 & PR46 & ZP6).
        pose proof MO4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IB14 & IB24 & IB34 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                           & (PEN4m & PEN4r)).
        pose proof (A_minvA.penvA_rng_mono RNG3 RNG6 FPLE6 PEN4r) as PEN6r.
        assert (PEN6mK : forall L' RNG' st' LB', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L' RNG' st' LB' m6 ->
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m6).
        { intros L' RNG' st' LB' HP6x. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
          all: first [ exact ASITE | exact ZP6 | exact HP4 | exact HP6x | exact PEN4m
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS)
                     | exact ACI_GOTSTD | exact ACI_STDC
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS) ]. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m4 m6 S1SP SLT47 NWs PR46 PSL4)
          as PSL6.
        pose proof (L27.pscr27_keepA AI F m4 m6 _ _ _ _ _ _ _ _ _ AOK S1SP SLT47 PR46 PS4) as PS6.
        assert (PRA6 : presFA AI F (winArmA F) m m6).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PRA4|].
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PR46].
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
        destruct ok.
        2: {
          destruct ZR6 as (-> & -> & V6 & CH6 & SCR6 & HP6 & LR6).
          assert (MC6 : MemInvAc LIB hp AI glob_shzA F RNG6 (L5.u5_dsA d3 5) s6 m6 (L5.u5_vsA c4 5)).
          { apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG6 (L5.u5_dsA d3 5) s6 m6 (L5.u5_vsA c4 5))). exists LA4, LBL4, errv4.
            split; [exact V6|]. split; [exact REL5|]. split; [exact WF5|]. split; [exact CH6|]. split; [exact SCR6|].
            split; [exact HP6|]. split; [exact LR6|]. split; [exact AEF6|]. split; [exact SO6|].
            split; [exact PAY6|]. split; [exact CFG6|]. split; [exact IB14|]. split; [exact IB24|]. split; [exact IB34|].
            split; [exact ERR6|]. split; [exact UP6|]. split; [exact MI6|]. split; [exact STA6|]. split; [exact AUX6|].
            split; [exact RT6|]. split; [exact SZ6|]. split; [exact SW6|]. split; [exact SZV6|]. split; [exact GS6|].
            split; [exact VH6|]. split; [exact (PEN6mK _ _ _ _ HP6)| exact PEN6r]. }
          cbv beta. cbn [fst snd].
          apply implMDA_retD'. apply EX.evtF_done. cbv beta. cbn [fst snd]. cbv iota.
          apply A_zallocA.implMDA_prefix.
          eapply (W27.au27_zr FR3 fc3 _ RNG6 m6 0 newn); [lia| clear - NB1; lia| intros _ | intros X; exfalso; apply X; reflexivity].
          eapply EX.evtF_mono.
          { apply (mut27_skipA F RNG d m s0 RNG6 (L5.u5_dsA d3 5) s6 m6 (L5.u5_vsA c4 5) FR3 fc3); [exact FK6|].
            unfold AP.acct_preA.
            split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP6|].
            split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
            split; [exact MC6|]. split; [exact PSL6|]. split; [exact (L27.pscratch_of27A F m6 _ _ _ _ _ _ _ _ _ PS6)|].
            split; [exact PRA6|]. split; [exact DI5|]. split; [exact AF05| exact FRM3]. }
          intros ms' H'. exact H'. }
    exact (mut27_grantA F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 KFV MDV REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 bs OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1 PD3 PLP3 V3 PB3 MI3' PRE3 FOK3 STK3 LO3 ATL3 VLO3 PLO3 PLEN3 SHB3 SZV3 SZP3 AMV3 AMP3 IHV3 RST3 RIM3 RV3 RVS3 RP3 RPS3 E5 EO EL EM Q144 Q152 Q160 Q168 Q232 Q360 Q504 BR ML16 MSB0 MSBB MSPS MNR MR144 MR232 MR360 MR504 m4 y1 y12 y13 y14 y15 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4 D144 D152 D160 D168 D232 D360 D504 MC4 PSL4 PS4 PR34 PRA4 REL5 WF5 K35 MF35 DI35 DI5 MF05 AF05 MZ MEQ RO0 RO1 OFR NB1 LZN LZ6 LZT LA4 LBL4 errv4 MO4 HP4 STK4 SZ4 d6 s6 RNG6 FPLE6 z0 zz1 zz2 za0 za1 za2 za3 za4 za5 za6 za7 zz3 zz4 zz5 zz6 m6 ZC6 VH6 ZR6 FK6 FP6 MI6 STA6 ERR6 AUX6 SOE6 AEF6 SO6 PAY6 CFG6 UP6 RT6 SZ6 SW6 SZV6 GS6 FRK6 PR46 ZP6 IB14 IB24 IB34 PEN4m PEN4r PEN6r PEN6mK PSL6 PS6 PRA6).
  Qed.
  Lemma mut27_hitA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (SLT : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (FP : fpA F RNG),
    forall (c : vmc),
    forall (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (RV : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (FRM : frm0 fc),
    forall (ASITE : actx_siteA F),
    forall (MC0 : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (V : VAT psegs m (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (psa_so s)),
    let P : list byte := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegs m (ac_pay F) P),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (SPC : astdout_ptr_cells m),
    forall (MI : mem_inv psegs m),
    forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m),
    forall (VH : vhull_okA RNG m (V_A F)),
    forall (PEN : PenvA.penvA RNG m),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    let kf : bool := (flagD d).1 in
    forall (KFV : Z.b2z kf = flag_val c P),
    let mode : N := (choiceDA 3 (flagD d).2).1 in
    forall (MDV : Z.of_N mode = u8_val (flag_vmc c P) P mod 3),
    let d2 : DS := (choiceDA 3 (flagD d).2).2 in
    let c3 : vmc := set_pc (flag_vmc c P) (u8_pc (flag_vmc c P)) in
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c3),
    forall (WF2 : vm_wf d2),
    forall (K02 : AKitDefs.dkeepA d d2),
    forall (MF02 : mf 0 d d2),
    forall (DI2 : dinv d2),
    forall (FB : flag_val c P = 0 \/ flag_val c P = 1),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : forall b : ABase.ablock, In b (ac_fk F) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (VFK : exists c : Z, In {| ArmTopKitA.AB.ab_kind := ABase.ABFake c; ArmTopKitA.AB.ab_addr := ac_fr F; ArmTopKitA.AB.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ2 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (AMVa : amem_rng (V_A F) A_V_SIZE),
    forall (VIMa : 6533120 <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF2 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (ATR : atraces_okA (ac_L F)),
    forall (TOP47 : ABase.al_top (ac_L F) <= 2 ^ 47),
    forall (SLT47 : ac_s1 F + 536 <= 2 ^ 47),
    forall (V0 : VAT psegs m (V_A F) c),
    forall (PB0 : u8ro psegs m (mv_prog c) P),
    forall (MI0 : mem_inv psegs m),
    forall (PRE0 : u8_pre (V_A F) c P),
    forall (FOK0 : flag_ok c),
    forall (STK0 : stk psegs m (ac_lo F) (ac_sp F)),
    forall (LO4096 : ac_lo F + 4096 <= ac_sp F),
    forall (ATL : ATOP <= ac_lo F),
    forall (VLO : V_A F + VSIZE <= ac_lo F),
    forall (PLO : mv_prog c + mv_prog_len c <= ac_lo F),
    forall (PLEN : 0 < mv_prog_len c),
    forall (SHB0 : shbase_ok psegs m),
    forall (SZV0 : shz0 psegs m (V_A F) VSIZE),
    forall (SZP0 : shz psegs m (mv_prog c) (mv_prog_len c)),
    forall (AMV : amem_rng (V_A F) VSIZE),
    forall (AMP : amem_rng (mv_prog c) (mv_prog_len c)),
    forall (IHV : 6533120 <= V_A F),
    forall (RST : ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)),
    forall (RIM : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (RV1 : ExecF.rng RNG (V_A F) VSIZE),
    forall (RVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))),
    forall (RP1 : ExecF.rng RNG (mv_prog c) (mv_prog_len c)),
    forall (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG AddrAU.dz_read_stage (6533120 - AddrAU.dz_read_stage)),
    forall (FIMGS : ExecF.rng RNG (shadow_of AddrAU.dz_read_stage) (shadow_of 6533120 - shadow_of AddrAU.dz_read_stage)),
    forall (FAKR : AFake_iface.afake_rng (ac_L F) RNG),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (j0 : list byte),
    forall (w144 w152 w160 w168 w232 w360 w504 : word),
    forall (j24 : list byte),
    forall (PS0 : L27.pscr27A F m j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (C504 : rw_cells psegs m (ac_s1 F + 504) [C8 w504]),
    forall (m1 m2 : mem),
    forall (z5 z13 z14 z15 z16 z17 : word),
    let W1 : list (Z * Z) := [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)] in
    forall (MU1 : munch W1 m m1),
    forall (WM1 : wmono psegs m m1),
    forall (MI1 : mem_inv psegs m1),
    forall (V1 : VAT psegs m1 (V_A F) c3),
    forall (PB1 : u8ro psegs m1 (mv_prog c) P),
    forall (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (SHB1 : shbase_ok psegs m1),
    forall (SZV1 : shz0 psegs m1 (V_A F) VSIZE),
    forall (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)),
    forall (MU2 : munch [(ac_s1 F + 504, ac_s1 F + 512)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (MI2 : mem_inv psegs m2),
    forall (C504' : rw_cells psegs m2 (ac_s1 F + 504) [C8 (wz 0)]),
    forall (HW1 : Forall (ArmTopKitA.VSw F) W1),
    forall (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m1 c3),
    forall (PR01 : presFA AI F (winVA F) m m1),
    forall (PS1 : L27.pscr27A F m1 j0 w144 w152 w160 w168 w232 w360 w504 j24),
    forall (HW2 : Forall (L27.word_ivA F) [(ac_s1 F + 504, ac_s1 F + 512)]),
    forall (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m2 c3),
    forall (PS2 : L27.pscr27A F m2 j0 w144 w152 w160 w168 w232 w360 (wz 0) j24),
    forall (LA2 LBL2 : list ablk3),
    forall (errv2 : word),
    forall (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d2 s m2 c3 LA2 LBL2 errv2),
    forall (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SW2 : stk_shw psegs m2 (ac_sp F) ARM_STACK_A),
    forall (SZ42 : shz0 psegs m2 (ac_s1 F + ASpFrame.A_SCR4) 32),
    forall (slot : N),
    forall (e : handle zobj),
    forall (d3 : DS),
    forall (s3' : PStateA),
    forall (RNG3 : footprint),
    forall (FPK3 : AFpZone.fpk (ac_L F) RNG RNG3),
    forall (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
    forall (FR3 : bvmap 5 word),
    forall (fc3 : bv 32),
    forall (m3 : mem),
    forall (c4 : vmc),
    forall (pv : Z),
    forall (FRM3 : frm0 fc3),
    forall (MC3 : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (OC3 : rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz (h_n e))]),
    forall (SE3 : m3 (wa (shadow_of (ac_s1 F + 504))) = m2 (wa (shadow_of (ac_s1 F + 504)))),
    forall (SWV3 : wview psegs m2 (wa (shadow_of (ac_s1 F + 504))) <> None -> wview psegs m3 (wa (shadow_of (ac_s1 F + 504))) <> None),
    forall (PR23 : presFA AI F (A_hgetS.hgWinA F (ac_s1 F + 504)) m2 m3),
    forall (DI3 : dinv d3),
    forall (MF23 : A_ksiteS.mfA 1 d2 d3),
    forall (DH3 : d_h d3 = d_h d2),
    forall (PWS3 : pws c4 = pws c3),
    forall (AR3 : mv_arena c4 = mv_arena c3),
    forall (DA3 : d_arena d3 = d_arena d2),
    forall (PV : 0 < pv < 2 ^ 64),
    forall (SL : (slot < 16)%N),
    forall (NE : nthN slot (d_h d3) h_empty = e),
    forall (KE : h_kind e = 1 + flag_val c P),
    forall (PSV : nthN slot (pws c4) 0 = pv),
    forall (NR : 0 <= h_n e < 2 ^ 64),
    forall (VB : V_A F + A_V_SIZE <= ac_sp F),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (PSL1 : pslotsA F m1),
    forall (PSL2 : pslotsA F m2),
    forall (PSL3 : pslotsA F m3),
    forall (PS3 : L27.pscr27A F m3 j0 w144 w152 w160 w168 w232 w360 (wz (h_n e)) j24),
    forall (FP3 : fpA F RNG3),
    forall (PRA3 : presFA AI F (winArmA F) m m3),
    forall (MF03 : mf 1 d d3),
    forall (AF03 : arm_frame d d3),
    forall (FSTK3 : ExecF.rng RNG3 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (MC3' : MemInvAc LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (MO3 : MemInvAo LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4 LA3 LBL3 errv3),
    forall (MI3 : mem_inv psegs m3),
    forall (SKIP3 : forall x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 : word, x22 = wz (Z.of_N 27) -> x20 = wz 2 -> EX.evtF psegs RNG3 (fun ms' : machine_state => ImplA.implMDA RNG3 (retD DSL_SKIP d3) s3' (fun (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p.1 p.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz W27.P27_RET_HGET) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (u8_val (flag_vmc c P) P)) x22 (wz (shadow_of (ac_fr F))) x24 x25 (wz (V_A F)) (wz (V_A F + 576)) u3 u4 u5 u6) FR3 (wz W27.P27_SKIP) fc3 None m3 (seg_rom psegs))),
    forall (LL : LibRepA.lib_lawsA LIB LibRepA.hpA),
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c4),
    forall (WF3 : vm_wf d3),
    forall (LR3 : LIB m3 d3 (pws c4) LA3 LBL3),
    forall (IE : In e (d_h d3)),
    forall (o : zobj),
    forall (bs : list Z),
    forall (HPE : h_p e = Some o),
    forall (OB : o = ZO_raw bs \/ o = ZO_zbuf bs),
    forall (ZB : zobj_bytes o = bs),
    forall (HNE : h_n e = zlength bs),
    forall (BAT : bytes_at psegs m3 (nthN slot (pws c4) 0) (to_bytes bs)),
    forall (pb : aptrA),
    forall (Ab tb : Z),
    forall (INA : In (pb, Ab, tb) (lib_arenaA LA3)),
    forall (PSA : nthN slot (pws c4) 0 = Ab + 16),
    forall (TBB : 16 + zlength bs <= tb),
    forall (S1 : zlength bs <> 0),
    ExecF.evtF psegs RNG3 (fun ms' : machine_state => ImplA.implMDA RNG3 ((o16 <- dsl_u16;; l16 <- dsl_u16;; mk <- dsl_choice 255;; c0 <- dsl_dup (amallocD RESV) Lz (zfirstn (if (mode =? 1)%N then if o16 mod zlength bs =? 0 then 1 else o16 mod zlength bs else zlength bs) bs) 0;; match c0 with | Some copy => ' (copy', lenr) <- (if (mode =? 0)%N then ret (set_nthN (Z.to_N (o16 mod zlength bs)) copy (Z.lxor (nthN (Z.to_N (o16 mod zlength bs)) copy 0) (1 + Z.of_N mk)), 0) else if (mode =? 2)%N then fb <- dsl_fill (Z.to_N (if (if (mode =? 1)%N then if o16 mod zlength bs =? 0 then 1 else o16 mod zlength bs else zlength bs) - o16 mod zlength bs <? 1 + l16 mod zlength bs then (if (mode =? 1)%N then if o16 mod zlength bs =? 0 then 1 else o16 mod zlength bs else zlength bs) - o16 mod zlength bs else 1 + l16 mod zlength bs));; ret (firstn (Z.to_nat (o16 mod zlength bs)) copy ++ fb ++ skipn (Z.to_nat (o16 mod zlength bs + (if (if (mode =? 1)%N then if o16 mod zlength bs =? 0 then 1 else o16 mod zlength bs else zlength bs) - o16 mod zlength bs <? 1 + l16 mod zlength bs then (if (mode =? 1)%N then if o16 mod zlength bs =? 0 then 1 else o16 mod zlength bs else zlength bs) - o16 mod zlength bs else 1 + l16 mod zlength bs))) copy, if (if (mode =? 1)%N then if o16 mod zlength bs =? 0 then 1 else o16 mod zlength bs else zlength bs) - o16 mod zlength bs <? 1 + l16 mod zlength bs then (if (mode =? 1)%N then if o16 mod zlength bs =? 0 then 1 else o16 mod zlength bs else zlength bs) - o16 mod zlength bs else 1 + l16 mod zlength bs) else ret (copy, 1 + l16 mod zlength bs));; znote psa_so set_so_psa (DslBytes.s "mutate kind=" ++ (if kf then DslBytes.s "zbuf" else DslBytes.s "raw") ++ DslBytes.s " mode=" ++ udecN mode ++ DslBytes.s " src=" ++ udecZ (zlength bs) ++ DslBytes.s " off=" ++ udecZ (o16 mod zlength bs) ++ DslBytes.s " len=" ++ udecZ (if (mode =? 2)%N then lenr else 0) ++ DslBytes.s " mask=" ++ hex2 (1 + Z.of_N mk) ++ nl);;; zreport psa_so set_so_psa (DslBytes.s "  out") 0 copy';;; dsl_hput Lz (z_killD zkill_def zkill_inf) (1 + flag_val c P) (Some (obj_of_kind (1 + flag_val c P) copy')) (if (mode =? 1)%N then if o16 mod zlength bs =? 0 then 1 else o16 mod zlength bs else zlength bs);;; ret DSL_OK | None => ret DSL_SKIP end) (Some (slot, e), d3).2) s3' (fun (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => EX.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0 ((), ASpPure.account_funA (Z.of_N 27) p.1 p.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz M27.W27.P27_RET_HGET) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 (wz (ac_s1 F)) (wz pv) b1 b2 b3 b4 b5 b6 b7 (wz (1 + flag_val c P)) s3 (wz (V_A F + 192)) (wz (u8_val (flag_vmc c P) P)) (wz (Z.of_N 27)) (wz (shadow_of (ac_fr F))) (wz (flag_val c P)) s9 (wz (V_A F)) (wz (V_A F + 576)) u3 u4 u5 u6) FR3 (wz W27.P27_RET_HGET) fc3 None m3 (seg_rom psegs)).
  Proof.
    intros F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO P PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 kf KFV mode MDV d2 c3 REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 W1 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o bs HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1.
      eapply (W27.au27_t FR3 fc3 _ RNG3 m3 (ac_s1 F) pv (h_n e));
        [ lia | lia | lia | lia | exact MI3 | exact OC3 | eapply EX.rng_sub; [exact FSTK3| lia| lia]
        | intros X; lia | intros _ X; exfalso; apply S1; rewrite <- HNE; exact X | intros _ _ ].
      rewrite HNE in OC3, PS3.
      assert (PD3 : DState.d_prog d3 = DState.d_prog d) by exact (mf_prog _ _ _ MF03).
      assert (PLP3 : 0 < Z.of_nat (length (DState.d_prog d3))) by (rewrite PD3; exact PLP).
      pose proof (ArmTopKitA.entry_sitesA LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4 AOK FP3 MC3 PLP3) as ES3. cbv zeta in ES3.
      set (P3 := to_bytes (DState.d_prog d3)) in *.
      destruct ES3 as (V3 & PB3 & MI3' & PRE3 & FOK3 & STK3 & LO3 & ATL3 & VLO3 & PLO3 & PLEN3 & SHB3 & SZV3 & SZP3 & AMV3 & AMP3
                       & IHV3 & RST3 & RIM3 & RV3 & RVS3 & RP3 & RPS3).
      apply EX.evtF_done. cbv beta. cbn [snd].
      apply (implMDA_run_bind RNG3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16 ArmKitM1A.u16DA);
        [intros st0; apply ArmKitM1A.dsl_u16_runA|]. cbv beta.
      apply (implMDA_run_bind RNG3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16 ArmKitM1A.u16DA);
        [intros st0; apply ArmKitM1A.dsl_u16_runA|]. cbv beta.
      apply (implMDA_run_bind RNG3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 255) (choiceDA 255));
        [intros st0; apply dsl_choice_runA|]. cbv beta zeta.
      pose proof (D27.u27_reads_simA hp (ac_pay F) (ac_cfg F) d3 c4 REL3 WF3) as RS. cbv zeta in RS.
      destruct RS as (E5 & EO & EL & EM).
      change (L5.u5_dsA d3 0) with d3 in E5, EO, EL, EM. fold P3 in EO, EL, EM.
      rewrite EO, EL, EM, E5.
      apply A_zallocA.implMDA_prefix.
      pose proof PS3 as (_ & Q144 & Q152 & Q160 & Q168 & Q232 & Q360 & Q504 & _).
      pose proof (u8_val_range (flag_vmc c P) P) as BR.
      assert (ML16 : ac_lo F + 16 <= ac_sp F) by lia.
      assert (MSB0 : 0 <= ac_s1 F) by lia.
      assert (MSBB : ac_s1 F + 536 <= 2^64) by lia.
      assert (MSPS : ac_sp F <= ac_s1 F) by lia.
      assert (MNR : 0 < zlength bs < 2^64) by (unfold zlength in *; lia).
      assert (MR144 : EX.rng RNG3 (ac_s1 F + 144) 32) by (eapply EX.rng_sub; [exact FSTK3| lia| lia]).
      assert (MR232 : EX.rng RNG3 (ac_s1 F + 232) 8) by (eapply EX.rng_sub; [exact FSTK3| lia| lia]).
      assert (MR360 : EX.rng RNG3 (ac_s1 F + 360) 8) by (eapply EX.rng_sub; [exact FSTK3| lia| lia]).
      assert (MR504 : EX.rng RNG3 (ac_s1 F + 504) 8) by (eapply EX.rng_sub; [exact FSTK3| lia| lia]).
      eapply (M27.au27_mid _ RNG3 FR3 fc3 (ac_sp F) (ac_s1 F) (V_A F) (ac_lo F) (mv_prog c4) (mv_prog_len c4) (zlength bs)
                (u8_val (flag_vmc c P) P) c4 P3 m3 w144 w152 w160 w168 w232 w360);
        [ reflexivity | reflexivity | exact V3 | exact PB3 | exact MI3 | exact PRE3 | exact STK3 | exact ML16 | exact ATL3 | exact VLO3
        | exact PLO3 | exact PLEN3 | exact SHB3 | exact SZV3 | exact SZP3 | exact AMV3 | exact AMP3 | exact IHV3 | exact RST3
        | exact RIM3 | exact RV3 | exact RVS3 | exact RP3 | exact RPS3 | exact MSB0 | exact MSBB | exact MSPS | exact MNR | exact BR
        | exact Q504 | exact Q144 | exact Q152 | exact Q160 | exact Q168 | exact Q232 | exact Q360
        | exact MR144 | exact MR232 | exact MR360 | exact MR504 | ].
      intros m4 y1 y12 y13 y14 y15 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4 D144 D152 D160 D168 D232 D360 D504.
      destruct (mid_frameA F RNG3 d3 s3' m3 m4 c4 j0 w144 w152 w160 w168 w232 w360 (wz (zlength bs)) j24 _ _ _ _ _ _
                  AOK S1SP SLT47 MC3 PSL3 PS3 MU4 WM4 MI4 V4 ST4 D144 D152 D160 D168 D232 D360) as (MC4 & PSL4 & PS4 & PR34).
      assert (PRA4 : presFA AI F (winArmA F) m m4)
        by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PRA3| exact PR34]).
      destruct (L5.u5_simA hp (ac_pay F) (ac_cfg F) d3 c4 5 REL3 WF3) as (REL5 & WF5 & K35 & MF35 & DI35 & _).
      pose proof (DI35 DI3) as DI5.
      assert (MF05 : mf 1 d (L5.u5_dsA d3 5)) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF03| exact MF35| lia| lia]).
      assert (AF05 : arm_frame d (L5.u5_dsA d3 5))
        by (eapply (mf_arm_frame 1); [exact MF05| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      split.
      +
        intros MD1 NB.
        assert (M1F : (mode =? 1)%N = false).
        { destruct (N.eqb_spec mode 1) as [E|]; [| reflexivity]. exfalso. apply MD1. rewrite <- MDV, E. reflexivity. }
        rewrite M1F. cbv iota. rewrite (zfirstn_allA bs).
        eapply EX.evtF_mono.
        { apply (mut27_skipA F RNG d m s0 RNG3 (L5.u5_dsA d3 5) s3' m4 (L5.u5_vsA c4 5) FR3 fc3); [exact FPK3|].
          unfold AP.acct_preA.
          split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP3|].
          split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
          split; [exact MC4|]. split; [exact PSL4|]. split; [exact (L27.pscratch_of27A F m4 _ _ _ _ _ _ _ _ _ PS4)|].
          split; [exact PRA4|]. split; [exact DI5|]. split; [exact AF05| exact FRM3]. }
        intros ms' H'. cbv beta.
        apply implMDA_bindD_cps. rewrite (dsl_dup_bigA RESV bs (L5.u5_dsA d3 5) NB).
        apply implMDA_retD'. apply EX.evtF_done. cbv beta. cbn [fst snd]. cbv iota. exact H'.
      +
    exact (mut27_zaA F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 KFV MDV REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 bs OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1 PD3 PLP3 V3 PB3 MI3' PRE3 FOK3 STK3 LO3 ATL3 VLO3 PLO3 PLEN3 SHB3 SZV3 SZP3 AMV3 AMP3 IHV3 RST3 RIM3 RV3 RVS3 RP3 RPS3 E5 EO EL EM Q144 Q152 Q160 Q168 Q232 Q360 Q504 BR ML16 MSB0 MSBB MSPS MNR MR144 MR232 MR360 MR504 m4 y1 y12 y13 y14 y15 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4 D144 D152 D160 D168 D232 D360 D504 MC4 PSL4 PS4 PR34 PRA4 REL5 WF5 K35 MF35 DI35 DI5 MF05 AF05).
  Qed.
  Theorem mutate_coreA : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 27%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP SLT FP [c MC] PSL PSC DI ROOM RV NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as ASITE.
    pose proof MC as MC0.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct ROOM as [ROOM PLP]. pose proof ROOM as (RM1 & RM2 & RM3).
    eapply (IK.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => EX.evtF psegs RNG'
                 (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                    /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0
                         (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 27) (fst p) (snd p)) s' RNG' ms'') ms')).
    2: { intros p s' RNG' ms' H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. cbv beta.
         apply IK.implMDA_ret. exact H. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.zlib_targetD.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.z_stepD. rewrite N.eqb_refl.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.op_mutateD.
    apply (implMDA_run_bind RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    cbv beta.
    apply (implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 3) (choiceDA 3)); [intros st0; apply dsl_choice_runA|].
    cbv beta zeta.
    pose proof (D27.u27_head_simA hp (ac_pay F) (ac_cfg F) d c REL WF DI ltac:(pose proof (vw_cur _ WF); lia)) as HSIM.
    cbv zeta in HSIM.
    set (P := to_bytes (DState.d_prog d)) in *.
    destruct HSIM as (KFV & MDV & REL2 & WF2 & K02 & MF02 & DI2).
    rewrite (kind_b2zA (fst (flagD d))), KFV.
    set (d2 := snd (choiceDA 3 (snd (flagD d)))) in *.
    set (mode := fst (choiceDA 3 (snd (flagD d)))) in *.
    set (kf := fst (flagD d)) in *.
    pose proof (flag_val01A c P) as FB.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & AMVa & VIMa & VAB
                       & SMF0 & SMF2 & ATR).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    assert (SLT47 : ac_s1 F + 536 <= 2^47) by lia.
    apply A_zallocA.implMDA_prefix.
    unfold arm_regsA. rewrite <- AU27_ENTRY_arm.
    pose proof (ArmTopKitA.entry_sitesA LIB hp AI glob_shzA F RNG d s m c AOK FP MC0 PLP) as ES. cbv zeta in ES. fold P in ES.
    destruct ES as (V0 & PB0 & MI0 & PRE0 & FOK0 & STK0 & LO4096 & ATL & VLO & PLO & PLEN & SHB0 & SZV0 & SZP0 & AMV & AMP & IHV
                    & RST & RIM & RV1 & RVS & RP1 & RPS).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    destruct (L27.pscr27_ofA F m PSC) as (j0 & w144 & w152 & w160 & w168 & w232 & w360 & w504 & j24 & PS0).
    pose proof PS0 as (_ & _ & _ & _ & _ & _ & _ & C504 & _).
    eapply (M27.au27_head dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof
              (dsl_flag_specA_r2_proof.dsl_flag_specA_r2_proof dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof)
              _ RNG FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_lo F) c P m w504);
      [ exact V0 | exact PB0 | exact MI0 | exact PRE0 | exact FOK0 | exact STK0 | lia | exact ATL
      | right; unfold VSIZE in *; lia | exact PLO | exact PLEN | exact SHB0 | exact SZV0 | exact SZP0
      | exact AMV | exact AMP | exact IHV | exact RST | exact RIM | exact RV1 | exact RVS | exact RP1 | exact RPS
      | lia | lia | lia | left; unfold VSIZE in *; lia | exact C504 | eapply EX.rng_sub; [exact FSTK| lia| lia] | ].
    intros m1 m2 z5 z13 z14 z15 z16 z17 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504'.
    apply EX.evtF_done.
    set (c3 := set_pc (flag_vmc c P) (u8_pc (flag_vmc c P))) in *.
    set (W1 := [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)]) in MU1.
    assert (HW1 : Forall (ArmTopKitA.VSw F) W1).
    { unfold W1, ArmTopKitA.VSw. unfold ARM_STACK_A, A_V_SIZE in *.
      constructor; [right; cbn [fst snd]; lia|]. constructor; [right; cbn [fst snd]; lia|].
      constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m1 c3).
    { pose proof K02 as KK. unfold AKitDefs.dkeepA in KK.
      repeat match type of KK with _ /\ _ => let X := fresh "KE" in destruct KK as [X KK] end.
      eapply (ArmTopKitA.closeVS LIB hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG d d2 s m m1 W1 c c3 LA LBL errv MO0 ASITE
                MU1 WM1 HW1 MI1 ST1 V1 REL2 WF2); first [reflexivity| assumption]. }
    assert (PR01 : presFA AI F (winVA F) m m1).
    { apply (A_minvA.presF_armA AI F RNG s LA LBL m m1 W1 [] HP ASITE MU1 WM1 (ArmTopKitA.VS_warm F _ HW1)). intros iv []. }
    pose proof (L27.pscr27_keepA AI F m m1 j0 w144 w152 w160 w168 w232 w360 w504 j24 AOK S1SP SLT47 PR01 PS0) as PS1.
    assert (HW2 : Forall (L27.word_ivA F) [(ac_s1 F + 504, ac_s1 F + 512)])
      by (constructor; [unfold L27.word_ivA; cbn [fst snd]; lia| constructor]).
    assert (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d2 s m2 c3).
    { eapply (L27.minvc_wordsA LIB hp AI glob_shzA LR_FRAMEc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS)
                [(ac_s1 F + 504, ac_s1 F + 512)]); [discriminate| | exact ASITE| exact MC1| exact MU2| exact WM2| exact MI2].
      repeat constructor; cbn [fst snd]; lia. }
    assert (TR2 : forall A w, (A + 8 <= ac_s1 F + 504 \/ ac_s1 F + 512 <= A) ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m1 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w] ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]).
    { intros A w H C. eapply rw_cells_transport; [exact C| exact MU2| exact WM2|].
      change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w])) with 8.
      cbn [disjoint_from]. lia. }
    pose proof PS1 as (_ & P144 & P152 & P160 & P168 & P232 & P360 & _).
    pose proof (L27.pscr27_munchA F m1 m2 _ j0 w144 w152 w160 w168 w232 w360 w504 j24 w144 w152 w160 w168 w232 w360 (wz 0)
                  ASITE S1SP HW2 MU2 WM2 (TR2 (ac_s1 F + 144) _ ltac:(lia) P144) (TR2 (ac_s1 F + 152) _ ltac:(lia) P152)
                  (TR2 (ac_s1 F + 160) _ ltac:(lia) P160) (TR2 (ac_s1 F + 168) _ ltac:(lia) P168)
                  (TR2 (ac_s1 F + 232) _ ltac:(lia) P232) (TR2 (ac_s1 F + 360) _ ltac:(lia) P360) C504' PS1) as PS2.
    clear TR2 P144 P152 P160 P168 P232 P360.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d2 s m2 c3) MC2) as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ2 & SW2 & _).
    pose proof PS2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ42 & _).
    apply implMDA_bindD_cps.
    eapply IK.implMDA_mono.
    { eapply (HGET2 F RNG d2 s m2 c3 LA2 LBL2 errv2 (1 + flag_val c P) (ac_s1 F + 504) (wz 0));
        [ exact ASITE | exact FP | exact MO2 | exact DI2
        | pose proof K02 as (KP & _); rewrite KP; exact PLP
        | lia | exact S1SP | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; reflexivity | exact C504'
        | | lia | lia | | | unfold W27.P27_RET_HGET; vm_compute; reflexivity | exact FRM ].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in SZ42.
        eapply (ShadowKitA.shz0_sub psegs m2 (ac_s1 F + 504) 32); [| | | | | exact SZ42]; lia.
      - unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegs m2 (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SZ2];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetS.HG_STACK_A, ARM_STACK_A in *; lia.
      - unfold stk_shw in *. eapply (ShadowKitA.shw_sub psegs m2 (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SW2];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetS.HG_STACK_A, ARM_STACK_A in *; lia. }
    cbv beta. intros [g d3] s3' RNG3 ms3 [FPK3 PO3].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetS2.hgA_postA2 in PO3.
    destruct PO3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR3 & fc3 & m3 & c4 & pv & hv'
                     & -> & FRM3 & MC3 & OC3 & (SE3 & SWV3) & PR23 & DI3 & MF23 & DH3 & PWS3 & AR3 & DA3 & G3).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W27.P27_RET_HGET) by (unfold W27.P27_RET_HGET; cbn; lia).
    cbn [fst].
    pose proof (proj1 (ArmTopKitA.v_below_spA F AOK)) as VB.
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a) by (intros a Ha Hw; unfold winVA in Hw; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m m1 S1SP SLT47 NWs PR01 PSL)
      as PSL1.
    pose proof (L27.pslotsA_munchW F m1 m2 _ HW2 MU2 WM2 PSL1) as PSL2.
    pose proof (L27.pslotsA_keep_hgA AI F m2 m3 AOK S1SP PR23 PSL2) as PSL3.
    pose proof (L27.pscr27_keep_hgA AI F m2 m3 j0 w144 w152 w160 w168 w232 w360 (wz 0) j24 hv' AOK S1SP SLT47 PR23 OC3 SE3 SWV3 PS2)
      as PS3.
    pose proof (AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG RNG3 RNG3 _ s3' m3 _ ASITE MC3 FPK3 FP) as FP3.
    assert (PRA3 : presFA AI F (winArmA F) m m3).
    { pose proof (HN.presFA_hnA AI F RNG s LA LBL m m1 m2 (ac_s1 F + 504) ASITE HP
                    ltac:(replace (ac_s1 F + 504 + 8) with (ac_s1 F + 512) by lia; exact MU2) WM2 ltac:(lia) ltac:(lia)) as PR12.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI);
        [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI)|].
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F)| exact PR01].
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PR12].
        intros x [X|(_ & X)]; [left; exact X| right; right; right; right; left].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4. lia.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PR23].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetS.hgWinA.
        intros x [X|X]; [left; exact X| right; right; right; right; left].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4. lia. }
    assert (MF03 : mf 1 d d3).
    { replace 1 with (0 + 1) by reflexivity. eapply mf_trans; [exact MF02| apply L5.mf_of_mfA; exact MF23| lia| lia]. }
    assert (AF03 : arm_frame d d3)
      by (eapply (mf_arm_frame 1); [exact MF03| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    pose proof FP3 as (FSTK3 & _).
    pose proof MC3 as MC3'. destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG3 d3 s3' m3 c4) MC3') as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI3 & _).
    assert (SKIP3 : forall (x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 : word),
      x22 = wz (Z.of_N 27) -> x20 = wz 2 ->
      EX.evtF psegs RNG3
        (fun ms' => ImplA.implMDA RNG3 (retD DSL_SKIP d3) s3'
           (fun p s' RNG' ms'0 => EX.evtF psegs RNG'
              (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                 /\ arm_postA LIB hp AI glob_shzA F 27 d m (wz (ac_gp F)) (wz RATP_A) s0
                      (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 27) (fst p) (snd p)) s' RNG' ms'') ms'0) ms')
        (MS (mkR (wz W27.P27_RET_HGET) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15
                 x16 x17 x18 x19 x20 (wz (u8_val (flag_vmc c P) P)) x22 (wz (shadow_of (ac_fr F))) x24 x25 (wz (V_A F))
                 (wz (V_A F + 576)) u3 u4 u5 u6)
            FR3 (wz W27.P27_SKIP) fc3 None m3 (seg_rom psegs))).
    { intros x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 -> ->.
      apply (mut27_skipA F RNG d m s0 RNG3 d3 s3' m3 c4 FR3 fc3); [exact FPK3|].
      unfold AP.acct_preA.
      split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP3|].
      split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
      split; [exact MC3|]. split; [exact PSL3|]. split; [exact (L27.pscratch_of27A F m3 _ _ _ _ _ _ _ _ _ PS3)|].
      split; [exact PRA3|]. split; [exact DI3|]. split; [exact AF03| exact FRM3]. }
    apply A_zallocA.implMDA_prefix.
    destruct g as [[slot e]|].
    2: { destruct G3 as (-> & ->).
         eapply (W27.au27_t FR3 fc3 _ RNG3 m3 (ac_s1 F) 0 0);
           [ lia | lia | lia | lia | exact MI3 | exact OC3 | eapply EX.rng_sub; [exact FSTK3| lia| lia]
           | intros _; apply SKIP3; reflexivity | intros X; exfalso; apply X; reflexivity | intros X; exfalso; apply X; reflexivity ]. }
    destruct G3 as (PV & SL & NE & KE & PSV & NR & ->).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_AH_ok srep_defA srep_infA trepA tfpA REPL HA) as LL.
    pose proof MO3 as (_ & REL3 & WF3 & _ & _ & _ & LR3 & _).
    assert (IE : In e (d_h d3)) by (rewrite <- NE; apply nthN_InA; rewrite (vw_h_len _ WF3); lia).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_kindsA _ _ LL m3 d3 (pws c4) LA3 LBL3 e LR3 IE)
      as (_ & _ & _ & _ & KR & KZ).
    assert (EB : exists o bs, h_p e = Some o /\ (o = ZO_raw bs \/ o = ZO_zbuf bs) /\ zobj_bytes o = bs).
    { destruct FB as [F0|F1].
      - rewrite F0 in KE. destruct (proj1 KR KE) as (bs & HB).
        exists (ZO_raw bs), bs. split; [exact HB|]. split; [left; reflexivity| reflexivity].
      - rewrite F1 in KE. destruct (proj1 KZ KE) as (bs & HB).
        exists (ZO_zbuf bs), bs. split; [exact HB|]. split; [right; reflexivity| reflexivity]. }
    destruct EB as (o & bs & HPE & OB & ZB). clear KR KZ.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_bytesA _ _ LL m3 d3 (pws c4) LA3 LBL3 slot o bs LR3 SL
                ltac:(rewrite NE; exact HPE) OB) as (HNE & BAT & (pb & Ab & tb & INA & PSA & TBB)).
    rewrite NE in HNE.
    rewrite HPE. cbv beta iota. rewrite ZB, HNE.
    destruct (Z.eqb_spec (zlength bs) 0) as [S0|S1].
    -
      eapply (W27.au27_t FR3 fc3 _ RNG3 m3 (ac_s1 F) pv (h_n e));
        [ lia | lia | lia | lia | exact MI3 | exact OC3 | eapply EX.rng_sub; [exact FSTK3| lia| lia]
        | intros X; lia | intros _ _; apply SKIP3; reflexivity | intros _ X; exfalso; apply X; rewrite HNE; exact S0 ].
    -
      exact (mut27_hitA F RNG d s ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP SLT FP c MC PSL PSC DI ROOM PLP RV NOK NLE NSK NB0 FRM ASITE MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VH PEN MO0 AL AH RM1 RM2 RM3 KFV MDV REL2 WF2 K02 MF02 DI2 FB A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK SMF3 UZ2 UZ1 AMVa VIMa VAB SMF0 SMF2 ATR TOP47 SLT47 V0 PB0 MI0 PRE0 FOK0 STK0 LO4096 ATL VLO PLO PLEN SHB0 SZV0 SZP0 AMV AMP IHV RST RIM RV1 RVS RP1 RPS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS j0 w144 w152 w160 w168 w232 w360 w504 j24 PS0 C504 m1 m2 z5 z13 z14 z15 z16 z17 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1 MU2 WM2 MI2 C504' HW1 MC1 PR01 PS1 HW2 MC2 PS2 LA2 LBL2 errv2 MO2 SZ2 SW2 SZ42 slot e d3 s3' RNG3 FPK3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR3 fc3 m3 c4 pv FRM3 MC3 OC3 SE3 SWV3 PR23 DI3 MF23 DH3 PWS3 AR3 DA3 PV SL NE KE PSV NR VB NWs PSL1 PSL2 PSL3 PS3 FP3 PRA3 MF03 AF03 FSTK3 MC3' LA3 LBL3 errv3 MO3 MI3 SKIP3 LL REL3 WF3 LR3 IE o bs HPE OB ZB HNE BAT pb Ab tb INA PSA TBB S1).
  Qed.
End Mutate27Core.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
Section ArmAU27I.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable HA : Z -> option Z.
  #[local] Abbreviation LIBAH := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepAH
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA HA).
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, LIBAH m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIBAH m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, LIBAH m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIBAH m d' ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis REPL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> LIBAH m b ps LA LBL -> LIBAH m d ps ((p, A, n) :: LA) LBL.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis AMC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.
  Hypothesis HGET2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetS2.hget_siteA_stmt2 LIBAH HPA AI glob_shzA.
  Hypothesis ZSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zalloc_siteA_r2.zalloc_siteA_r2_stmt RESV LIBAH HPA AI glob_shzA.
  Hypothesis NSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBAH HPA AI glob_shzA.
  Hypothesis RSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.report_siteGP_r2_stmt LIBAH HPA AI glob_shzA.
  Hypothesis HPUT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.hput_siteA_stmt LIBAH HPA AI glob_shzA zkill_def zkill_inf.
  Hypothesis CLAMP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_clamp_r2A_stmt LIBAH HPA AI glob_shzA.
  Hypothesis HEAPFK : forall L RNG st LB m p A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  Theorem AU_A27_mutH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mutate_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBAH HPA AI glob_shzA.
  Proof using rc RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA HA LR_FRAMEc LR_VM LAWS REPL MSETF LR_ARENA ACI_GOTSTD ACI_STDC AMC HGET2 ZSITE NSITE RSITE HPUT CLAMP HEAPFK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mutate_stmtA.
    eapply mutate_coreA; eassumption.
  Qed.
End ArmAU27I.
