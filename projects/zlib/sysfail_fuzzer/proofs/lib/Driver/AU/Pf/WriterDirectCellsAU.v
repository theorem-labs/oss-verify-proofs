(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState GzWriteRun GzWokC GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA GzLeafStateAU GzLeafRebuildAU GzStateRewinAU GzCallAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterCellsAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Lemma bytes_at_agreeU : forall (m m' : mem) A bs, bytes_at psegsAUS m A bs ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) -> bytes_at psegsAUS m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & Hb) Ha. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (Hb i Hi). unfold mrd. rewrite (Ha (A + Z.of_nat i)) by lia. reflexivity.
Qed.

Lemma wr_at_subU : forall (m : mem) A n A' n', wr_at psegsAUS m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  wr_at psegsAUS m A' n'.
Proof.
  intros m A n A' n' (H0 & H1 & H) Ha Hb Hn. split; [lia|]. split; [lia|].
  intros i Hi. replace (A' + i) with (A + (A' - A + i)) by lia. apply H. lia.
Qed.

Lemma rw_cells_nthU : forall (m : mem) A (cs : list cell) (k : nat) (c : cell),
  nth_error cs k = Some c -> rw_cells psegsAUS m A cs ->
  rw_cells psegsAUS m (A + Z.of_nat (cells_size (firstn k cs))) [c].
Proof.
  intros m A cs k c E [[Hwf Hb] Hw].
  destruct (nth_error_split cs k c E) as (l1 & l2 & Ecs & Hl1). subst cs.
  rewrite <- Hl1, firstn_app_exact.
  apply cells_wf_app in Hwf. destruct Hwf as [W1 [Wc W2]].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes] in Hb.
  apply bytes_at_app in Hb. destruct Hb as [_ Hb]. apply bytes_at_app in Hb. destruct Hb as [Hb _].
  rewrite cells_bytes_length in Hb by exact W1.
  split; [split; [cbn [cells_wf]; split; [exact Wc| exact I]|]|].
  - cbn [cells_bytes]. rewrite app_nil_r. exact Hb.
  - rewrite cells_size_app in Hw. cbn [cells_size] in Hw |- *.
    apply (wr_at_subU m A _ _ _ Hw); lia.
Qed.

Lemma rw_cells_nthR : forall (m : mem) A (cs : list cell) (k : nat) (c : cell),
  rw_cells psegsAUS m A cs -> nth_error cs k = Some c ->
  rw_cells psegsAUS m (A + Z.of_nat (cells_size (firstn k cs))) [c].
Proof. intros m A cs k c H E. exact (rw_cells_nthU m A cs k c E H). Qed.

Lemma rw_cells_repl : forall (m m' : mem) A l1 mid mid' l2,
  cells_wf mid' -> cells_size mid' = cells_size mid -> wmono psegsAUS m m' ->
  rw_cells psegsAUS m A (l1 ++ mid ++ l2) ->
  (forall a, A <= a < A + Z.of_nat (cells_size (l1 ++ mid ++ l2)) ->
     ~ (A + Z.of_nat (cells_size l1) <= a < A + Z.of_nat (cells_size l1) + Z.of_nat (cells_size mid)) ->
     m' (wa a) = m (wa a)) ->
  rw_cells psegsAUS m' (A + Z.of_nat (cells_size l1)) mid' ->
  rw_cells psegsAUS m' A (l1 ++ mid' ++ l2).
Proof.
  intros m m' A l1 mid mid' l2 Wm' Sz WM [[Hwf Hb] Hw] Ha [[_ Hbm] _].
  apply cells_wf_app in Hwf. destruct Hwf as [W1 Hwf]. apply cells_wf_app in Hwf. destruct Hwf as [Wm W2].
  rewrite !cells_bytes_app in Hb.
  apply bytes_at_app in Hb. destruct Hb as [B1 Hb]. apply bytes_at_app in Hb. destruct Hb as [_ B2].
  rewrite cells_bytes_length in B2 by exact W1. rewrite cells_bytes_length in B2 by exact Wm.
  rewrite !cells_size_app in Ha, Hw.
  split; [split|].
  - apply cells_wf_app. split; [exact W1|]. apply cells_wf_app. split; [exact Wm'| exact W2].
  - rewrite !cells_bytes_app. apply bytes_at_app. split.
    + apply (bytes_at_agreeU m m' A _ B1). intros a Hr. rewrite cells_bytes_length in Hr by exact W1. apply Ha; lia.
    + rewrite cells_bytes_length by exact W1. apply bytes_at_app. split; [exact Hbm|].
      rewrite (cells_bytes_length mid' Wm'), Sz.
      apply (bytes_at_agreeU m m' _ _ B2). intros a Hr. rewrite cells_bytes_length in Hr by exact W2. apply Ha; lia.
  - rewrite !cells_size_app. rewrite Sz. exact (wr_at_transport psegsAUS m m' A _ Hw WM).
Qed.

Lemma rw_cells_replk : forall (m m' : mem) A cs (k j : nat) mid',
  cells_wf mid' -> cells_size mid' = cells_size (firstn j (skipn k cs)) -> wmono psegsAUS m m' ->
  rw_cells psegsAUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
     ~ (A + Z.of_nat (cells_size (firstn k cs)) <= a
        < A + Z.of_nat (cells_size (firstn k cs)) + Z.of_nat (cells_size (firstn j (skipn k cs)))) ->
     m' (wa a) = m (wa a)) ->
  rw_cells psegsAUS m' (A + Z.of_nat (cells_size (firstn k cs))) mid' ->
  rw_cells psegsAUS m' A (firstn k cs ++ mid' ++ skipn j (skipn k cs)).
Proof.
  intros m m' A cs k j mid' Wm' Sz WM Hc Ha Hm.
  assert (E : cs = firstn k cs ++ firstn j (skipn k cs) ++ skipn j (skipn k cs))
    by (rewrite firstn_skipn, firstn_skipn; reflexivity).
  rewrite E in Hc.
  exact (rw_cells_repl m m' A _ _ _ _ Wm' Sz WM Hc ltac:(rewrite <- E; exact Ha) Hm).
Qed.

Lemma rw_cells_join2 : forall (m : mem) A c1 c2, cell_wf c1 -> cell_wf c2 ->
  rw_cells psegsAUS m A [c1] -> rw_cells psegsAUS m (A + Z.of_nat (csize c1)) [c2] -> rw_cells psegsAUS m A [c1; c2].
Proof.
  intros m A c1 c2 W1 W2 [[_ B1] H1] [[_ B2] H2]. cbn [cells_bytes cells_size] in *. rewrite app_nil_r in B1, B2.
  split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes]. rewrite app_nil_r. apply bytes_at_app. split; [exact B1|].
    rewrite (cbytes_length c1 W1). exact B2.
  - destruct H1 as (H10 & H11 & H1). destruct H2 as (H20 & H21 & H2).
    rewrite ?Nat.add_0_r, ?Nat2Z.inj_add in *. split; [lia|]. split; [lia|].
    intros i Hi. destruct (Z.lt_ge_cases i (Z.of_nat (csize c1))) as [L|L].
    + apply H1. lia.
    + replace (A + i) with (A + Z.of_nat (csize c1) + (i - Z.of_nat (csize c1))) by lia. apply H2. lia.
Qed.

Lemma s64_id : forall x, 0 <= x < 2^63 -> SysState.s64 x = x.
Proof.
  intros x Hx. unfold SysState.s64, SysState.m64. rewrite Z.mod_small by lia.
  rewrite (proj2 (Z.ltb_lt x (2^63)) ltac:(lia)). reflexivity.
Qed.

Lemma wokc_gpat : forall g a, GzWokC.gz_wokc g -> GzWokC.gz_wokc (gz_set_next_in (GpAt a) g).
Proof.
  intros g a W. unfold GzWokC.gz_wokc in *.
  destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10).
  cbn [gz_set_next_in gz_mode gz_want gz_direct gz_skip gz_again gz_reset gz_finish gz_size
       gz_in gz_out gz_strm gz_avail_in gz_next_in gz_next_out gz_next gz_avail_out].
  do 9 (split; [assumption|]).
  intros Hs. destruct (W10 Hs) as (E1 & E2 & _ & E4 & E5).
  split; [exact E1|]. split; [exact E2|]. split; [| split; [exact E4| exact E5]].
  left. exists a. reflexivity.
Qed.

Lemma wokc_ai_gpat : forall g a n, GzWokC.gz_wokc g -> gz_size g <> 0 -> gz_next_in g = GpAt a ->
  GzWokC.gz_wokc (gz_set_avail_in n g).
Proof.
  intros g a n W Hs Ea. unfold GzWokC.gz_wokc in *.
  destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10).
  cbn [gz_set_avail_in gz_mode gz_want gz_direct gz_skip gz_again gz_reset gz_finish gz_size
       gz_in gz_out gz_strm gz_avail_in gz_next_in gz_next_out gz_next gz_avail_out].
  do 8 (split; [assumption|]). split; [intros H; exfalso; exact (Hs H)|].
  intros _. destruct (W10 Hs) as (E1 & E2 & _ & E4 & E5).
  split; [exact E1|]. split; [exact E2|]. split; [| split; [exact E4| exact E5]].
  left. exists a. exact Ea.
Qed.

Lemma wok_exit0 : forall g, GzWokC.gz_wokc g -> gz_size g <> 0 ->
  GzWrite_m.gz_wok (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)).
Proof.
  intros g W Hs. unfold GzWokC.gz_wokc, GzWrite_m.gz_wok in *.
  destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10).
  cbn [gz_set_next_in gz_set_avail_in gz_mode gz_want gz_direct gz_skip gz_again gz_reset gz_finish gz_size
       gz_in gz_out gz_strm gz_avail_in gz_next_in gz_next_out gz_next gz_avail_out].
  do 8 (split; [assumption|]). split; [intros H; exfalso; exact (Hs H)|].
  intros _. destruct (W10 Hs) as (E1 & E2 & _ & E4 & E5).
  split; [exact E1|]. split; [exact E2|]. split; [| split; [exact E4| exact E5]].
  left. split; [reflexivity|]. right. exists 0. split; [reflexivity|]. lia.
Qed.

Lemma wok_exit1 : forall g, GzWokC.gz_wokc g -> gz_size g <> 0 -> gz_avail_in g = 0 ->
  GzWrite_m.gz_wok (gz_set_next_in (GpBuf 0) g).
Proof.
  intros g W Hs Ea. pose proof (wok_exit0 g W Hs) as H. unfold GzWrite_m.gz_wok in *.
  cbn [gz_set_next_in gz_set_avail_in gz_mode gz_want gz_direct gz_skip gz_again gz_reset gz_finish gz_size
       gz_in gz_out gz_strm gz_avail_in gz_next_in gz_next_out gz_next gz_avail_out] in H |- *.
  rewrite Ea. exact H.
Qed.

Ltac szfix H :=
  repeat match type of H with
  | context [Z.of_nat (cells_size ?l)] =>
      let v := eval lazy in (Z.of_nat (cells_size l)) in
      let E := fresh in assert (E : Z.of_nat (cells_size l) = v) by reflexivity; rewrite E in H; clear E
  end.

Lemma in_tlA : forall (l : list N) (b : N), In b (tl l) -> In b l.
Proof. intros l b H. destruct l as [|x l]; [exact H| right; exact H]. Qed.

Section GzWriteBridgeDirPf.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  Lemma gwc_cells_rd : WriterCellsAU.Dir.gwc_cells_rd_stmt gz_defrep gz_infrep.
  Proof.
    intros m d LBL p g (HM & Hrep & HH & (Wc & C136) & HIH).
    destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hbf & Hmd & Hap & Hblk).
    pose proof (rw_cells_bound psegsAUS m p _ Hc) as [_ HB].
    split; [exact HB|].
    split; [exact (rw_cells_nthR m p _ 3 _ Hc eq_refl)|].
    split; [exact (rw_cells_nthR m p _ 7 _ Hc eq_refl)|].
    split; [exact (rw_cells_nthR m p _ 14 _ Hc eq_refl)|].
    split; [exact (rw_cells_nthR m p _ 22 _ Hc eq_refl)|].
    split; [exact (rw_cells_nthR m p _ 27 _ Hc eq_refl)|].
    split; [eexists; exact (rw_cells_nthR m p _ 26 _ Hc eq_refl)|].
    exists ia. split; [exact (rw_cells_nthR m p _ 9 _ Hc eq_refl)|].
    intros Hs. destruct Wc as [Wk _]. destruct Wk as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10).
    destruct (W10 Hs) as (_ & (b & bs & Ein & _) & _).
    destruct Hrest as (_ & _ & _ & _ & Hbuf & _).
    assert (Bf : gz_bufs g = true) by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq _ 0) Hs); reflexivity).
    destruct (Hbuf Bf) as [Hbi _]. rewrite Ein in Hbi. unfold GzLeafStateAU.buf_okA in Hbi.
    destruct Hbi as ((k & Ek & Eka & _) & _).
    exists b, bs, k. split; [exact Ein|]. split; [exact Ek| exact Eka].
  Qed.

  Lemma gwc_bounds : WriterCellsAU.Dir.gwc_bounds_stmt gz_defrep gz_infrep.
  Proof.
    intros m d LBL p g (HM & Hrep & HH & (Wc & C136) & HIH).
    destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & Hc & L1 & L2 & L3 & L4 & Hr & _).
    destruct Wc as [Wk _]. destruct Wk as (_ & _ & W3 & _ & W5 & W6 & _ & _ & _ & W10).
    unfold gz_ranges, gz_u32, gz_s32, gz_s64, gz_posbound in Hr.
    destruct Hr as (R1 & R2 & _ & _ & R5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R18 & _ & R20 & _ & _ & R23).
    assert (HS31 : 0 <= gz_size g < 2^31).
    { destruct (Z.eq_dec (gz_size g) 0) as [E|E]; [lia|]. destruct (W10 E) as (Ew & _). lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_OFF_MAX in *.
    split; [exact HS31|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact W6|]. split; [exact HH|]. lia.
  Qed.

  Lemma gwc_wbounds : WriterCellsAU.Dir.gwc_wbounds_stmt gz_defrep gz_infrep.
  Proof.
    intros m d LBL p g (HM & Hrep & HH & (Wk & C136) & HIH).
    destruct Wk as [W _]. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & W9 & W10).
    assert (HS0 : 0 <= gz_size g).
    { destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        _ & _ & _ & _ & _ & _ & Hr & _).
      destruct Hr as (_ & _ & _ & _ & R5 & _). unfold gz_u32 in R5. lia. }
    destruct (Z.eq_dec (gz_size g) 0) as [E|E].
    - destruct (W9 E) as (_ & _ & _ & Ea). lia.
    - destruct (W10 E) as (_ & _ & [[Ea _]|(q & _ & Hq & Ha & Hqa)] & _); lia.
  Qed.

  #[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).

  Lemma gzrest_in0 : forall (m : mem) L p g g' pa ma ia oa,
    GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p g pa ma ia oa ->
    gz_path_blk g' = gz_path_blk g -> gz_path g' = gz_path g -> gz_msg g' = gz_msg g -> gz_err g' = gz_err g ->
    gz_size g' = gz_size g -> gz_in g' = gz_in g -> gz_out g' = gz_out g -> gz_out_live g' = gz_out_live g ->
    gz_strm g' = gz_strm g -> gz_in_live g' = (0, 0) ->
    GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p g' pa ma ia oa.
  Proof.
    intros m L p g g' pa ma ia oa (A & B & Bs & C & D & E) E1 E2 E3 E4 E5 E6 E7 E8 E9 E10.
    unfold GzLeafStateAU.gzrestA. rewrite E1, E2. split; [exact A|]. split; [exact B|]. split; [exact Bs|]. split.
    { unfold GzLeafStateAU.msg_okA in *. rewrite E3, E4. exact C. }
    split.
    { intros Bf. unfold gz_bufs in Bf, D. rewrite E5 in Bf. destruct (D Bf) as [Hi Ho].
      rewrite E6, E10, E7, E8. split; [| exact Ho]. cbn [fst snd]. eapply GzStateRewinAU.buf_okA_empty. exact Hi. }
    unfold GzLeafStateAU.gz_strm_okA in *. rewrite E9. exact E.
  Qed.

  Lemma gwc_frame_c : WriterCellsAU.Dir.gwc_frame_c_stmt gz_defrep gz_infrep.
  Proof.
    intros m m' d LBL p g FD FI (HM & Hrep & HH & (Wc & C136) & HIH) WM Ha.
    split; [exact HM|].
    split; [exact (GzLeafStateAU.gzrepA_agree gz_defrep gz_infrep m m' _ _ p g FD FI Hrep WM (fun _ _ => eq_refl) Ha)|].
    split; [exact HH|]. split; [| exact HIH]. split; [exact Wc|].
    intros Hs. destruct (C136 Hs) as (b & s & k & Ein & Ek & Hc). exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
    apply (rw_cells_agree psegsAUS m m' (p + 136) _ Hc WM). intros a Hr.
    apply (proj1 (proj1 Ha a ltac:(left; cbn [cells_size csize c8] in Hr; lia))).
  Qed.

  Lemma gwc_frame : WriterCellsAU.Dir.gwc_frame_stmt gz_defrep gz_infrep.
  Proof.
    intros m m' d LBL p g FD FI (HM & Hrep & HH & (Wc & C136) & HIH) WM Ha.
    split; [exact HM|].
    split; [exact (GzLeafStateAU.gzrepA_agree gz_defrep gz_infrep m m' _ _ p g FD FI Hrep WM (fun _ _ => eq_refl) Ha)|].
    split; [exact HH|]. split; [| exact HIH]. split; [exact Wc|].
    intros Hs. destruct (C136 Hs) as (b & s & k & Ein & Ek & Hc). exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
    apply (rw_cells_agree psegsAUS m m' (p + 136) _ Hc WM). intros a Hr.
    apply (proj1 (proj1 Ha a ltac:(left; cbn [cells_size csize c8] in Hr; lia))).
  Qed.

  Lemma gwd_set_ni : WriterCellsAU.Dir.gwd_set_ni_stmt gz_defrep gz_infrep.
  Proof.
    intros m m' d LBL p g buf FD FI (HM & Hrep & HH & ((Wc & Wx) & C136) & HIH) Hs Hb Ha WM Hsh Hsh0 Hn.
    pose proof Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hbf & Hmd & Hap & Hblk).
    set (g' := gz_set_next_in (GpAt buf) g).
    assert (Hc' : rw_cells psegsAUS m' p (gz_cells g' pa ma ia oa nx st jk hw ef rs fn buf no ao pad1 pad2 zr1 zr2)).
    { assert (E136 : Z.of_nat (cells_size (firstn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)))
                     = 136) by reflexivity.
      pose proof (rw_cells_replk m m' p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 26 1
                    [C8 (Z_to_bv 64 buf)] ltac:(cbn; tauto) eq_refl WM Hc) as H.
      szfix H. specialize (H ltac:(intros a Ha1 Ha2; apply Ha; [left; lia| lia]) Hn).
      replace (gz_cells g' pa ma ia oa nx st jk hw ef rs fn buf no ao pad1 pad2 zr1 zr2) with
        (firstn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ++ [C8 (Z_to_bv 64 buf)]
          ++ skipn 1 (skipn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)));
        [exact H|].
      subst g'. unfold gz_cells. cbn [gz_set_next_in gz_avail_in gz_next_in gz_ptr_val]. destruct (gz_avail_in g =? 0); reflexivity. }
    split; [exact HM|].
    split.
    { apply (GzLeafRebuildAU.gzrepA_rebuild gz_defrep gz_infrep m m' _ p g g' pa ma ia oa nx st jk hw ef rs fn buf
               no ao pad1 pad2 zr1 zr2 FD FI Hrep).
      - unfold GzStateRebuildP.gz_same_blocks. repeat split. left. reflexivity.
      - apply (gzrest_in0 m _ p g g' pa ma ia oa Hrest); reflexivity.
      - exact Hr.
      - exact Hbf.
      - exact Hmd.
      - exact L1. - exact L2. - exact L3. - exact L4.
      - exact WM.
      - split; [| split].
        + intros x Hx Hw. apply Ha; [exact Hx|]. unfold gz_state_w in Hw. lia.
        + exact Hsh.
        + intros bb kk Hbb Hkk. exact (Hsh0 bb kk (in_tlA (gz_blks g) bb Hbb) Hkk).
      - exact Hc'. }
    split; [exact HH|]. split; [| exact HIH]. split.
    - split; [exact (wokc_gpat g buf Wc)| exact Wx].
    - intros _. destruct (C136 Hs) as (b & s & k & Ein & Ek & _). exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
      exact Hn.
  Qed.

  Lemma gwd_set_ai : WriterCellsAU.Dir.gwd_set_ai_stmt gz_defrep gz_infrep.
  Proof.
    intros m m' d LBL p g a n FD FI (HM & Hrep & HH & ((Wc & Wx) & C136) & HIH) Hs Ea Hn Ha WM Hsh Hsh0 Hcn.
    pose proof Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hbf & Hmd & Hap & Hblk).
    destruct (C136 Hs) as (b & s & k & Ein & Ek & H136). rewrite Ea in H136. cbn [gz_ptr_val] in H136.
    set (g' := gz_set_avail_in n g).
    assert (Hc' : rw_cells psegsAUS m' p (gz_cells g' pa ma ia oa nx st jk hw ef rs fn a no ao pad1 pad2 zr1 zr2)).
    { assert (E136 : Z.of_nat (cells_size (firstn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)))
                     = 136) by reflexivity.
      assert (Hsz : Z.of_nat (cells_size (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) = 248)
        by reflexivity.
      assert (Hm2 : rw_cells psegsAUS m' (p + 136) [C8 (Z_to_bv 64 a); C4 (Z_to_bv 64 n)]).
      { apply rw_cells_join2; [exact I| exact I| | match goal with |- rw_cells _ _ ?A _ => replace A with (p + 144) by (cbn [csize]; lia) end; exact Hcn].
        apply (rw_cells_agree psegsAUS m m' (p + 136) _ H136 WM). intros x Hx. apply Ha; [left|]; cbn [cells_size csize c8] in Hx; lia. }
      pose proof (rw_cells_replk m m' p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 26 2
                    [C8 (Z_to_bv 64 a); C4 (Z_to_bv 64 n)] ltac:(cbn; tauto) eq_refl WM Hc) as H.
      szfix H.
      specialize (H ltac:(intros x Hx1 Hx2; apply Ha; [left; lia| lia]) Hm2).
      replace (gz_cells g' pa ma ia oa nx st jk hw ef rs fn a no ao pad1 pad2 zr1 zr2) with
        (firstn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
          ++ [C8 (Z_to_bv 64 a); C4 (Z_to_bv 64 n)]
          ++ skipn 2 (skipn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)));
        [exact H|].
      subst g'. unfold gz_cells. cbn [gz_set_avail_in gz_avail_in gz_next_in]. rewrite Ea. cbn [gz_ptr_val].
      destruct (n =? 0); reflexivity. }
    split; [exact HM|].
    split.
    { apply (GzLeafRebuildAU.gzrepA_rebuild gz_defrep gz_infrep m m' _ p g g' pa ma ia oa nx st jk hw ef rs fn a
               no ao pad1 pad2 zr1 zr2 FD FI Hrep).
      - unfold GzStateRebuildP.gz_same_blocks. repeat split. left. reflexivity.
      - apply (gzrest_in0 m _ p g g' pa ma ia oa Hrest); try reflexivity.
        subst g'. unfold gz_in_live. cbn [gz_set_avail_in gz_next_in]. rewrite Ea. reflexivity.
      - revert Hr Hn. subst g'. unfold gz_ranges, gz_u32. cbn -[gz_s32 gz_s64]. intuition lia.
      - exact Hbf.
      - exact Hmd.
      - exact L1. - exact L2. - exact L3. - exact L4.
      - exact WM.
      - split; [| split].
        + intros x Hx Hw. apply Ha; [exact Hx|]. unfold gz_state_w in Hw. lia.
        + exact Hsh.
        + intros bb kk Hbb Hkk. exact (Hsh0 bb kk (in_tlA (gz_blks g) bb Hbb) Hkk).
      - exact Hc'. }
    split; [exact HH|]. split; [| exact HIH]. split.
    - split; [exact (wokc_ai_gpat g a n Wc Hs Ea)| exact Wx].
    - intros _. exists b, s, k. split; [exact Ein|]. split; [exact Ek|]. subst g'. cbn [gz_set_avail_in gz_next_in].
      rewrite Ea. cbn [gz_ptr_val]. apply (rw_cells_agree psegsAUS m m' (p + 136) _ H136 WM).
      intros x Hx. apply Ha; [left|]; cbn [cells_size csize c8] in Hx; lia.
  Qed.

  Lemma gwd_set_pos : WriterCellsAU.Dir.gwd_set_pos_stmt gz_defrep gz_infrep.
  Proof.
    intros m m' d LBL p g k FD FI (HM & Hrep & HH & ((Wc & Wx) & C136) & HIH) Hk Hb Ha WM Hsh Hsh0 Hcp.
    pose proof Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hbf & Hmd & Hap & Hblk).
    assert (HP : 0 <= gz_pos g /\ 0 <= gz_skip g).
    { destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R23).
      unfold gz_posbound in R23. lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_OFF_MAX in Hb.
    rewrite (s64_id (gz_pos g + k)) by lia.
    set (g' := gz_set_pos (gz_pos g + k) g).
    assert (Hc' : rw_cells psegsAUS m' p (gz_cells g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { assert (E16 : Z.of_nat (cells_size (firstn 3 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)))
                     = 16) by reflexivity.
      assert (Hsz : Z.of_nat (cells_size (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) = 248)
        by reflexivity.
      pose proof (rw_cells_replk m m' p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 3 1
                    [C8 (Z_to_bv 64 (gz_pos g + k))] ltac:(cbn; tauto) eq_refl WM Hc) as H.
      szfix H.
      specialize (H ltac:(intros x Hx1 Hx2; apply Ha; [left; lia| lia]) Hcp).
      exact H. }
    split; [exact HM|].
    split.
    { apply (GzLeafRebuildAU.gzrepA_rebuild gz_defrep gz_infrep m m' _ p g g' pa ma ia oa nx st jk hw ef rs fn ni
               no ao pad1 pad2 zr1 zr2 FD FI Hrep).
      - unfold GzStateRebuildP.gz_same_blocks. repeat split. left. reflexivity.
      - exact Hrest.
      - revert Hr. subst g'. unfold gz_ranges, gz_s64, gz_posbound.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_OFF_MAX.
        cbn -[gz_s32 gz_u32 gz_bytes_ok]. rewrite HH. intuition lia.
      - exact Hbf.
      - exact Hmd.
      - exact L1. - exact L2. - exact L3. - exact L4.
      - exact WM.
      - split; [| split].
        + intros x Hx Hw. apply Ha; [exact Hx|]. unfold gz_state_w in Hw. lia.
        + exact Hsh.
        + intros bb kk Hbb Hkk. exact (Hsh0 bb kk (in_tlA (gz_blks g) bb Hbb) Hkk).
      - exact Hc'. }
    split; [exact HH|]. split; [| exact HIH]. split.
    - split; [exact Wc| exact Wx].
    - intros Hs. destruct (C136 Hs) as (b & s & kk & Ein & Ek & H136). exists b, s, kk. split; [exact Ein|]. split; [exact Ek|].
      apply (rw_cells_agree psegsAUS m m' (p + 136) _ H136 WM).
      intros x Hx. apply Ha; [left|]; cbn [cells_size csize c8] in Hx; lia.
  Qed.

  Lemma gwd_exit_ok : WriterCellsAU.Dir.gwd_exit_ok_stmt gz_defrep gz_infrep.
  Proof.
    intros m m' d LBL p g ia0 FD FI (HM & Hrep & HH & ((Wc & Wx) & C136) & HIH) Hs Ea0 Hin Ha WM Hsh Hsh0 Hcn.
    destruct Hin as (b & s & k & Ein & Ek & Eka).
    pose proof Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hbf & Hmd & Hap & Hblk).
    set (g' := gz_set_next_in (GpBuf 0) g).
    assert (Hc' : rw_cells psegsAUS m' p (gz_cells g' pa ma ia oa nx st jk hw ef rs fn ia0 no ao pad1 pad2 zr1 zr2)).
    { assert (E136 : Z.of_nat (cells_size (firstn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)))
                     = 136) by reflexivity.
      assert (Hsz : Z.of_nat (cells_size (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) = 248)
        by reflexivity.
      pose proof (rw_cells_replk m m' p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 26 1
                    [C8 (Z_to_bv 64 ia0)] ltac:(cbn; tauto) eq_refl WM Hc) as H.
      szfix H.
      specialize (H ltac:(intros x Hx1 Hx2; apply Ha; [left; lia| lia]) Hcn).
      replace (gz_cells g' pa ma ia oa nx st jk hw ef rs fn ia0 no ao pad1 pad2 zr1 zr2) with
        (firstn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ++ [C8 (Z_to_bv 64 ia0)]
          ++ skipn 1 (skipn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)));
        [exact H|].
      subst g'. unfold gz_cells. cbn [gz_set_next_in gz_avail_in gz_next_in]. rewrite Ea0. reflexivity. }
    split; [exact HM|].
    split.
    { apply (GzLeafRebuildAU.gzrepA_rebuild gz_defrep gz_infrep m m' _ p g g' pa ma ia oa nx st jk hw ef rs fn ia0
               no ao pad1 pad2 zr1 zr2 FD FI Hrep).
      - unfold GzStateRebuildP.gz_same_blocks. repeat split. left. reflexivity.
      - apply (gzrest_in0 m _ p g g' pa ma ia oa Hrest); try reflexivity.
        subst g'. unfold gz_in_live. cbn [gz_set_next_in gz_next_in gz_avail_in]. rewrite Ea0. reflexivity.
      - exact Hr.
      - exact Hbf.
      - exact Hmd.
      - exact L1. - exact L2. - exact L3. - exact L4.
      - exact WM.
      - split; [| split].
        + intros x Hx Hw. apply Ha; [exact Hx|]. unfold gz_state_w in Hw. lia.
        + exact Hsh.
        + intros bb kk Hbb Hkk. exact (Hsh0 bb kk (in_tlA (gz_blks g) bb Hbb) Hkk).
      - exact Hc'. }
    split; [exact HH|]. split; [| exact HIH]. split.
    - split; [exact (wok_exit1 g Wc Hs Ea0)| exact Wx].
    - intros _. exists b, s, k. split; [exact Ein|]. split; [exact Ek|]. subst g'. cbn [gz_set_next_in gz_next_in gz_ptr_val].
      rewrite Z.add_0_r, Eka. exact Hcn.
  Qed.

  Lemma gwd_exit_err : WriterCellsAU.Dir.gwd_exit_err_stmt gz_defrep gz_infrep.
  Proof.
    intros m m' d LBL p g ia0 FD FI (HM & Hrep & HH & ((Wc & Wx) & C136) & HIH) Hs Hin Ha WM Hsh Hsh0 Hcn Hca.
    destruct Hin as (b & s & k & Ein & Ek & Eka).
    pose proof Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hbf & Hmd & Hap & Hblk).
    set (g' := gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)).
    assert (Hc' : rw_cells psegsAUS m' p (gz_cells g' pa ma ia oa nx st jk hw ef rs fn ia0 no ao pad1 pad2 zr1 zr2)).
    { assert (E136 : Z.of_nat (cells_size (firstn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)))
                     = 136) by reflexivity.
      assert (Hsz : Z.of_nat (cells_size (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) = 248)
        by reflexivity.
      assert (Hm2 : rw_cells psegsAUS m' (p + 136) [C8 (Z_to_bv 64 ia0); C4 (Z_to_bv 64 0)])
        by (apply rw_cells_join2; [exact I| exact I| exact Hcn| match goal with |- rw_cells _ _ ?A _ => replace A with (p + 144) by (cbn [csize]; lia) end; exact Hca]).
      pose proof (rw_cells_replk m m' p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 26 2
                    [C8 (Z_to_bv 64 ia0); C4 (Z_to_bv 64 0)] ltac:(cbn; tauto) eq_refl WM Hc) as H.
      szfix H.
      specialize (H ltac:(intros x Hx1 Hx2; apply Ha; [left; lia| lia]) Hm2).
      exact H. }
    split; [exact HM|].
    split.
    { apply (GzLeafRebuildAU.gzrepA_rebuild gz_defrep gz_infrep m m' _ p g g' pa ma ia oa nx st jk hw ef rs fn ia0
               no ao pad1 pad2 zr1 zr2 FD FI Hrep).
      - unfold GzStateRebuildP.gz_same_blocks. repeat split. left. reflexivity.
      - apply (gzrest_in0 m _ p g g' pa ma ia oa Hrest); reflexivity.
      - revert Hr. subst g'. unfold gz_ranges, gz_u32. cbn -[gz_s32 gz_s64]. intuition lia.
      - exact Hbf.
      - exact Hmd.
      - exact L1. - exact L2. - exact L3. - exact L4.
      - exact WM.
      - split; [| split].
        + intros x Hx Hw. apply Ha; [exact Hx|]. unfold gz_state_w in Hw. lia.
        + exact Hsh.
        + intros bb kk Hbb Hkk. exact (Hsh0 bb kk (in_tlA (gz_blks g) bb Hbb) Hkk).
      - exact Hc'. }
    split; [exact HH|]. split; [| exact HIH]. split.
    - split; [exact (wok_exit0 g Wc Hs)| exact Wx].
    - intros _. exists b, s, k. split; [exact Ein|]. split; [exact Ek|]. subst g'.
      cbn [gz_set_next_in gz_set_avail_in gz_next_in gz_ptr_val]. rewrite Z.add_0_r, Eka. exact Hcn.
  Qed.
End GzWriteBridgeDirPf.
