(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzReadM GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation mem := (word -> option byte).




Lemma zbv_shift : forall a a' k : Z, Z_to_bv 64 a = Z_to_bv 64 a' -> Z_to_bv 64 (a + k) = Z_to_bv 64 (a' + k).
Proof.
  intros a a' k E. apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap in E.
  apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 64) with 18446744073709551616 in *.
  rewrite (Z.add_mod a k), (Z.add_mod a' k), E by lia. reflexivity.
Qed.

Lemma zbv_inj : forall a a', 0 <= a < 2 ^ 64 -> 0 <= a' < 2 ^ 64 -> Z_to_bv 64 a = Z_to_bv 64 a' -> a = a'.
Proof.
  intros a a' H H' E. apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap in E.
  change (bv_modulus 64) with 18446744073709551616 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

Lemma zbv8_mod : forall c, Z_to_bv 8 (c mod 256) = Z_to_bv 8 c.
Proof.
  intros c. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 8) with 256. apply Z.mod_mod. lia.
Qed.




Lemma c8_at : forall (m : mem) A cs cs' k v v',
  rw_cells DUSImg.psegsUS m A cs -> rw_cells DUSImg.psegsUS m A cs' ->
  cell_at cs k = Some (C8 v) -> cell_at cs' k = Some (C8 v') -> v = v'.
Proof.
  intros m A cs cs' k v v' H H' E E'.
  pose proof (rw_cells_read DUSImg.psegsUS m A cs k _ H E) as R.
  pose proof (rw_cells_read DUSImg.psegsUS m A cs' k _ H' E') as R'.
  cbn [csize cbytes] in R, R'. assert (E8 : le8 v = le8 v') by congruence.
  apply (f_equal le_bytes_to_word) in E8. rewrite !le_bytes_to_word_le8 in E8. exact E8.
Qed.

Lemma tuple_agree : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
    pa' ma' ia' oa' nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 pad1' pad2' zr1' zr2',
  rw_cells DUSImg.psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells DUSImg.psegsUS m p (gz_cells g pa' ma' ia' oa' nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 pad1' pad2' zr1' zr2') ->
  Z_to_bv 64 pa = Z_to_bv 64 pa' /\ Z_to_bv 64 ma = Z_to_bv 64 ma' /\ Z_to_bv 64 ia = Z_to_bv 64 ia'
  /\ Z_to_bv 64 oa = Z_to_bv 64 oa'.
Proof.
  intros until zr2'. intros H H'.
  split; [exact (c8_at m p _ _ 32%nat (Z_to_bv 64 pa) (Z_to_bv 64 pa') H H' eq_refl eq_refl)|].
  split; [exact (c8_at m p _ _ 128%nat (Z_to_bv 64 ma) (Z_to_bv 64 ma') H H' eq_refl eq_refl)|].
  split; [exact (c8_at m p _ _ 48%nat (Z_to_bv 64 ia) (Z_to_bv 64 ia') H H' eq_refl eq_refl)|].
  exact (c8_at m p _ _ 56%nat (Z_to_bv 64 oa) (Z_to_bv 64 oa') H H' eq_refl eq_refl).
Qed.

Lemma c8_eq : forall x x', Z_to_bv 64 x = Z_to_bv 64 x' -> c8 x = c8 x'.
Proof. intros x x' E. unfold c8. rewrite E. reflexivity. Qed.

Lemma c8_if_add : forall (b : bool) x x' k nx, Z_to_bv 64 x = Z_to_bv 64 x' ->
  c8 (if b then x + k else nx) = c8 (if b then x' + k else nx).
Proof. intros b x x' k nx E. destruct b; [exact (c8_eq _ _ (zbv_shift x x' k E))| reflexivity]. Qed.

Lemma c8_ptr_r : forall (b : bool) x x' v ni, Z_to_bv 64 x = Z_to_bv 64 x' ->
  c8 (if b then ni else gz_ptr_val x v) = c8 (if b then ni else gz_ptr_val x' v).
Proof.
  intros b x x' v ni E. destruct b; [reflexivity|]. destruct v as [q|a]; [|reflexivity].
  exact (c8_eq _ _ (zbv_shift x x' q E)).
Qed.

Lemma c8_ptr_l : forall (b : bool) x x' v no, Z_to_bv 64 x = Z_to_bv 64 x' ->
  c8 (if b then gz_ptr_val x v else no) = c8 (if b then gz_ptr_val x' v else no).
Proof.
  intros b x x' v no E. destruct b; [|reflexivity]. destruct v as [q|a]; [|reflexivity].
  exact (c8_eq _ _ (zbv_shift x x' q E)).
Qed.


Lemma cells_rebase : forall h pa ma ia oa pa' ma' ia' oa' nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  Z_to_bv 64 pa = Z_to_bv 64 pa' -> Z_to_bv 64 ma = Z_to_bv 64 ma' -> Z_to_bv 64 ia = Z_to_bv 64 ia' ->
  Z_to_bv 64 oa = Z_to_bv 64 oa' ->
  gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = gz_cells h pa' ma' ia' oa' nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2.
Proof.
  intros until zr2. intros Ep Em Ei Eo. unfold gz_cells.
  rewrite (c8_if_add _ oa oa' _ nx Eo), (c8_ptr_r _ ia ia' _ ni Ei), (c8_ptr_l _ oa oa' _ no Eo).
  rewrite (c8_eq pa pa' Ep), (c8_eq ma ma' Em), (c8_eq ia ia' Ei), (c8_eq oa oa' Eo). reflexivity.
Qed.

Lemma cells_pads : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells DUSImg.psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat.
Proof.
  intros until zr2. intros [[Hwf _] _]. cbn [gz_cells cells_wf cell_wf c4 c8] in Hwf. tauto.
Qed.




Lemma bytes_at_agree : forall (m m' : mem) A bs,
  bytes_at DUSImg.psegsUS m A bs ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) ->
  bytes_at DUSImg.psegsUS m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & Hb) Ha. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (Hb i Hi). unfold mrd. rewrite (Ha (A + Z.of_nat i)) by lia. reflexivity.
Qed.

Lemma bytes_at_det : forall (m : mem) A bs bs',
  bytes_at DUSImg.psegsUS m A bs -> bytes_at DUSImg.psegsUS m A bs' -> length bs = length bs' -> bs = bs'.
Proof.
  intros m A bs bs' (_ & _ & H) (_ & _ & H') L. apply nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (length bs)) as [Hi|Hi].
  - rewrite <- (H i Hi), <- (H' i) by lia. reflexivity.
  - rewrite (proj2 (nth_error_None bs i) Hi), (proj2 (nth_error_None bs' i)) by lia. reflexivity.
Qed.




Lemma slice_put : forall i c o hi, 0 <= i -> i < hi -> hi <= Z.of_nat (length o) ->
  gz_slice (GzUngetcInvP.put_list i c o) i hi = c mod 256 :: gz_slice o (i + 1) hi.
Proof.
  intros i c o hi H0 H1 H2. unfold gz_slice, GzUngetcInvP.put_list.
  rewrite skipn_app, (skipn_all2 (firstn (Z.to_nat i) o)) by (rewrite length_firstn; lia).
  rewrite length_firstn. replace (Z.to_nat i - Nat.min (Z.to_nat i) (length o))%nat with 0%nat by lia.
  cbn [app skipn]. replace (Z.to_nat (hi - i)) with (S (Z.to_nat (hi - (i + 1)))) by lia.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia. reflexivity.
Qed.

Lemma slice_slide : forall w n (o : list Z), 0 <= n <= w -> Z.of_nat (length o) = w ->
  gz_slice (GzUngetcInvP.slide_list w n o) (w - n) w = firstn (Z.to_nat n) o.
Proof.
  intros w n o H L. unfold gz_slice, GzUngetcInvP.slide_list.
  rewrite skipn_app, (skipn_all2 (firstn (Z.to_nat (w - n)) o)) by (rewrite length_firstn; lia).
  rewrite length_firstn. replace (Z.to_nat (w - n) - Nat.min (Z.to_nat (w - n)) (length o))%nat with 0%nat by lia.
  cbn [app skipn]. replace (Z.to_nat (w - (w - n))) with (length (firstn (Z.to_nat n) o))
    by (rewrite length_firstn; lia).
  apply firstn_all.
Qed.




Lemma buf_put_front : forall (m m' : mem) L bo os oa lo i hi c,
  buf_ok DUSImg.psegsUS m L (Some (bo, os)) oa lo hi -> lo = i + 1 -> 0 <= i ->
  Frame.wmono DUSImg.psegsUS m m' ->
  (forall a, oa <= a < oa + Z.of_nat (length os) -> a <> oa + i -> m' (wa a) = m (wa a)) ->
  rw_cells DUSImg.psegsUS m' (oa + i) [C1 (Z_to_bv 8 c)] ->
  buf_ok DUSImg.psegsUS m' L (Some (bo, GzUngetcInvP.put_list i c os)) oa i hi.
Proof.
  intros m m' L bo os oa lo i hi c (HB & Hlh & Hh & j1 & j2 & Hc) -> H0 WM Ag Hb.
  pose proof (GzUngetcInvP.put_list_len i c os ltac:(lia)) as LP.
  assert (LP' : length (GzUngetcInvP.put_list i c os) = length os) by lia.
  destruct Hc as [[Hwf Hby] Hw]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Lj1 & LX & Lj2 & _).
  cbn [cells_bytes cbytes] in Hby. rewrite app_nil_r in Hby. cbn [cells_size csize] in Hw.
  apply bytes_at_app in Hby as [B1 B2].
  rewrite <- (firstn_skipn (Z.to_nat i) j1) in B1. apply bytes_at_app in B1 as [B1a _].
  destruct Hb as [[_ Hb1] _]. cbn [cells_bytes cbytes app] in Hb1.
  unfold buf_ok. cbv beta iota. rewrite LP'. split; [exact HB|]. split; [lia|]. split; [lia|].
  exists (firstn (Z.to_nat i) j1), j2.
  rewrite (slice_put i c os hi) by lia. unfold zbytes. cbn [map]. rewrite zbv8_mod.
  apply InitMem.rw_cells_of_parts.
  - cbn [cells_wf cell_wf]. rewrite length_firstn, length_cons, length_map.
    unfold zbytes in LX. rewrite length_map in LX. lia.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply bytes_at_app. split.
    + apply (bytes_at_agree m m' oa _ B1a). intros a Ha. rewrite length_firstn in Ha. apply Ag; lia.
    + rewrite length_firstn.
      apply (proj2 (bytes_at_app DUSImg.psegsUS m' _ [Z_to_bv 8 c] (map (Z_to_bv 8) (gz_slice os (i + 1) hi) ++ j2))).
      split.
      * apply (InitMem.bytes_at_eqa DUSImg.psegsUS m' (oa + i)); [exact Hb1| lia].
      * apply (InitMem.bytes_at_eqa DUSImg.psegsUS m' (oa + Z.of_nat (length j1))); [| cbn [length]; lia].
        apply (bytes_at_agree m m' _ _ B2). intros a Ha. rewrite length_app in Ha.
        apply Ag; lia.
  - apply (Frame.wr_at_transport DUSImg.psegsUS m m'); [| exact WM].
    apply (InitMem.wr_at_sub DUSImg.psegsUS m oa _ oa _ Hw); cbn [cells_size csize]; lia.
Qed.


Lemma buf_empty_move : forall (m : mem) L b s a k, buf_ok DUSImg.psegsUS m L (Some (b, s)) a 0 0 ->
  0 <= k <= Z.of_nat (length s) -> buf_ok DUSImg.psegsUS m L (Some (b, s)) a k k.
Proof.
  intros m L b s a k (HB & _ & _ & j1 & j2 & Hc) Hk.
  pose proof Hc as [[Hwf _] _]. cbn [cells_wf cell_wf Z.to_nat] in Hwf. destruct Hwf as (Lj1 & _ & Lj2 & _).
  split; [exact HB|]. split; [lia|]. split; [lia|].
  exists (firstn (Z.to_nat k) j2), (skipn (Z.to_nat k) j2).
  destruct j1 as [|x j1]; [|cbn in Lj1; lia].
  apply (InitMem.rw_cells_recast DUSImg.psegsUS m a _ _ Hc).
  - cbn [cells_wf cell_wf]. rewrite length_firstn, length_skipn. unfold zbytes, gz_slice. rewrite Z.sub_diag.
    cbn [Z.to_nat firstn map length]. repeat split; lia.
  - cbn [cells_bytes cbytes]. unfold zbytes, gz_slice. rewrite !Z.sub_diag. cbn [Z.to_nat firstn map app].
    rewrite !app_nil_r. apply firstn_skipn.
  - cbn [cells_size csize]. lia.
Qed.




Lemma blks_not_out : forall g bo os, NoDup (gz_blks g) -> gz_out g = Some (bo, os) ->
  gz_path_blk g <> bo /\ (forall b s, gz_in g = Some (b, s) -> b <> bo)
  /\ (forall b s, gz_msg g = GzMsg b s -> b <> bo) /\ (forall b, In b (gz_strm_blks (gz_strm g)) -> b <> bo).
Proof.
  intros g bo os ND Eo. apply NoDup_ListNoDup in ND. unfold gz_blks in ND. rewrite Eo in ND. cbn [app] in ND.
  apply NoDup_cons_iff in ND as [_ ND]. apply NoDup_cons_iff in ND as [NP ND].
  pose proof (NoDup_remove_2 _ _ _ ND) as NR.
  split; [|split; [|split]].
  - intros E. apply NP. rewrite E. apply in_or_app. right. left. reflexivity.
  - intros b s Ei E. rewrite Ei in ND. cbn [app] in ND. apply NoDup_cons_iff in ND as [N _]. apply N. rewrite E.
    left. reflexivity.
  - intros b s Em E. apply NR. apply in_or_app. right. apply in_or_app. left. rewrite Em. left. exact E.
  - intros b Hb E. apply NR. apply in_or_app. right. apply in_or_app. right. rewrite <- E. exact Hb.
Qed.

Lemma owned_blks : forall g b, In b (gz_owned g) -> In b (gz_blks g).
Proof. intros g b H. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H. Qed.




Lemma ranges_facts : forall g, gz_ranges g ->
  0 <= gz_have g < 2 ^ 32 /\ - 2 ^ 63 <= gz_pos g < 2 ^ 63 /\ - 2 ^ 63 <= gz_skip g < 2 ^ 63
  /\ (0 <= gz_skip g /\ 0 <= gz_pos g + gz_have g) /\ gz_pos g + gz_skip g + gz_have g <= GZ_OFF_MAX.
Proof.
  intros g (Rh & Rp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rsk & _ & _ & _ & _ & Rpb).
  exact (conj Rh (conj Rp (conj Rsk Rpb))).
Qed.

Lemma ranges_xfer : forall g h n q s, gz_ranges g -> gz_u32 h -> gz_s64 q -> gz_s64 s ->
  (0 <= s /\ 0 <= q + h) /\ q + s + h <= GZ_OFF_MAX ->
  gz_ranges (GzReadM.gz_set_xfer h n q s g).
Proof.
  intros g h n q s (Rh & Rp & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17
                    & Rsk & R19 & R20 & R21 & R22 & Rpb) Hh Hq Hs Hb.
  exact (conj Hh (conj Hq (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
           (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj Hs (conj R19 (conj R20 (conj R21
           (conj R22 Hb)))))))))))))))))))))).
Qed.

Lemma ranges_past : forall g v, gz_ranges g -> gz_s32 v -> gz_ranges (gz_set_past v g).
Proof.
  intros g v (Rh & Rp & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17
              & Rsk & R19 & R20 & R21 & R22 & Rpb) Hv.
  exact (conj Rh (conj Rp (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
           (conj R12 (conj Hv (conj R14 (conj R15 (conj R16 (conj R17 (conj Rsk (conj R19 (conj R20 (conj R21
           (conj R22 Rpb)))))))))))))))))))))).
Qed.

Lemma s64_skip_have : forall g, gz_ranges g ->
  SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g)) = gz_pos g + Z.min (gz_have g) (gz_skip g).
Proof.
  intros g Hr. pose proof (ranges_facts g Hr) as (H0 & P0 & S0 & (Sk & PH) & PB).
  apply GzUngetcInvP.s64_id. unfold GZ_OFF_MAX in PB. lia.
Qed.

Lemma ranges_skip_have : forall g, gz_ranges g -> gz_ranges (GzReadM.gz_skip_have_m g).
Proof.
  intros g Hr. pose proof (ranges_facts g Hr) as (H0 & P0 & S0 & (Sk & PH) & PB).
  pose proof (s64_skip_have g Hr) as Es.
  unfold GzReadM.gz_skip_have_m. cbv zeta. rewrite Es.
  apply (ranges_xfer g); [exact Hr| | | |]; unfold gz_u32, gz_s64; unfold GZ_OFF_MAX in *; lia.
Qed.

Lemma ranges_eofres : forall g, gz_ranges g ->
  gz_ranges (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g)).
Proof.
  intros g Hr. pose proof (ranges_facts g Hr) as (H0 & P0 & S0 & (Sk & PH) & PB).
  apply ranges_past; [| unfold gz_s32; lia].
  apply (ranges_xfer g); [exact Hr| | | |]; unfold gz_u32, gz_s64; unfold GZ_OFF_MAX in *; lia.
Qed.




Lemma ungetc_skip_have_le : forall g, gz_ranges g -> gz_skip g <= gz_have g ->
  GzReadM.gz_skip_have_m g
  = GzReadM.gz_set_xfer (gz_have g - gz_skip g) (gz_next g + gz_skip g) (gz_pos g + gz_skip g) 0 g.
Proof.
  intros g Hr H. pose proof (s64_skip_have g Hr) as Es.
  unfold GzReadM.gz_skip_have_m. cbv zeta. rewrite Es. rewrite Z.min_r by exact H. rewrite Z.sub_diag. reflexivity.
Qed.

Lemma ungetc_skip_have_gt : forall g, gz_ranges g -> gz_have g < gz_skip g ->
  GzReadM.gz_skip_have_m g
  = GzReadM.gz_set_xfer 0 (gz_next g + gz_have g) (gz_pos g + gz_have g) (gz_skip g - gz_have g) g.
Proof.
  intros g Hr H. pose proof (s64_skip_have g Hr) as Es.
  unfold GzReadM.gz_skip_have_m. cbv zeta. rewrite Es. rewrite Z.min_l by lia. rewrite Z.sub_diag. reflexivity.
Qed.

Lemma cells_push_gen : forall c g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  SysState.s64 (gz_pos g - 1) = gz_pos g - 1 ->
  gz_cells (GzRdOpsM.gz_push c g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = gz_cells (gz_set_past 0 (gz_set_x (gz_have g + 1) (gz_next g - 1) (gz_pos g - 1) g))
      pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2.
Proof. intros until zr2. intros E. unfold GzRdOpsM.gz_push. cbv zeta. rewrite E. reflexivity. Qed.

Lemma s64_dec : forall g, gz_ranges g -> SysState.s64 (gz_pos g - 1) = gz_pos g - 1.
Proof.
  intros g Hr. pose proof (ranges_facts g Hr) as (H0 & P0 & _ & (_ & PH) & _).
  apply GzUngetcInvP.s64_id. lia.
Qed.

Lemma ungetc_cells_push : forall c g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  gz_ranges g ->
  gz_cells (GzRdOpsM.gz_push c g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = gz_cells (gz_set_past 0 (gz_set_x (gz_have g + 1) (gz_next g - 1) (gz_pos g - 1) g))
      pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2.
Proof. intros until zr2. intros Hr. exact (cells_push_gen c g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (s64_dec g Hr)). Qed.

Lemma ungetc_cells_push_empty : forall c g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  gz_ranges g ->
  gz_cells (GzRdOpsM.gz_push_empty c g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = gz_cells (gz_set_past 0 (gz_set_x 1 (2 * gz_size g - 1) (gz_pos g - 1) g))
      pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2.
Proof.
  intros until zr2. intros Hr. pose proof (s64_dec g Hr) as E.
  unfold GzRdOpsM.gz_push_empty. cbv zeta. rewrite E. reflexivity.
Qed.

Lemma ungetc_cells_slide_push : forall c g (w n : nat) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  gz_ranges g -> gz_have g = Z.of_nat n -> 2 * gz_size g = Z.of_nat w -> (n <= w)%nat ->
  gz_cells (GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g)) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = gz_cells (gz_set_past 0 (gz_set_x (gz_have g + 1) (Z.of_nat (w - n) - 1) (gz_pos g - 1) g))
      pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2.
Proof.
  intros until zr2. intros Hr Hn Hw Hnw.
  rewrite (cells_push_gen c (GzRdOpsM.gz_slide g)) by exact (s64_dec g Hr).
  change (gz_have (GzRdOpsM.gz_slide g)) with (gz_have g).
  change (gz_next (GzRdOpsM.gz_slide g)) with (2 * gz_size g - gz_have g).
  change (gz_pos (GzRdOpsM.gz_slide g)) with (gz_pos g).
  rewrite Nat2Z.inj_sub by exact Hnw. rewrite <- Hn, <- Hw. reflexivity.
Qed.





Lemma push_self : forall c g, gz_self (GzRdOpsM.gz_push c g) = gz_self g. Proof. reflexivity. Qed.
Lemma push_path_blk : forall c g, gz_path_blk (GzRdOpsM.gz_push c g) = gz_path_blk g. Proof. reflexivity. Qed.
Lemma push_have : forall c g, gz_have (GzRdOpsM.gz_push c g) = gz_have g + 1. Proof. reflexivity. Qed.
Lemma push_next : forall c g, gz_next (GzRdOpsM.gz_push c g) = gz_next g - 1. Proof. reflexivity. Qed.
Lemma push_empty_self : forall c g, gz_self (GzRdOpsM.gz_push_empty c g) = gz_self g. Proof. reflexivity. Qed.
Lemma push_empty_path_blk : forall c g, gz_path_blk (GzRdOpsM.gz_push_empty c g) = gz_path_blk g.
Proof. reflexivity. Qed.
Lemma push_empty_have : forall c g, gz_have (GzRdOpsM.gz_push_empty c g) = 1. Proof. reflexivity. Qed.
Lemma push_empty_next : forall c g, gz_next (GzRdOpsM.gz_push_empty c g) = 2 * gz_size g - 1. Proof. reflexivity. Qed.
Lemma slide_self : forall g, gz_self (GzRdOpsM.gz_slide g) = gz_self g. Proof. reflexivity. Qed.
Lemma slide_path_blk : forall g, gz_path_blk (GzRdOpsM.gz_slide g) = gz_path_blk g. Proof. reflexivity. Qed.
Lemma slide_have : forall g, gz_have (GzRdOpsM.gz_slide g) = gz_have g. Proof. reflexivity. Qed.
Lemma slide_next : forall g, gz_next (GzRdOpsM.gz_slide g) = 2 * gz_size g - gz_have g. Proof. reflexivity. Qed.

Lemma same_rest_trans : forall g1 g2 g3, GzUngetcInvP.same_rest g1 g2 -> GzUngetcInvP.same_rest g2 g3 ->
  GzUngetcInvP.same_rest g1 g3.
Proof.
  intros g1 g2 g3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18
                   & A19 & A20 & A21 & A22 & A23)
                  (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18
                   & B19 & B20 & B21 & B22 & B23).
  exact (conj (eq_trans B1 A1) (conj (eq_trans B2 A2) (conj (eq_trans B3 A3) (conj (eq_trans B4 A4)
          (conj (eq_trans B5 A5) (conj (eq_trans B6 A6) (conj (eq_trans B7 A7) (conj (eq_trans B8 A8)
          (conj (eq_trans B9 A9) (conj (eq_trans B10 A10) (conj (eq_trans B11 A11) (conj (eq_trans B12 A12)
          (conj (eq_trans B13 A13) (conj (eq_trans B14 A14) (conj (eq_trans B15 A15) (conj (eq_trans B16 A16)
          (conj (eq_trans B17 A17) (conj (eq_trans B18 A18) (conj (eq_trans B19 A19) (conj (eq_trans B20 A20)
          (conj (eq_trans B21 A21) (conj (eq_trans B22 A22) (eq_trans B23 A23))))))))))))))))))))))).
Qed.

Lemma in_live_same : forall g g', GzUngetcInvP.same_rest g g' -> gz_in_live g' = gz_in_live g.
Proof.
  intros g g' (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Eni & Eai & _ & _).
  unfold gz_in_live. rewrite Eni, Eai. reflexivity.
Qed.

Lemma bufs_same : forall g g', GzUngetcInvP.same_rest g g' -> gz_bufs g' = gz_bufs g.
Proof. intros g g' (_ & _ & _ & Esz & _). unfold gz_bufs. rewrite Esz. reflexivity. Qed.




Lemma slide_push_out : forall c g bo os, gz_out g = Some (bo, os) ->
  gz_out (GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g))
  = Some (bo, GzUngetcInvP.put_list (2 * gz_size g - gz_have g - 1) c
                (GzUngetcInvP.slide_list (2 * gz_size g) (gz_have g) os)).
Proof.
  intros c g bo os Eo. rewrite GzUngetcInvP.push_out, GzUngetcInvP.slide_out, Eo, slide_next. reflexivity.
Qed.

Lemma slide_push_live : forall c g, gz_mode g = GZ_READ -> 0 <= gz_have g ->
  gz_out_live (GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g)) = (2 * gz_size g - gz_have g - 1, 2 * gz_size g).
Proof.
  intros c g Md H0.
  pose proof (same_rest_trans _ _ _ (GzUngetcInvP.slide_same g) (GzUngetcInvP.push_same c (GzRdOpsM.gz_slide g)))
    as (Emo & _).
  unfold gz_out_live. rewrite Emo, push_have, push_next, slide_have, slide_next, Md, Z.eqb_refl.
  replace (0 <? gz_have g + 1) with true by (symmetry; apply Z.ltb_lt; lia).
  f_equal. lia.
Qed.

Lemma push_live : forall c g, gz_mode g = GZ_READ -> 0 <= gz_have g ->
  gz_out_live (GzRdOpsM.gz_push c g) = (gz_next g - 1, gz_next g + gz_have g).
Proof.
  intros c g Md H0. pose proof (GzUngetcInvP.push_same c g) as (Emo & _).
  unfold gz_out_live. rewrite Emo, push_have, push_next, Md, Z.eqb_refl.
  replace (0 <? gz_have g + 1) with true by (symmetry; apply Z.ltb_lt; lia).
  f_equal. lia.
Qed.

Lemma push_empty_live : forall c g, gz_mode g = GZ_READ ->
  gz_out_live (GzRdOpsM.gz_push_empty c g) = (2 * gz_size g - 1, 2 * gz_size g).
Proof.
  intros c g Md. pose proof (GzUngetcInvP.push_empty_same c g) as (Emo & _).
  unfold gz_out_live. rewrite Emo, push_empty_have, push_empty_next, Md, Z.eqb_refl. cbn [Z.ltb Z.compare].
  f_equal. lia.
Qed.


Lemma slide_live_bytes : forall (m : mem) L bo os oa o (w n : nat),
  buf_ok DUSImg.psegsUS m L (Some (bo, os)) oa 0 (Z.of_nat n) -> rw_cells DUSImg.psegsUS m oa [CB w o] ->
  Z.of_nat (length os) = Z.of_nat w -> (n <= w)%nat ->
  firstn n o = zbytes (firstn n os).
Proof.
  intros m L bo os oa o w n (_ & _ & _ & j1 & j2 & Hcb) Hold Los Hnw.
  destruct Hcb as [[Hwf Hby] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Lj1 & LX & Lj2 & _).
  destruct Hold as [[Hwo Hbo] _]. cbn [cells_wf cell_wf] in Hwo. destruct Hwo as (Lo1 & _).
  cbn [cells_bytes cbytes] in Hby, Hbo. rewrite !app_nil_r in Hby, Hbo.
  destruct j1 as [|x j1]; [|cbn in Lj1; lia]. cbn [app] in Hby.
  pose proof (bytes_at_det m oa _ _ Hbo Hby ltac:(rewrite length_app; lia)) as Eob.
  rewrite Eob. unfold zbytes, gz_slice. rewrite Z.sub_0_r. cbn [Z.to_nat skipn]. rewrite Nat2Z.id.
  rewrite firstn_app, length_map, length_firstn.
  replace (n - Nat.min n (length os))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
  apply firstn_all2. rewrite length_map, length_firstn. lia.
Qed.


Lemma buf_slide_push : forall (m m' : mem) L bo os oa ko o c (w n : nat),
  L bo = Some ko -> blk_addr ko = oa -> Z.of_nat (length os) <= blk_size ko ->
  Z.of_nat (length os) = Z.of_nat w -> (0 < n)%nat -> (n < w)%nat ->
  firstn n o = zbytes (firstn n os) -> rw_cells DUSImg.psegsUS m oa [CB w o] ->
  rw_cells DUSImg.psegsUS m' oa [CB w (firstn (w - n - 1) o ++ [Z_to_bv 8 c] ++ firstn n o)] ->
  buf_ok DUSImg.psegsUS m' L
    (Some (bo, GzUngetcInvP.put_list (Z.of_nat w - Z.of_nat n - 1) c (GzUngetcInvP.slide_list (Z.of_nat w) (Z.of_nat n) os)))
    oa (Z.of_nat w - Z.of_nat n - 1) (Z.of_nat w).
Proof.
  intros m m' L bo os oa ko o c w n Lo HA Hn Los H0 Hnw Fo Hold Hnew.
  pose proof Hold as [[Hwo _] _]. cbn [cells_wf cell_wf] in Hwo. destruct Hwo as (Lo1 & _).
  pose proof (GzUngetcInvP.slide_list_len (Z.of_nat w) (Z.of_nat n) os ltac:(lia) Los) as LS.
  pose proof (GzUngetcInvP.put_list_len (Z.of_nat w - Z.of_nat n - 1) c
                (GzUngetcInvP.slide_list (Z.of_nat w) (Z.of_nat n) os) ltac:(lia)) as LP.
  unfold buf_ok. cbv beta iota. split; [exists ko; split; [exact Lo|]; split; [exact HA| lia]|].
  split; [lia|]. split; [lia|].
  exists (firstn (w - n - 1) o), [].
  rewrite (slice_put _ c _ (Z.of_nat w)) by lia.
  replace (Z.of_nat w - Z.of_nat n - 1 + 1) with (Z.of_nat w - Z.of_nat n) by lia.
  rewrite (slice_slide (Z.of_nat w) (Z.of_nat n) os) by lia. rewrite Nat2Z.id.
  unfold zbytes. cbn [map]. rewrite zbv8_mod.
  apply (InitMem.rw_cells_recast DUSImg.psegsUS m' oa _ _ Hnew).
  - cbn [cells_wf cell_wf length]. rewrite length_firstn, length_map, length_firstn. repeat split; lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite Fo. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.




Section UngetcRep.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME DUSImg.psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME DUSImg.psegsUS gz_infrep.



  Lemma gzrest_outw : forall (m m' : mem) L p g g' pa ma ia oa bo os os' ko (Wr : Z -> Prop),
    gzrest DUSImg.psegsUS gz_defrep gz_infrep m L p g pa ma ia oa -> gz_apart L g p -> Frame.wmono DUSImg.psegsUS m m' ->
    NoDup (gz_blks g) ->
    (forall b1 b2 k1 k2, In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 -> L b1 = Some k1 -> L b2 = Some k2 ->
       blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1) ->
    gz_out g = Some (bo, os) -> L bo = Some ko ->
    (forall a, Wr a -> blk_addr ko <= a < blk_addr ko + blk_size ko) ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> ~ Wr a ->
       m' (wa a) = m (wa a)) ->
    gz_path_blk g' = gz_path_blk g -> gz_path g' = gz_path g -> gz_msg g' = gz_msg g -> gz_err g' = gz_err g ->
    gz_in g' = gz_in g -> gz_out g' = Some (bo, os') -> gz_size g' = gz_size g -> gz_in_live g' = gz_in_live g ->
    gz_strm g' = gz_strm g ->
    buf_ok DUSImg.psegsUS m' L (Some (bo, os')) oa (fst (gz_out_live g')) (snd (gz_out_live g')) ->
    gzrest DUSImg.psegsUS gz_defrep gz_infrep m' L p g' pa ma ia oa.
  Proof using FDH FIH.
    intros m m' L p g g' pa ma ia oa bo os os' ko Wr (Hpb & Hpc & Hmsg & Hbuf & Hst) Hap WM ND DJ Eo Lo WI FR
           E1 E2 E3 E4 E5 E6 E7 E8 E9 HO.
    destruct (blks_not_out g bo os ND Eo) as (NP & NI & NM & NS).
    assert (Iob : In bo (gz_owned g)) by exact (in_owned_out g bo os Eo).
    assert (AW : forall b k a, In b (gz_owned g) -> b <> bo -> L b = Some k ->
                 blk_addr k <= a < blk_addr k + blk_size k -> m' (wa a) = m (wa a)).
    { intros b k a Hb Hne Hk Hr. apply FR.
      - right. exists b, k. split; [exact Hb|]. split; [exact Hk| exact Hr].
      - pose proof (Hap b k Hb Hk). unfold gz_state_w. lia.
      - intros W. pose proof (WI a W).
        pose proof (DJ b bo k ko (owned_blks g b Hb) (owned_blks g bo Iob) Hne Hk Lo). lia. }
    unfold gzrest, msg_ok, gz_bufs, gz_strm_ok in *.
    rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9.
    split; [exact Hpb|]. split.
    { destruct Hpb as (k & Hk & HA & Hn). apply (rw_cells_agree DUSImg.psegsUS m m' pa _ Hpc WM). intros a Hr.
      apply (AW _ k a (in_owned_path g) NP Hk). cbn [cells_size csize] in Hr. lia. }
    split.
    { destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
      destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc). split; [exact He|]. split; [exists k; auto|].
      apply (rw_cells_agree DUSImg.psegsUS m m' ma _ Hc WM). intros a Hr.
      apply (AW b k a (in_owned_msg g b s Em) (NM b s eq_refl) Hk). cbn [cells_size csize] in Hr. lia. }
    split.
    { intros Hb. destruct (Hbuf Hb) as [Hi _]. split; [|exact HO].
      apply (buf_ok_agree DUSImg.psegsUS m m' L _ _ _ _ Hi WM). intros b s k a E Hk Hr.
      exact (AW b k a (in_owned_in g b s E) (NI b s E) Hk Hr). }
    { destruct (gz_strm g) as [|z ds|z st] eqn:Es; [exact I| |].
      - destruct Hst as [Hd Hk]. split; [|exact Hk].
        apply (FDH m m' L L (p + 136) z ds Hd); [intros; reflexivity| exact WM|].
        intros a [Hz|(b & k & Hb & Hk2 & Hr)].
        + apply FR; [left; unfold gz_zs_kept in Hz; lia| unfold gz_zs_kept, gz_state_w in *; lia|].
          intros W. pose proof (WI a W). pose proof (Hap bo ko Iob Lo). unfold gz_zs_kept in Hz. lia.
        + assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
          exact (AW b k a (in_owned_strm g b Ho) (NS b Hb) Hk2 Hr).
      - apply (FIH m m' L L (p + 136) z st Hst); [intros; reflexivity| exact WM|].
        intros a [Hz|(b & k & Hb & Hk2 & Hr)].
        + apply FR; [left; unfold gz_zs_kept in Hz; lia| unfold gz_zs_kept, gz_state_w in *; lia|].
          intros W. pose proof (WI a W). pose proof (Hap bo ko Iob Lo). unfold gz_zs_kept in Hz. lia.
        + assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
          exact (AW b k a (in_owned_strm g b Ho) (NS b Hb) Hk2 Hr). }
  Qed.




  Lemma ungetc_rep_skip_have : forall (m m' : mem) L p g (pa ma ia oa nx nx' st jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m L p g -> gz_mode g = GZ_READ ->
    rw_cells DUSImg.psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    rw_cells DUSImg.psegsUS m' p (gz_cells (GzReadM.gz_skip_have_m g) pa ma ia oa nx' st jk hw ef rs fn ni no ao
                                   pad1 pad2 zr1 zr2) ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
    Frame.wmono DUSImg.psegsUS m m' ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m' L p (GzReadM.gz_skip_have_m g).
  Proof using FDH FIH.
    intros until zr2. intros Hrep Md Hc Hc' FR WM.
    destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3
                      & q4 & Hs & Hc0 & _ & _ & _ & _ & Hr & Hrest & Hbn & Hmd & Hap).
    destruct (tuple_agree m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 pa0 ma0 ia0 oa0 nx0 st0 jk0
                hw0 ef0 rs0 fn0 ni0 no0 ao0 q1 q2 q3 q4 Hc Hc0) as (Ep & Em & Ei & Eo).
    destruct (cells_pads m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (L1 & L2 & L3 & L4).
    rewrite (cells_rebase _ pa ma ia oa pa0 ma0 ia0 oa0 nx' st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Ep Em Ei Eo)
      in Hc'.
    pose proof (ranges_facts g Hr) as (H0 & _ & _ & (Sk & _) & _).
    pose proof (GzStateRebuildP.gzrest_munch_fp DUSImg.psegsUS gz_defrep gz_infrep m m' L p g pa0 ma0 ia0 oa0 FDH FIH
                  Hrest Hap WM FR) as R'.
    assert (W : gz_win_in (gz_out_live g) (gz_out_live (GzReadM.gz_skip_have_m g))).
    { unfold gz_win_in, gz_out_live, GzReadM.gz_skip_have_m, GzReadM.gz_set_xfer. cbv zeta.
      change (gz_mode (gz_set_skip (gz_skip g - Z.min (gz_have g) (gz_skip g))
                (gz_set_x (gz_have g - Z.min (gz_have g) (gz_skip g)) (gz_next g + Z.min (gz_have g) (gz_skip g))
                   (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))) g))) with (gz_mode g).
      change (gz_have (gz_set_skip (gz_skip g - Z.min (gz_have g) (gz_skip g))
                (gz_set_x (gz_have g - Z.min (gz_have g) (gz_skip g)) (gz_next g + Z.min (gz_have g) (gz_skip g))
                   (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))) g)))
        with (gz_have g - Z.min (gz_have g) (gz_skip g)).
      change (gz_next (gz_set_skip (gz_skip g - Z.min (gz_have g) (gz_skip g))
                (gz_set_x (gz_have g - Z.min (gz_have g) (gz_skip g)) (gz_next g + Z.min (gz_have g) (gz_skip g))
                   (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))) g)))
        with (gz_next g + Z.min (gz_have g) (gz_skip g)).
      rewrite Md, Z.eqb_refl.
      destruct (Z.ltb_spec 0 (gz_have g)) as [Hp|Hp];
        destruct (Z.ltb_spec 0 (gz_have g - Z.min (gz_have g) (gz_skip g))) as [Hq|Hq]; cbn [fst snd];
        first [left; reflexivity | right; lia]. }
    exists pa0, ma0, ia0, oa0, nx', st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split; [exact Hc'|]. do 4 (split; [assumption|]). split; [exact (ranges_skip_have g Hr)|].
    split.
    { exact (gzrest_rewin_out DUSImg.psegsUS gz_defrep gz_infrep m' L p g (GzReadM.gz_skip_have_m g) pa0 ma0 ia0 oa0 R'
               eq_refl eq_refl eq_refl
               eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl W). }
    split; [exact Hbn|]. split; [exact Hmd|]. exact Hap.
  Qed.




  Lemma ungetc_rep_eofres : forall (m m' : mem) L p g (pa ma ia oa nx nx' st jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m L p g ->
    rw_cells DUSImg.psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    rw_cells DUSImg.psegsUS m' p (gz_cells (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g))
                                   pa ma ia oa nx' st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
    Frame.wmono DUSImg.psegsUS m m' ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m' L p
      (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g)).
  Proof using FDH FIH.
    intros until zr2. intros Hrep Hc Hc' FR WM.
    destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3
                      & q4 & Hs & Hc0 & _ & _ & _ & _ & Hr & Hrest & Hbn & Hmd & Hap).
    destruct (tuple_agree m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 pa0 ma0 ia0 oa0 nx0 st0 jk0
                hw0 ef0 rs0 fn0 ni0 no0 ao0 q1 q2 q3 q4 Hc Hc0) as (Ep & Em & Ei & Eo).
    destruct (cells_pads m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (L1 & L2 & L3 & L4).
    rewrite (cells_rebase _ pa ma ia oa pa0 ma0 ia0 oa0 nx' st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Ep Em Ei Eo)
      in Hc'.
    pose proof (GzStateRebuildP.gzrest_munch_fp DUSImg.psegsUS gz_defrep gz_infrep m m' L p g pa0 ma0 ia0 oa0 FDH FIH
                  Hrest Hap WM FR) as R'.
    exists pa0, ma0, ia0, oa0, nx', st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split; [exact Hc'|]. do 4 (split; [assumption|]). split; [exact (ranges_eofres g Hr)|].
    split; [exact R'|]. split; [exact Hbn|]. split; [exact Hmd|]. exact Hap.
  Qed.




  Lemma ungetc_rep_push_empty : forall (m m' : mem) L p g (c : Z) (pa ma ia oa nx nx' st jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m L p g ->
    0 <= c < 2147483648 -> GzUngetcInvP.INV g -> 0 < gz_size g -> gz_have g = 0 ->
    rw_cells DUSImg.psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    rw_cells DUSImg.psegsUS m' p (gz_cells (GzRdOpsM.gz_push_empty c g) pa ma ia oa nx' st jk hw ef rs fn ni no ao
                                   pad1 pad2 zr1 zr2) ->
    0 <= oa -> rw_cells DUSImg.psegsUS m' (oa + 2 * gz_size g - 1) [C1 (Z_to_bv 8 c)] ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> a <> oa + 2 * gz_size g - 1 ->
       m' (wa a) = m (wa a)) ->
    Frame.wmono DUSImg.psegsUS m m' ->
    NoDup (gz_blks g) ->
    (forall b1 b2 k1 k2, In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 -> L b1 = Some k1 -> L b2 = Some k2 ->
       blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m' L p (GzRdOpsM.gz_push_empty c g).
  Proof using FDH FIH.
    intros until zr2. intros Hrep Hcr INV HS HH Hc Hc' HO0 Hbyte FR WM ND DJ.
    destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3
                      & q4 & Hs & Hc0 & _ & _ & _ & _ & Hr & Hrest & Hbn & Hmd & Hap).
    destruct (tuple_agree m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 pa0 ma0 ia0 oa0 nx0 st0 jk0
                hw0 ef0 rs0 fn0 ni0 no0 ao0 q1 q2 q3 q4 Hc Hc0) as (Ep & Em & Ei & Eo).
    destruct (cells_pads m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (L1 & L2 & L3 & L4).
    rewrite (cells_rebase _ pa ma ia oa pa0 ma0 ia0 oa0 nx' st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Ep Em Ei Eo)
      in Hc'.
    pose proof (GzUngetcInvP.inv_facts g INV) as (_ & _ & Szb & Bf & _ & _).
    assert (Md : gz_mode g = GZ_READ) by exact (proj1 (proj1 INV)).
    destruct Bf as [(Z0 & _) | (_ & bo & os & Eo' & Los)]; [lia|].
    assert (Hb1 : gz_bufs g = true) by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq _ _)) by lia; reflexivity).
    pose proof Hrest as (_ & _ & _ & Hbuf & _). destruct (Hbuf Hb1) as [_ Ho]. rewrite Eo' in Ho.
    assert (OLg : gz_out_live g = (0, 0))
      by (unfold gz_out_live; rewrite Md, Z.eqb_refl, HH; reflexivity).
    rewrite OLg in Ho. cbn [fst snd] in Ho.
    pose proof Ho as ((ko & Lo & HA & Hn) & _ & _ & j1 & j2 & Hcb).
    pose proof (rw_cells_bound DUSImg.psegsUS _ _ _ Hcb) as [B0 B1]. cbn [cells_size csize] in B1.
    pose proof (rw_cells_bound DUSImg.psegsUS _ _ _ Hbyte) as [C0 C1]. cbn [cells_size csize] in C1.
    assert (Eoa : oa = oa0) by (apply zbv_inj; [lia| lia| exact Eo]). subst oa.
    assert (HOn : buf_ok DUSImg.psegsUS m' L (Some (bo, GzUngetcInvP.put_list (2 * gz_size g - 1) c os)) oa0
                    (2 * gz_size g - 1) (2 * gz_size g)).
    { apply (buf_put_front m m' L bo os oa0 (2 * gz_size g) (2 * gz_size g - 1) (2 * gz_size g) c
               (buf_empty_move m L bo os oa0 (2 * gz_size g) Ho ltac:(lia))); [lia| lia| exact WM| |].
      - intros a Ha Hne. apply FR.
        + right. exists bo, ko. split; [exact (in_owned_out g bo os Eo')|]. split; [exact Lo| lia].
        + pose proof (Hap bo ko (in_owned_out g bo os Eo') Lo). unfold gz_state_w. lia.
        + lia.
      - replace (oa0 + (2 * gz_size g - 1)) with (oa0 + 2 * gz_size g - 1) by lia. exact Hbyte. }
    pose proof (GzUngetcInvP.push_empty_same c g) as SR.
    pose proof SR as (Emo & _ & Epa & Esz & _ & Ein & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Eer & Ems & _ & _ & _
                      & Etr).
    assert (Eout : gz_out (GzRdOpsM.gz_push_empty c g) = Some (bo, GzUngetcInvP.put_list (2 * gz_size g - 1) c os))
      by (rewrite GzUngetcInvP.push_empty_out, Eo'; reflexivity).
    assert (HOn' : buf_ok DUSImg.psegsUS m' L (Some (bo, GzUngetcInvP.put_list (2 * gz_size g - 1) c os)) oa0
                     (fst (gz_out_live (GzRdOpsM.gz_push_empty c g))) (snd (gz_out_live (GzRdOpsM.gz_push_empty c g))))
      by (rewrite (push_empty_live c g Md); exact HOn).
    exists pa0, ma0, ia0, oa0, nx', st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [rewrite push_empty_self; exact Hs|]. split; [exact Hc'|]. do 4 (split; [assumption|]). split.
    { pose proof (GzUngetcInvP.ungetc_inv_push_empty c g Hcr INV HS HH) as I2.
      exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 I2)))))). }
    split.
    { refine (gzrest_outw m m' L p g (GzRdOpsM.gz_push_empty c g) pa0 ma0 ia0 oa0 bo os
               (GzUngetcInvP.put_list (2 * gz_size g - 1) c os) ko
               (fun a => a = oa0 + 2 * gz_size g - 1) Hrest Hap WM ND DJ Eo' Lo _ _ (push_empty_path_blk c g) Epa Ems Eer
               Ein Eout Esz (in_live_same _ _ SR) Etr HOn').
      - intros a E. lia.
      - intros a Ha1 Ha2 Ha3. exact (FR a Ha1 Ha2 Ha3). }
    split.
    { intros E. exfalso. rewrite (bufs_same _ _ SR) in E. congruence. }
    split; [left; rewrite Emo; exact Md|].
    unfold gz_apart, gz_owned. rewrite GzUngetcInvP.ungetc_blks_push_empty. exact Hap.
  Qed.

  Lemma ungetc_rep_push : forall (m m' : mem) L p g (c : Z) (pa ma ia oa nx nx' st jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m L p g ->
    0 <= c < 2147483648 -> GzUngetcInvP.INV g -> 0 < gz_have g < 2 * gz_size g -> 0 < gz_next g ->
    rw_cells DUSImg.psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    rw_cells DUSImg.psegsUS m' p (gz_cells (GzRdOpsM.gz_push c g) pa ma ia oa nx' st jk hw ef rs fn ni no ao
                                   pad1 pad2 zr1 zr2) ->
    0 <= oa -> rw_cells DUSImg.psegsUS m' (oa + gz_next g - 1) [C1 (Z_to_bv 8 c)] ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> a <> oa + gz_next g - 1 ->
       m' (wa a) = m (wa a)) ->
    Frame.wmono DUSImg.psegsUS m m' ->
    NoDup (gz_blks g) ->
    (forall b1 b2 k1 k2, In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 -> L b1 = Some k1 -> L b2 = Some k2 ->
       blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m' L p (GzRdOpsM.gz_push c g).
  Proof using FDH FIH.
    intros until zr2. intros Hrep Hcr INV HH HN Hc Hc' HO0 Hbyte FR WM ND DJ.
    destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3
                      & q4 & Hs & Hc0 & _ & _ & _ & _ & Hr & Hrest & Hbn & Hmd & Hap).
    destruct (tuple_agree m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 pa0 ma0 ia0 oa0 nx0 st0 jk0
                hw0 ef0 rs0 fn0 ni0 no0 ao0 q1 q2 q3 q4 Hc Hc0) as (Ep & Em & Ei & Eo).
    destruct (cells_pads m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (L1 & L2 & L3 & L4).
    rewrite (cells_rebase _ pa ma ia oa pa0 ma0 ia0 oa0 nx' st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Ep Em Ei Eo)
      in Hc'.
    pose proof (GzUngetcInvP.inv_facts g INV) as (_ & Hx & Szb & Bf & _ & _).
    assert (Md : gz_mode g = GZ_READ) by exact (proj1 (proj1 INV)).
    destruct (Hx ltac:(lia)) as [_ HNH].
    destruct Bf as [(Z0 & _) | (_ & bo & os & Eo' & Los)]; [lia|].
    assert (Hb1 : gz_bufs g = true) by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq _ _)) by lia; reflexivity).
    pose proof Hrest as (_ & _ & _ & Hbuf & _). destruct (Hbuf Hb1) as [_ Ho]. rewrite Eo' in Ho.
    assert (OLg : gz_out_live g = (gz_next g, gz_next g + gz_have g)).
    { unfold gz_out_live. rewrite Md, Z.eqb_refl.
      replace (0 <? gz_have g) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    rewrite OLg in Ho. cbn [fst snd] in Ho.
    pose proof Ho as ((ko & Lo & HA & Hn) & _ & _ & j1 & j2 & Hcb).
    pose proof (rw_cells_bound DUSImg.psegsUS _ _ _ Hcb) as [B0 B1]. cbn [cells_size csize] in B1.
    pose proof (rw_cells_bound DUSImg.psegsUS _ _ _ Hbyte) as [C0 C1]. cbn [cells_size csize] in C1.
    assert (Eoa : oa = oa0) by (apply zbv_inj; [lia| lia| exact Eo]). subst oa.
    assert (HOn : buf_ok DUSImg.psegsUS m' L (Some (bo, GzUngetcInvP.put_list (gz_next g - 1) c os)) oa0
                    (gz_next g - 1) (gz_next g + gz_have g)).
    { apply (buf_put_front m m' L bo os oa0 (gz_next g) (gz_next g - 1) (gz_next g + gz_have g) c Ho);
        [lia| lia| exact WM| |].
      - intros a Ha Hne. apply FR.
        + right. exists bo, ko. split; [exact (in_owned_out g bo os Eo')|]. split; [exact Lo| lia].
        + pose proof (Hap bo ko (in_owned_out g bo os Eo') Lo). unfold gz_state_w. lia.
        + lia.
      - replace (oa0 + (gz_next g - 1)) with (oa0 + gz_next g - 1) by lia. exact Hbyte. }
    assert (OLh : gz_out_live (GzRdOpsM.gz_push c g) = (gz_next g - 1, gz_next g + gz_have g)).
    { exact (push_live c g Md ltac:(lia)). }
    pose proof (GzUngetcInvP.push_same c g) as SR.
    pose proof SR as (Emo & _ & Epa & Esz & _ & Ein & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Eer & Ems & _ & _ & _
                      & Etr).
    assert (Eout : gz_out (GzRdOpsM.gz_push c g) = Some (bo, GzUngetcInvP.put_list (gz_next g - 1) c os))
      by (rewrite GzUngetcInvP.push_out, Eo'; reflexivity).
    assert (HOn' : buf_ok DUSImg.psegsUS m' L (Some (bo, GzUngetcInvP.put_list (gz_next g - 1) c os)) oa0
                     (fst (gz_out_live (GzRdOpsM.gz_push c g))) (snd (gz_out_live (GzRdOpsM.gz_push c g))))
      by (rewrite OLh; exact HOn).
    exists pa0, ma0, ia0, oa0, nx', st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [rewrite push_self; exact Hs|]. split; [exact Hc'|]. do 4 (split; [assumption|]). split.
    { pose proof (GzUngetcInvP.ungetc_inv_push c g Hcr INV HH HN) as I2.
      exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 I2)))))). }
    split.
    { refine (gzrest_outw m m' L p g (GzRdOpsM.gz_push c g) pa0 ma0 ia0 oa0 bo os
               (GzUngetcInvP.put_list (gz_next g - 1) c os) ko
               (fun a => a = oa0 + gz_next g - 1) Hrest Hap WM ND DJ Eo' Lo _ _ (push_path_blk c g) Epa Ems Eer
               Ein Eout Esz (in_live_same _ _ SR) Etr HOn').
      - intros a E. lia.
      - intros a Ha1 Ha2 Ha3. exact (FR a Ha1 Ha2 Ha3). }
    split.
    { intros E. exfalso. rewrite (bufs_same _ _ SR) in E. congruence. }
    split; [left; rewrite Emo; exact Md|].
    unfold gz_apart, gz_owned. rewrite GzUngetcInvP.ungetc_blks_push. exact Hap.
  Qed.

  Lemma ungetc_rep_slide_push : forall (m m' : mem) L p g (c : Z) (o : list byte) (w n : nat)
      (pa ma ia oa nx nx' st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m L p g ->
    0 <= c < 2147483648 -> GzUngetcInvP.INV g -> 0 < gz_have g < 2 * gz_size g -> gz_next g = 0 ->
    gz_have g = Z.of_nat n -> 2 * gz_size g = Z.of_nat w ->
    rw_cells DUSImg.psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    rw_cells DUSImg.psegsUS m' p (gz_cells (GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g)) pa ma ia oa nx' st jk hw ef rs fn
                                   ni no ao pad1 pad2 zr1 zr2) ->
    0 <= oa -> rw_cells DUSImg.psegsUS m oa [CB w o] ->
    rw_cells DUSImg.psegsUS m' oa [CB w (firstn (w - n - 1) o ++ [Z_to_bv 8 c] ++ firstn n o)] ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> ~ (oa <= a < oa + Z.of_nat w) ->
       m' (wa a) = m (wa a)) ->
    Frame.wmono DUSImg.psegsUS m m' ->
    NoDup (gz_blks g) ->
    (forall b1 b2 k1 k2, In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 -> L b1 = Some k1 -> L b2 = Some k2 ->
       blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m' L p (GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g)).
  Proof using FDH FIH.
    intros until zr2. intros Hrep Hcr INV HH HN0 Hnn Hww Hc Hc' HO0 Hold Hnew FR WM ND DJ.
    destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3
                      & q4 & Hs & Hc0 & _ & _ & _ & _ & Hr & Hrest & Hbn & Hmd & Hap).
    destruct (tuple_agree m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 pa0 ma0 ia0 oa0 nx0 st0 jk0
                hw0 ef0 rs0 fn0 ni0 no0 ao0 q1 q2 q3 q4 Hc Hc0) as (Ep & Em & Ei & Eo).
    destruct (cells_pads m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (L1 & L2 & L3 & L4).
    rewrite (cells_rebase _ pa ma ia oa pa0 ma0 ia0 oa0 nx' st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Ep Em Ei Eo)
      in Hc'.
    pose proof (GzUngetcInvP.inv_facts g INV) as (_ & Hx & Szb & Bf & _ & _).
    assert (Md : gz_mode g = GZ_READ) by exact (proj1 (proj1 INV)).
    destruct Bf as [(Z0 & _) | (_ & bo & os & Eo' & Los)]; [lia|].
    assert (Hb1 : gz_bufs g = true) by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq _ _)) by lia; reflexivity).
    pose proof Hrest as (_ & _ & _ & Hbuf & _). destruct (Hbuf Hb1) as [_ Ho]. rewrite Eo' in Ho.
    assert (OLg : gz_out_live g = (0, gz_have g)).
    { unfold gz_out_live. rewrite Md, Z.eqb_refl, HN0.
      replace (0 <? gz_have g) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    rewrite OLg in Ho. cbn [fst snd] in Ho.
    pose proof Ho as ((ko & Lo & HA & Hn) & _ & _ & j1 & j2 & Hcb).
    pose proof (rw_cells_bound DUSImg.psegsUS _ _ _ Hcb) as [B0 B1]. cbn [cells_size csize] in B1.
    pose proof (rw_cells_bound DUSImg.psegsUS _ _ _ Hold) as [C0 C1]. cbn [cells_size csize] in C1.
    assert (Eoa : oa = oa0) by (apply zbv_inj; [lia| lia| exact Eo]). subst oa.
    rewrite Hnn in Ho.
    assert (Fo : firstn n o = zbytes (firstn n os))
      by exact (slide_live_bytes m L bo os oa0 o w n Ho Hold ltac:(lia) ltac:(lia)).
    pose proof (slide_push_out c g bo os Eo') as Ow.
    pose proof (slide_push_live c g Md ltac:(lia)) as OLh.
    assert (HOn : buf_ok DUSImg.psegsUS m' L (Some (bo, GzUngetcInvP.put_list (2 * gz_size g - gz_have g - 1) c
                                                     (GzUngetcInvP.slide_list (2 * gz_size g) (gz_have g) os)))
                    oa0 (2 * gz_size g - gz_have g - 1) (2 * gz_size g)).
    { rewrite Hww, Hnn.
      exact (buf_slide_push m m' L bo os oa0 ko o c w n Lo HA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fo Hold Hnew). }
    pose proof (same_rest_trans _ _ _ (GzUngetcInvP.slide_same g) (GzUngetcInvP.push_same c (GzRdOpsM.gz_slide g)))
      as SR.
    pose proof SR as (Emo & _ & Epa & Esz & _ & Ein & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Eer & Ems & _ & _ & _
                      & Etr).
    assert (HOn' : buf_ok DUSImg.psegsUS m' L (Some (bo, GzUngetcInvP.put_list (2 * gz_size g - gz_have g - 1) c
                                                      (GzUngetcInvP.slide_list (2 * gz_size g) (gz_have g) os))) oa0
                     (fst (gz_out_live (GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g))))
                     (snd (gz_out_live (GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g)))))
      by (rewrite OLh; exact HOn).
    exists pa0, ma0, ia0, oa0, nx', st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [rewrite push_self, slide_self; exact Hs|]. split; [exact Hc'|]. do 4 (split; [assumption|]). split.
    { pose proof (GzUngetcInvP.ungetc_inv_slide_push c g Hcr INV HH HN0) as I2.
      exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 I2)))))). }
    split.
    { refine (gzrest_outw m m' L p g (GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g)) pa0 ma0 ia0 oa0 bo os
               (GzUngetcInvP.put_list (2 * gz_size g - gz_have g - 1) c
                  (GzUngetcInvP.slide_list (2 * gz_size g) (gz_have g) os)) ko
               (fun a => oa0 <= a < oa0 + Z.of_nat w) Hrest Hap WM ND DJ Eo' Lo _ _
               (eq_trans (push_path_blk c (GzRdOpsM.gz_slide g)) (slide_path_blk g)) Epa Ems Eer Ein Ow Esz
               (in_live_same _ _ SR) Etr HOn').
      - intros a E. lia.
      - intros a Ha1 Ha2 Ha3. exact (FR a Ha1 Ha2 Ha3). }
    split.
    { intros E. exfalso. rewrite (bufs_same _ _ SR) in E. congruence. }
    split; [left; rewrite Emo; exact Md|].
    unfold gz_apart, gz_owned. rewrite GzUngetcInvP.ungetc_blks_push, GzUngetcInvP.ungetc_blks_slide. exact Hap.
  Qed.
End UngetcRep.
