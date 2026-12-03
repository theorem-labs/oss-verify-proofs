(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel DSLayout SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
 
 

Lemma grfu_wa_bv : forall x : word, wa (bv_unsigned x) = x.
Proof.
  intros x. unfold wa. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

 
Lemma grfu_wr_at_agree : forall segs (m m' : mem) A n, wr_at segs m A n ->
  (forall x, A <= x < A + n -> m' (wa x) = m (wa x)) -> wr_at segs m' A n.
Proof.
  intros segs m m' A n (H0 & H1 & H) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  pose proof (H i Hi) as W. unfold wview in *. rewrite (AG (A + i)) by lia. exact W.
Qed.

Lemma grfu_bytes_at_agree : forall segs (m m' : mem) A bs, bytes_at segs m A bs ->
  (forall x, A <= x < A + Z.of_nat (length bs) -> m' (wa x) = m (wa x)) -> bytes_at segs m' A bs.
Proof.
  intros segs m m' A bs (H0 & H1 & H) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  rewrite <- (H i Hi). unfold mrd. rewrite (AG (A + Z.of_nat i)) by lia. reflexivity.
Qed.

Lemma grfu_rw_cells_agree : forall segs (m m' : mem) A cs, rw_cells segs m A cs ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> m' (wa x) = m (wa x)) -> rw_cells segs m' A cs.
Proof.
  intros segs m m' A cs [[Hwf Hb] Hw] AG. split; [split; [exact Hwf|]|].
  - apply (grfu_bytes_at_agree segs m m' A _ Hb). intros x Hx. apply AG.
    rewrite cells_bytes_length in Hx by exact Hwf. exact Hx.
  - exact (grfu_wr_at_agree segs m m' A _ Hw AG).
Qed.

Lemma grfu_cell_agree : forall segs (m m' : mem) a w v, MemRel.cell segs m a w v ->
  (forall x, a <= x < a + Z.of_nat w -> m' (wa x) = m (wa x)) -> 0 <= a -> a + Z.of_nat w <= 2^64 ->
  MemRel.cell segs m' a w v.
Proof.
  intros segs m m' a w v C AG A0 A1. unfold MemRel.cell in *. rewrite <- C.
  destruct w as [|w']; [reflexivity|].
  pose proof (SymEx2Expr.u_zw_small a ltac:(lia)) as U.
  apply PropExec.rdn_ext; rewrite U; [exact A1|].
  intros x Hx. rewrite <- (grfu_wa_bv x). apply AG. exact Hx.
Qed.

Lemma grfu_cells_agree_in : forall segs (m m' : mem) P st w n f lo len,
  MemRel.cells segs m P st w n f -> (forall x, lo <= x < lo + len -> m' (wa x) = m (wa x)) ->
  0 <= lo -> lo + len <= 2^64 -> 0 <= st -> lo <= P -> (n <= 0 \/ P + st * (n - 1) + Z.of_nat w <= lo + len) ->
  MemRel.cells segs m' P st w n f.
Proof.
  intros segs m m' P st w n f lo len C AG L0 L1 St LP LE i Hi.
  assert (Pi : 0 <= st * i) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Pe : P + st * i + Z.of_nat w <= lo + len).
  { destruct LE as [LE|LE]; [lia|].
    assert (st * i <= st * (n - 1)) by (apply Z.mul_le_mono_nonneg_l; lia). lia. }
  apply (grfu_cell_agree segs m m' _ w _ (C i Hi)); [intros x Hx; apply AG; lia | lia | lia].
Qed.

Lemma grfu_cells_s1_agree : forall segs (m m' : mem) P n f, MemRel.cells segs m P 1 1 n f ->
  (forall x, P <= x < P + n -> m' (wa x) = m (wa x)) -> 0 <= P -> P + n <= 2^64 -> MemRel.cells segs m' P 1 1 n f.
Proof.
  intros segs m m' P n f C AG B0 B1.
  eapply grfu_cells_agree_in; [exact C | exact AG | lia | lia | lia | lia | right; lia].
Qed.

Lemma grfu_cells_s2_agree : forall segs (m m' : mem) P n f, MemRel.cells segs m P 2 2 n f ->
  (forall x, P <= x < P + 2 * n -> m' (wa x) = m (wa x)) -> 0 <= P -> P + 2 * n <= 2^64 ->
  MemRel.cells segs m' P 2 2 n f.
Proof.
  intros segs m m' P n f C AG B0 B1.
  eapply grfu_cells_agree_in; [exact C | exact AG | lia | lia | lia | lia | right; lia].
Qed.

Lemma grfu_fields_agree_in : forall segs (m m' : mem) A L vs size,
  MemRel.fields segs m A L vs -> MemRel.layout_within L size = true ->
  (forall x, A <= x < A + size -> m' (wa x) = m (wa x)) -> 0 <= A -> A + size <= 2^64 ->
  MemRel.fields segs m' A L vs.
Proof.
  intros segs m m' A L. induction L as [|[o w] L IH]; intros vs size HF HL AG A0 A1.
  - destruct vs; [exact I| destruct HF].
  - destruct vs as [|v vs]; [destruct HF|]. destruct HF as [C HF].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs size HF HL' AG A0 A1)].
    apply (grfu_cell_agree segs m m' _ w v C); [intros x Hx; apply AG; lia | lia | lia].
Qed.

 
Lemma grfu_hdr_zc : 0 <= hk_hdr HK_ZC.
Proof. unfold HK_ZC. cbn [hk_hdr]. lia. Qed.

 
Lemma grfu_gfp_grant : forall hdr L b ptr n blks x, 0 <= hdr -> grant_at_hz hdr L b ptr n -> In b blks ->
  ptr <= x < ptr + n -> GzStateP.gz_blks_fp L blks x.
Proof.
  intros hdr L b ptr n blks x H0 (blk & LB & E & R) Hin Hx. exists b, blk. split; [exact Hin|]. split; [exact LB|]. lia.
Qed.

Lemma grfu_ag_grant : forall (m m' : mem) (K : Z -> Prop) L blks hdr b ptr n,
  (forall x, 0 <= x < 2^64 -> K x \/ GzStateP.gz_blks_fp L blks x -> m' (wa x) = m (wa x)) ->
  0 <= hdr -> grant_at_hz hdr L b ptr n -> In b blks -> 0 <= ptr -> ptr + n <= 2^64 ->
  forall x, ptr <= x < ptr + n -> m' (wa x) = m (wa x).
Proof.
  intros m m' K L blks hdr b ptr n AG H0 G Hin P0 P1 x Hx. apply AG; [lia|]. right.
  exact (grfu_gfp_grant hdr L b ptr n blks x H0 G Hin Hx).
Qed.

Lemma grfu_ag_sgrant : forall (m m' : mem) (K : Z -> Prop) L blks hdr ob ptr n,
  (forall x, 0 <= x < 2^64 -> K x \/ GzStateP.gz_blks_fp L blks x -> m' (wa x) = m (wa x)) ->
  0 <= hdr -> ZdRepU.sgrant_at_hz hdr L ob ptr n -> (forall b, ob = Some b -> In b blks) -> 0 <= ptr -> ptr + n <= 2^64 ->
  forall x, ptr <= x < ptr + n -> m' (wa x) = m (wa x).
Proof.
  intros m m' K L blks hdr ob ptr n AG H0 (b & Eb & G) IN P0 P1.
  exact (grfu_ag_grant m m' K L blks hdr b ptr n AG H0 G (IN b Eb) P0 P1).
Qed.



Lemma grfu_zsrep_pv : forall za zf (m : mem) pv S z, zsrep_hz za zf m pv S z -> 0 < pv /\ pv + 2^8 <= 2^64.
Proof.
  intros za zf m pv S z ZS. unfold zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & _ & P1). exact (conj P0 P1).
Qed.

Lemma grfu_zsrep_agree : forall za zf (m m' : mem) pv S z, zsrep_hz za zf m pv S z ->
  (forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)) -> zsrep_hz za zf m' pv S z.
Proof.
  intros za zf m m' pv S z ZS AG. unfold zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9)
                  & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegsUS m (pv + off) cs -> 0 <= off /\ off + Z.of_nat (cells_size cs) <= 112 ->
                rw_cells psegsUS m' (pv + off) cs).
  { intros off cs H O. apply (grfu_rw_cells_agree psegsUS m m' _ cs H). intros x Hx. apply AG. clear - O Hx. lia. }
  split; [apply T; [exact C1| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C2| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C3| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C4| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C5| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C6| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C7| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C8| cbn [cells_size csize]; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| cbn [cells_size csize]; lia]]|].
  split; [|exact R].
  exists ni, ai, no, ao, rs.
  split; [apply T; [exact D1| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact D2| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact D3| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact D4| cbn [cells_size csize]; lia]|].
  apply T; [exact D5| cbn [cells_size csize]; lia].
Qed.

 
 
 

Lemma grfu_in_inf_self : forall s, In (is_self_blk s) (gz_inf_blks s).
Proof. intros s. left. reflexivity. Qed.
Lemma grfu_in_inf_win : forall s b, is_window_blk s = Some b -> In b (gz_inf_blks s).
Proof. intros s b E. unfold gz_inf_blks. rewrite E. right. left. reflexivity. Qed.

 
Lemma grfu_seq_inf_blks : forall s s', ZiSeqR.SEQr s s' -> gz_inf_blks s' = gz_inf_blks s.
Proof.
  intros s s' ((E & _) & _). unfold InflateIeq.icoreq in E. injection E. intros.
  unfold gz_inf_blks. congruence.
Qed.

Lemma grfu_is6_scalars_agree : forall (m m' : mem) S P s0, IS6.is6_scalars m S P s0 ->
  (forall x, S <= x < S + 7176 -> m' (wa x) = m (wa x)) -> 0 <= S -> S + 7176 <= 2^64 -> IS6.is6_scalars m' S P s0.
Proof.
  intros m m' S P s0 SC AG B0 B1. unfold IS6.is6_scalars in *.
  exact (grfu_fields_agree_in Segs6u.s6u_segs m m' S _ _ IS6.is6_SIZE SC IS6.is6_layout_within AG B0 B1).
Qed.

Lemma grfu_is6_arrays_agree : forall (m m' : mem) S s, IS6.is6_arrays m S s ->
  (forall x, S <= x < S + 7176 -> m' (wa x) = m (wa x)) -> 0 <= S -> S + 7176 <= 2^64 -> IS6.is6_arrays m' S s.
Proof.
  intros m m' S s AR AG B0 B1. unfold IS6.is6_arrays, IS6.is6_lensA, IS6.is6_workA, IS6.is6_codesA in *.
  destruct AR as (A1 & A2 & A3).
  repeat split; (eapply grfu_cells_agree_in; [eassumption | exact AG | lia | lia | lia | lia | right; lia]).
Qed.

 
Lemma grfu_inf_at_map : forall za zf hdr (m : mem) L L' HA pv z s S W h,
  ZiRepU.srep_inf_at_hz za zf hdr m L HA pv z s S W h -> (forall b, In b (gz_inf_blks s) -> L' b = L b) ->
  ZiRepU.srep_inf_at_hz za zf hdr m L' HA pv z s S W h.
Proof.
  intros za zf hdr m L L' HA pv z s S W h SAt EQ.
  destruct SAt as (ZS & GZ & SC & AR & WN & RG & BLK & WRb & APt & IV).
  assert (MV : forall b ptr n, In b (gz_inf_blks s) -> grant_at_hz hdr L b ptr n -> grant_at_hz hdr L' b ptr n).
  { intros b ptr n Hin (blk & LB & E & R). exists blk. rewrite (EQ b Hin). exact (conj LB (conj E R)). }
  destruct BLK as (GS & GW).
  unfold ZiRepU.srep_inf_at_hz.
  refine (conj ZS (conj GZ (conj SC (conj AR (conj WN (conj RG (conj _ (conj WRb (conj APt IV))))))))).
  unfold ZiRepU.isk_blocks_hz. split; [exact (MV _ _ _ (grfu_in_inf_self s) GS)|].
  unfold ogrant_at_hz in *. destruct (is_window_blk s) as [b|] eqn:EB.
  - exact (MV _ _ _ (grfu_in_inf_win s b EB) GW).
  - exact GW.
Qed.

 
Lemma grfu_inf_at_agree : forall za zf hdr (m m' : mem) L HA pv z s S W h, 0 <= hdr ->
  ZiRepU.srep_inf_at_hz za zf hdr m L HA pv z s S W h ->
  (forall x, 0 <= x < 2^64 -> (pv <= x < pv + 112) \/ GzStateP.gz_blks_fp L (gz_inf_blks s) x ->
             m' (wa x) = m (wa x)) ->
  ZiRepU.srep_inf_at_hz za zf hdr m' L HA pv z s S W h.
Proof.
  intros za zf hdr m m' L HA pv z s S W h H0 SAt AG.
  destruct SAt as (ZS & GZ & SC & AR & WN & RG & BLK & WRb & APt & IV).
  pose proof BLK as (GS & GW).
  pose proof IV as (_ & (SP & _) & SHI & _ & WP & _).
  assert (BS : 0 <= S /\ S + 7176 <= 2^64)
    by (clear - SP SHI; unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SHI; lia).
  assert (AGT : forall x, S <= x < S + 7176 -> m' (wa x) = m (wa x))
    by exact (grfu_ag_grant m m' _ L (gz_inf_blks s) hdr (is_self_blk s) S ZiRepU.IS_SIZE AG H0 GS
                (grfu_in_inf_self s) (proj1 BS) (proj2 BS)).
  assert (AGW : W <> 0 -> 0 <= W /\ W + arr_len (is_window s) <= 2^64 /\
                  forall x, W <= x < W + arr_len (is_window s) -> m' (wa x) = m (wa x)).
  { intros WNZ. destruct (WP WNZ) as (_ & _ & (W0 & _) & WHI).
    assert (BW : 0 <= W /\ W + arr_len (is_window s) <= 2^64) by (clear - W0 WHI; lia).
    split; [exact (proj1 BW)|]. split; [exact (proj2 BW)|].
    unfold ogrant_at_hz in GW. destruct (is_window_blk s) as [b|] eqn:EB; [|exfalso; exact (WNZ GW)].
    exact (grfu_ag_grant m m' _ L (gz_inf_blks s) hdr b W _ AG H0 GW (grfu_in_inf_win s b EB) (proj1 BW) (proj2 BW)). }
  pose proof (grfu_zsrep_pv _ _ _ _ _ _ ZS) as BV.
  assert (AGZ : forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)).
  { intros x Hx. apply AG; [clear - BV Hx; lia| left; exact Hx]. }
  unfold ZiRepU.srep_inf_at_hz.
  split; [exact (grfu_zsrep_agree za zf m m' pv S z ZS AGZ)|].
  split; [exact GZ|].
  split; [exact (grfu_is6_scalars_agree m m' S _ _ SC AGT (proj1 BS) (proj2 BS))|].
  split; [exact (grfu_is6_arrays_agree m m' S s AR AGT (proj1 BS) (proj2 BS))|].
  split.
  { intros WNZ. destruct (AGW WNZ) as (W0 & W1 & AGW').
    exact (grfu_cells_s1_agree Segs6u.s6u_segs m m' W _ _ (WN WNZ) AGW' W0 W1). }
  split; [exact RG|]. split; [exact BLK|].
  split.
  { destruct WRb as (WS & WW & WZ). split.
    - apply (grfu_wr_at_agree psegsUS m m' S _ WS). intros x Hx. apply AGT. exact Hx.
    - split.
      + intros WNZ. destruct (AGW WNZ) as (_ & _ & AGW'). exact (grfu_wr_at_agree psegsUS m m' W _ (WW WNZ) AGW').
      + exact (grfu_wr_at_agree psegsUS m m' pv 112 WZ AGZ). }
  split; [exact APt| exact IV].
Qed.

 
 
 

Lemma grfu_in_def_self : forall ds, In (ds_self_blk ds) (gz_def_blks ds).
Proof. intros ds. left. reflexivity. Qed.
Lemma grfu_in_def_opt : forall ds b, (ds_window_blk ds = Some b \/ ds_prev_blk ds = Some b \/ ds_head_blk ds = Some b
                                       \/ ds_pending_buf_blk ds = Some b) -> In b (gz_def_blks ds).
Proof.
  intros ds b H. unfold gz_def_blks. right. rewrite !in_app_iff.
  destruct H as [E|[E|[E|E]]]; rewrite E; cbn [gz_oblk In].
  - left. left. reflexivity.
  - right. left. left. reflexivity.
  - right. right. left. left. reflexivity.
  - right. right. right. left. reflexivity.
Qed.

 
Lemma grfu_deq_def_blks : forall ds ds', ZdDeqU.DEQs ds ds' -> gz_def_blks ds' = gz_def_blks ds.
Proof. intros ds ds' DQ. exact (ZdTwinU.DEQs_def_blks ds ds' DQ). Qed.

 
Lemma grfu_lib_def_blks : forall ds, LibInvD.def_blks ds = gz_def_blks ds.
Proof. intros ds. reflexivity. Qed.

Lemma grfu_ds_scalars_agree : forall (m m' : mem) S p ds0, DS6u.ds6u_scalars m S p ds0 ->
  (forall x, S <= x < S + 5968 -> m' (wa x) = m (wa x)) -> 0 <= S -> S + 5968 <= 2^64 -> DS6u.ds6u_scalars m' S p ds0.
Proof.
  intros m m' S p ds0 SC AG B0 B1. unfold DS6u.ds6u_scalars in *.
  exact (grfu_fields_agree_in Segs6u.s6u_segs m m' S _ _ DS6u.ds6u_SIZE SC DS6u.ds6u_layout_within AG B0 B1).
Qed.

Lemma grfu_ds_arrays_agree : forall (m m' : mem) S ds, DS6u.ds6u_arrays m S ds ->
  (forall x, S <= x < S + 5968 -> m' (wa x) = m (wa x)) -> 0 <= S -> S + 5968 <= 2^64 -> DS6u.ds6u_arrays m' S ds.
Proof.
  intros m m' S ds AR AG B0 B1. unfold DS6u.ds6u_arrays, DSLayout.dsl_arrays in *.
  destruct AR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  repeat split; (eapply grfu_cells_agree_in; [eassumption | exact AG | lia | lia | lia | lia | right; lia]).
Qed.

 
Lemma grfu_def_at_map : forall za zf hdr (m : mem) L L' HA pv z ds S p gh,
  ZdRepU.srep_at_hz za zf hdr m L HA pv z ds S p gh -> (forall b, In b (gz_def_blks ds) -> L' b = L b) ->
  ZdRepU.srep_at_hz za zf hdr m L' HA pv z ds S p gh.
Proof.
  intros za zf hdr m L L' HA pv z ds S p gh SAt EQ.
  destruct SAt as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & DR & DZ & DB & WA & PA & HD & PB & BLK & WR & AP & IV).
  assert (MV : forall b ptr n, In b (gz_def_blks ds) -> grant_at_hz hdr L b ptr n -> grant_at_hz hdr L' b ptr n).
  { intros b ptr n Hin (blk & LB & E & R). exists blk. rewrite (EQ b Hin). exact (conj LB (conj E R)). }
  assert (MS : forall ob ptr n, (forall b, ob = Some b -> In b (gz_def_blks ds)) ->
                 ZdRepU.sgrant_at_hz hdr L ob ptr n -> ZdRepU.sgrant_at_hz hdr L' ob ptr n).
  { intros ob ptr n IN (b & Eb & G). exists b. exact (conj Eb (MV b ptr n (IN b Eb) G)). }
  destruct BLK as (GS & GW & GP & GH & GB & BO).
  unfold ZdRepU.srep_at_hz.
  do 16 (split; [assumption|]).
  split; [|exact (conj WR (conj AP IV))].
  unfold ZdRepU.dsk_blocks_hz.
  split; [exact (MV _ _ _ (grfu_in_def_self ds) GS)|].
  split; [exact (MS _ _ _ (fun b E => grfu_in_def_opt ds b (or_introl E)) GW)|].
  split; [exact (MS _ _ _ (fun b E => grfu_in_def_opt ds b (or_intror (or_introl E))) GP)|].
  split; [exact (MS _ _ _ (fun b E => grfu_in_def_opt ds b (or_intror (or_intror (or_introl E)))) GH)|].
  split; [exact (MS _ _ _ (fun b E => grfu_in_def_opt ds b (or_intror (or_intror (or_intror E)))) GB)|].
  intros b blk Hin Hb. apply (BO b blk Hin).
  rewrite grfu_lib_def_blks in Hin. rewrite <- (EQ b Hin). exact Hb.
Qed.

 
Lemma grfu_def_at_agree : forall za zf hdr (m m' : mem) L HA pv z ds S p gh, 0 <= hdr ->
  ZdRepU.srep_at_hz za zf hdr m L HA pv z ds S p gh ->
  (forall x, 0 <= x < 2^64 -> (pv <= x < pv + 112) \/ GzStateP.gz_blks_fp L (gz_def_blks ds) x ->
             m' (wa x) = m (wa x)) ->
  ZdRepU.srep_at_hz za zf hdr m' L HA pv z ds S p gh.
Proof.
  intros za zf hdr m m' L HA pv z ds S p gh H0 SAt AG.
  destruct SAt as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & DR & DZ & DB & WA & PA & HD & PB & BLK & WR & AP & IV).
  pose proof BLK as (GS & GW & GP & GH & GB & _).
  pose proof IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SLO & SHI & WLO & WHI & PLO & PHI & HLO & HHI
                    & BLO & BHI & _).
  assert (BS : 0 <= S /\ S + 5968 <= 2^64) by (clear - S0 SHI; unfold DS6u.ds6u_SIZE in SHI; lia).
  assert (BW : 0 <= DSLayout.p_window p /\ DSLayout.p_window p + arr_len (ds_window ds) <= 2^64)
    by (clear - WLO WHI; lia).
  assert (BP : 0 <= DSLayout.p_prev p /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= 2^64)
    by (clear - PLO PHI; lia).
  assert (BH : 0 <= DSLayout.p_head p /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= 2^64)
    by (clear - HLO HHI; lia).
  assert (BB : 0 <= DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= 2^64)
    by (clear - BLO BHI; lia).
  pose proof (grfu_zsrep_pv _ _ _ _ _ _ ZS) as BV.
  assert (AGZ : forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)).
  { intros x Hx. apply AG; [clear - BV Hx; lia| left; exact Hx]. }
  assert (AGT : forall x, S <= x < S + 5968 -> m' (wa x) = m (wa x))
    by exact (grfu_ag_grant m m' _ L (gz_def_blks ds) hdr _ S _ AG H0 GS (grfu_in_def_self ds) (proj1 BS) (proj2 BS)).
  pose proof (grfu_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GW
                (fun b E => grfu_in_def_opt ds b (or_introl E)) (proj1 BW) (proj2 BW)) as AGW.
  pose proof (grfu_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GP
                (fun b E => grfu_in_def_opt ds b (or_intror (or_introl E))) (proj1 BP) (proj2 BP)) as AGP.
  pose proof (grfu_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GH
                (fun b E => grfu_in_def_opt ds b (or_intror (or_intror (or_introl E)))) (proj1 BH) (proj2 BH)) as AGH.
  pose proof (grfu_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GB
                (fun b E => grfu_in_def_opt ds b (or_intror (or_intror (or_intror E)))) (proj1 BB) (proj2 BB)) as AGB.
  unfold DS6u.ds6u_windowA, DS6u.ds6u_prevA, DS6u.ds6u_headA, DS6u.ds6u_pendA in WA, PA, HD, PB.
  unfold ZdRepU.srep_at_hz, DS6u.ds6u_windowA, DS6u.ds6u_prevA, DS6u.ds6u_headA, DS6u.ds6u_pendA.
  split; [exact (grfu_zsrep_agree za zf m m' pv S z ZS AGZ)|].
  split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [exact GZ|].
  split; [exact (grfu_ds_scalars_agree m m' S p _ SC AGT (proj1 BS) (proj2 BS))|].
  split; [exact (grfu_ds_arrays_agree m m' S ds AR AGT (proj1 BS) (proj2 BS))|].
  split; [exact TL|]. split; [exact DR|]. split; [exact DZ|]. split; [exact DB|].
  split; [exact (grfu_cells_s1_agree Segs6u.s6u_segs m m' _ _ _ WA AGW (proj1 BW) (proj2 BW))|].
  split; [exact (grfu_cells_s2_agree Segs6u.s6u_segs m m' _ _ _ PA AGP (proj1 BP) (proj2 BP))|].
  split; [exact (grfu_cells_s2_agree Segs6u.s6u_segs m m' _ _ _ HD AGH (proj1 BH) (proj2 BH))|].
  split; [exact (grfu_cells_s1_agree Segs6u.s6u_segs m m' _ _ _ PB AGB (proj1 BB) (proj2 BB))|].
  split; [exact BLK|].
  split.
  { destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [apply (grfu_wr_at_agree psegsUS m m' S _ W1); intros x Hx; apply AGT; exact Hx|].
    split; [exact (grfu_wr_at_agree psegsUS m m' _ _ W2 AGW)|].
    split; [exact (grfu_wr_at_agree psegsUS m m' _ _ W3 AGP)|].
    split; [exact (grfu_wr_at_agree psegsUS m m' _ _ W4 AGH)|].
    split; [exact (grfu_wr_at_agree psegsUS m m' _ _ W5 AGB)|].
    rewrite PS in W6 |- *. exact (grfu_wr_at_agree psegsUS m m' pv 112 W6 AGZ). }
  split; [exact AP| exact IV].
Qed.

 
 
 

Lemma gz_infrepC_agree : forall (m m' : word -> option byte) (L L' : N -> option block) (pv : Z) (z : ZIface.zstrm)
    (st : InflateState.inflate_state),
  GzRepsC.gz_infrepC m L pv z st -> (forall b, In b (GzStateS.gz_inf_blks st) -> L' b = L b) ->
  (forall a, (pv <= a < pv + 112) \/ GzStateP.gz_blks_fp L (GzStateS.gz_inf_blks st) a -> m' (wa a) = m (wa a)) ->
  GzRepsC.gz_infrepC m' L' pv z st.
Proof.
  intros m m' L L' pv z st (HA & H) EL AG. exists HA.
  unfold ZiRepU.srep_inf_h, ZiRepU.srep_inf_hz in *. destruct H as (s' & SQ & S & W & h & SAt).
  exists s'. split; [exact SQ|]. exists S, W, h.
  pose proof (grfu_seq_inf_blks st s' SQ) as IB.
  apply (grfu_inf_at_map _ _ _ m' L L'); [| rewrite IB; exact EL].
  apply (grfu_inf_at_agree _ _ _ m m' L HA pv z s' S W h grfu_hdr_zc SAt).
  intros x _ Hk. apply AG. rewrite <- IB. exact Hk.
Qed.

Lemma gz_defrepC_agree : forall (m m' : word -> option byte) (L L' : N -> option block) (pv : Z) (z : ZIface.zstrm)
    (ds : DeflateState.deflate_state),
  GzRepsC.gz_defrepC m L pv z ds -> (forall b, In b (GzStateS.gz_def_blks ds) -> L' b = L b) ->
  (forall a, (pv <= a < pv + 112) \/ GzStateP.gz_blks_fp L (GzStateS.gz_def_blks ds) a -> m' (wa a) = m (wa a)) ->
  GzRepsC.gz_defrepC m' L' pv z ds.
Proof.
  intros m m' L L' pv z ds (HA & H) EL AG. exists HA.
  unfold ZdRepU.srep_def_h, ZdRepU.srep_def_hz in *.
  destruct H as (ds' & DQ & (S & p & gh & SAt) & RST).
  exists ds'. split; [exact DQ|]. split; [|exact RST].
  exists S, p, gh.
  pose proof (grfu_deq_def_blks ds ds' DQ) as IB.
  apply (grfu_def_at_map _ _ _ m' L L'); [| rewrite IB; exact EL].
  apply (grfu_def_at_agree _ _ _ m m' L HA pv z ds' S p gh grfu_hdr_zc SAt).
  intros x _ Hk. apply AG. rewrite <- IB. exact Hk.
Qed.
