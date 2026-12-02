(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzStateP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require IS6P ZiRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require DS6p ZdRepP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
 
 

Lemma grf_wa_bv : forall x : word, wa (bv_unsigned x) = x.
Proof.
  intros x. unfold wa. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

 
Lemma grf_wr_at_agree : forall segs (m m' : mem) A n, wr_at segs m A n ->
  (forall x, A <= x < A + n -> m' (wa x) = m (wa x)) -> wr_at segs m' A n.
Proof.
  intros segs m m' A n (H0 & H1 & H) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  pose proof (H i Hi) as W. unfold wview in *. rewrite (AG (A + i)) by lia. exact W.
Qed.

Lemma grf_bytes_at_agree : forall segs (m m' : mem) A bs, bytes_at segs m A bs ->
  (forall x, A <= x < A + Z.of_nat (length bs) -> m' (wa x) = m (wa x)) -> bytes_at segs m' A bs.
Proof.
  intros segs m m' A bs (H0 & H1 & H) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  rewrite <- (H i Hi). unfold mrd. rewrite (AG (A + Z.of_nat i)) by lia. reflexivity.
Qed.

Lemma grf_rw_cells_agree : forall segs (m m' : mem) A cs, rw_cells segs m A cs ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> m' (wa x) = m (wa x)) -> rw_cells segs m' A cs.
Proof.
  intros segs m m' A cs [[Hwf Hb] Hw] AG. split; [split; [exact Hwf|]|].
  - apply (grf_bytes_at_agree segs m m' A _ Hb). intros x Hx. apply AG.
    rewrite cells_bytes_length in Hx by exact Hwf. exact Hx.
  - exact (grf_wr_at_agree segs m m' A _ Hw AG).
Qed.

Lemma grf_cell_agree : forall segs (m m' : mem) a w v, MemRel.cell segs m a w v ->
  (forall x, a <= x < a + Z.of_nat w -> m' (wa x) = m (wa x)) -> 0 <= a -> a + Z.of_nat w <= 2^64 ->
  MemRel.cell segs m' a w v.
Proof.
  intros segs m m' a w v C AG A0 A1. unfold MemRel.cell in *. rewrite <- C.
  destruct w as [|w']; [reflexivity|].
  pose proof (SymEx2Expr.u_zw_small a ltac:(lia)) as U.
  apply PropExec.rdn_ext; rewrite U; [exact A1|].
  intros x Hx. rewrite <- (grf_wa_bv x). apply AG. exact Hx.
Qed.

Lemma grf_cells_agree_in : forall segs (m m' : mem) P st w n f lo len,
  MemRel.cells segs m P st w n f -> (forall x, lo <= x < lo + len -> m' (wa x) = m (wa x)) ->
  0 <= lo -> lo + len <= 2^64 -> 0 <= st -> lo <= P -> (n <= 0 \/ P + st * (n - 1) + Z.of_nat w <= lo + len) ->
  MemRel.cells segs m' P st w n f.
Proof.
  intros segs m m' P st w n f lo len C AG L0 L1 St LP LE i Hi.
  assert (Pi : 0 <= st * i) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Pe : P + st * i + Z.of_nat w <= lo + len).
  { destruct LE as [LE|LE]; [lia|].
    assert (st * i <= st * (n - 1)) by (apply Z.mul_le_mono_nonneg_l; lia). lia. }
  apply (grf_cell_agree segs m m' _ w _ (C i Hi)); [intros x Hx; apply AG; lia | lia | lia].
Qed.

Lemma grf_cells_s1_agree : forall segs (m m' : mem) P n f, MemRel.cells segs m P 1 1 n f ->
  (forall x, P <= x < P + n -> m' (wa x) = m (wa x)) -> 0 <= P -> P + n <= 2^64 -> MemRel.cells segs m' P 1 1 n f.
Proof.
  intros segs m m' P n f C AG B0 B1.
  eapply grf_cells_agree_in; [exact C | exact AG | lia | lia | lia | lia | right; lia].
Qed.

Lemma grf_cells_s2_agree : forall segs (m m' : mem) P n f, MemRel.cells segs m P 2 2 n f ->
  (forall x, P <= x < P + 2 * n -> m' (wa x) = m (wa x)) -> 0 <= P -> P + 2 * n <= 2^64 ->
  MemRel.cells segs m' P 2 2 n f.
Proof.
  intros segs m m' P n f C AG B0 B1.
  eapply grf_cells_agree_in; [exact C | exact AG | lia | lia | lia | lia | right; lia].
Qed.

Lemma grf_fields_agree_in : forall segs (m m' : mem) A L vs size,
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
    apply (grf_cell_agree segs m m' _ w v C); [intros x Hx; apply AG; lia | lia | lia].
Qed.

 
Lemma grf_byte_hi : forall (b : byte) i, 8 <= i -> Z.testbit (bv_unsigned b) i = false.
Proof.
  intros b i Hi. assert (Hb : 0 <= bv_unsigned b < 2^8) by (pose proof (bv_unsigned_in_range 8 b) as H; exact H).
  rewrite <- (Z.mod_small (bv_unsigned b) (2^8)) by exact Hb. apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma grf_le_bytes_rt : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|].
  cbn [length Z_to_le_bytes bytes_le_to_Z]. f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 ?z) with (z mod 2^8).
    apply Z.bits_inj'. intros i Hi. destruct (Z.lt_ge_cases i 8) as [Hi8|Hi8].
    + rewrite Z.mod_pow2_bits_low by lia. rewrite Z.lor_spec, Z.shiftl_spec by lia.
      rewrite (Z.testbit_neg_r _ (i - 8)) by lia. apply orb_false_r.
    + rewrite Z.mod_pow2_bits_high by lia. symmetry. apply grf_byte_hi. lia.
  - assert (E : Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) 8 = bytes_le_to_Z bs).
    { apply Z.bits_inj'. intros i Hi. rewrite Z.shiftr_spec by lia. rewrite Z.lor_spec, Z.shiftl_spec by lia.
      rewrite grf_byte_hi by lia. cbn [orb]. f_equal. lia. }
    rewrite E. exact IH.
Qed.

Lemma grf_cb8 : forall bs, length bs = 8%nat -> cbytes (C8 (le_bytes_to_word bs)) = bs.
Proof.
  intros bs Hl. cbn [cbytes]. unfold Mem.le8, word_to_le_bytes, le_bytes_to_word.
  rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?z) with (z mod 2^64).
  rewrite Mem.Z_to_le_bytes_mod by lia. rewrite <- Hl. apply grf_le_bytes_rt.
Qed.

Lemma grf_cb4 : forall bs, length bs = 4%nat -> cbytes (C4 (le_bytes_to_word bs)) = bs.
Proof.
  intros bs Hl. cbn [cbytes]. unfold Mem.le4, le_bytes_to_word.
  rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?z) with (z mod 2^64).
  rewrite Mem.Z_to_le_bytes_mod by lia. rewrite <- Hl. apply grf_le_bytes_rt.
Qed.

 
Lemma grf_c8_of_stk : forall segs (m : mem) A, Frame.stk segs m A (A + 8) -> exists w, rw_cells segs m A [C8 w].
Proof.
  intros segs m A H.
  destruct (Frame.stk_bytes segs m A (A + 8) H ltac:(lia)) as (bs & Hl & Hb).
  assert (Hl8 : length bs = 8%nat) by (rewrite Hl; replace (A + 8 - A) with 8 by lia; reflexivity).
  exists (le_bytes_to_word bs). split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes]. rewrite app_nil_r, (grf_cb8 bs Hl8). exact Hb.
  - destruct H as (H1 & H2 & H3). split; [exact H1|]. split; [cbn [cells_size csize]; lia|].
    intros i Hi. cbn [cells_size csize] in Hi. exact (proj1 (H3 (A + i) ltac:(lia))).
Qed.

Lemma grf_c4_of_stk : forall segs (m : mem) A, Frame.stk segs m A (A + 4) -> exists w, rw_cells segs m A [C4 w].
Proof.
  intros segs m A H.
  destruct (Frame.stk_bytes segs m A (A + 4) H ltac:(lia)) as (bs & Hl & Hb).
  assert (Hl4 : length bs = 4%nat) by (rewrite Hl; replace (A + 4 - A) with 4 by lia; reflexivity).
  exists (le_bytes_to_word bs). split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes]. rewrite app_nil_r, (grf_cb4 bs Hl4). exact Hb.
  - destruct H as (H1 & H2 & H3). split; [exact H1|]. split; [cbn [cells_size csize]; lia|].
    intros i Hi. cbn [cells_size csize] in Hi. exact (proj1 (H3 (A + i) ltac:(lia))).
Qed.

Lemma grf_c8_of_cell : forall segs (m m' : mem) A v, rw_cells segs m A [C8 v] ->
  (forall lo hi, Frame.stk segs m lo hi -> Frame.stk segs m' lo hi) -> exists w, rw_cells segs m' A [C8 w].
Proof.
  intros segs m m' A v H STK. apply grf_c8_of_stk. exact (STK _ _ (Frame.stk_of_rw_cells segs m A [C8 v] H)).
Qed.

Lemma grf_c4_of_cell : forall segs (m m' : mem) A v, rw_cells segs m A [C4 v] ->
  (forall lo hi, Frame.stk segs m lo hi -> Frame.stk segs m' lo hi) -> exists w, rw_cells segs m' A [C4 w].
Proof.
  intros segs m m' A v H STK. apply grf_c4_of_stk. exact (STK _ _ (Frame.stk_of_rw_cells segs m A [C4 v] H)).
Qed.

 
Lemma grf_find_segment_in : forall segs z n seg, find_segment segs z n = Some seg -> In seg segs.
Proof.
  induction segs as [|s0 segs IH]; intros z n seg H; [discriminate H|].
  cbn [find_segment] in H.
  match type of H with context [if ?c then _ else _] => destruct c end.
  - left. congruence.
  - right. exact (IH z n seg H).
Qed.

Lemma grf_psegsS_wr_rd : forall seg, In seg DPSImg.psegsS -> seg_writable seg = true -> seg_readable seg = true.
Proof.
  assert (F : forallb (fun s => implb (seg_writable s) (seg_readable s)) DPSImg.psegsS = true)
    by (vm_compute; reflexivity).
  intros seg Hin Hw. rewrite forallb_forall in F. specialize (F seg Hin). cbv beta in F. rewrite Hw in F. exact F.
Qed.

Lemma grf_wv_mrd : forall (m : mem) x, wview DPSImg.psegsS m x <> None -> mrd DPSImg.psegsS m x <> None.
Proof.
  intros m x. unfold wview, mrd, seg_rom, memory_read.
  change (Z.of_N 1) with 1. change (N.to_nat 1) with 1%nat.
  destruct (m x) as [b|]; [intros _; discriminate|].
  destruct (find_segment DPSImg.psegsS (bv_unsigned x) 1) as [seg|] eqn:F;
    [|intros H; exfalso; exact (H eq_refl)].
  pose proof (grf_find_segment_in _ _ _ _ F) as Hin.
  cbv beta iota zeta.
  destruct (seg_writable seg) eqn:Wr; [|intros H; exfalso; exact (H eq_refl)].
  rewrite (grf_psegsS_wr_rd seg Hin Wr). cbn [segment_read_bytes].
  match goal with |- context [segment_byte_at ?bb ?oo] => destruct (segment_byte_at bb oo) end.
  - intros _. discriminate.
  - intros H. exfalso. exact (H eq_refl).
Qed.

Lemma grf_stk_wmono : forall (m m' : mem) lo hi, Frame.stk DPSImg.psegsS m lo hi -> Frame.wmono DPSImg.psegsS m m' ->
  Frame.stk DPSImg.psegsS m' lo hi.
Proof.
  intros m m' lo hi (H1 & H2 & H) MO. split; [exact H1|]. split; [exact H2|]. intros a Ha.
  destruct (H a Ha) as [Hw _]. pose proof (MO _ Hw) as Hw'. split; [exact Hw'|].
  destruct (mrd DPSImg.psegsS m' (wa a)) as [b|] eqn:E; [exists b; reflexivity|].
  exfalso. exact (grf_wv_mrd m' (wa a) Hw' E).
Qed.

 
Lemma grf_write_agree : forall (m : mem) a bs pv L blks, 0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  GzStateP.gz_zs_free pv a (Z.of_nat (length bs)) -> GzStateP.gz_wr_apart L blks a (Z.of_nat (length bs)) ->
  forall x, 0 <= x < 2^64 -> GzStateP.gz_zs_kept pv x \/ GzStateP.gz_blks_fp L blks x ->
  write_to_mem m (wa a) bs (wa x) = m (wa x).
Proof.
  intros m a bs pv L blks A0 A1 ZF WA x Hx Hk.
  rewrite Mem.write_to_mem_spec by (clear - A0 A1; lia). rewrite Mem.wa_unsigned by (clear - Hx; lia).
  match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; [|reflexivity].
  exfalso. apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  destruct Hk as [Hk|(b & k & Hin & Hk & Hr)].
  - unfold GzStateP.gz_zs_kept, GzStateP.gz_zs_free in *. clear - ZF Hk E1 E2. lia.
  - pose proof (WA b k Hin Hk) as D. clear - D Hr E1 E2. lia.
Qed.

 
Lemma grf_hdr_zc : 0 <= hk_hdr HK_ZC.
Proof. unfold HK_ZC. cbn [hk_hdr]. lia. Qed.

 
Lemma grf_gfp_grant : forall hdr L b ptr n blks x, 0 <= hdr -> grant_at_hz hdr L b ptr n -> In b blks ->
  ptr <= x < ptr + n -> GzStateP.gz_blks_fp L blks x.
Proof.
  intros hdr L b ptr n blks x H0 (blk & LB & E & R) Hin Hx. exists b, blk. split; [exact Hin|]. split; [exact LB|]. lia.
Qed.

Lemma grf_ag_grant : forall (m m' : mem) (K : Z -> Prop) L blks hdr b ptr n,
  (forall x, 0 <= x < 2^64 -> K x \/ GzStateP.gz_blks_fp L blks x -> m' (wa x) = m (wa x)) ->
  0 <= hdr -> grant_at_hz hdr L b ptr n -> In b blks -> 0 <= ptr -> ptr + n <= 2^64 ->
  forall x, ptr <= x < ptr + n -> m' (wa x) = m (wa x).
Proof.
  intros m m' K L blks hdr b ptr n AG H0 G Hin P0 P1 x Hx. apply AG; [lia|]. right.
  exact (grf_gfp_grant hdr L b ptr n blks x H0 G Hin Hx).
Qed.

Lemma grf_ag_sgrant : forall (m m' : mem) (K : Z -> Prop) L blks hdr ob ptr n,
  (forall x, 0 <= x < 2^64 -> K x \/ GzStateP.gz_blks_fp L blks x -> m' (wa x) = m (wa x)) ->
  0 <= hdr -> ZdRepP.sgrant_at_hz hdr L ob ptr n -> (forall b, ob = Some b -> In b blks) -> 0 <= ptr -> ptr + n <= 2^64 ->
  forall x, ptr <= x < ptr + n -> m' (wa x) = m (wa x).
Proof.
  intros m m' K L blks hdr ob ptr n AG H0 (b & Eb & G) IN P0 P1.
  exact (grf_ag_grant m m' K L blks hdr b ptr n AG H0 G (IN b Eb) P0 P1).
Qed.

 
Lemma grf_zsrep_pv : forall za zf (m : mem) pv S z, zsrep_hz za zf m pv S z -> 0 < pv /\ pv + 2^8 <= 2^64.
Proof.
  intros za zf m pv S z ZS. unfold zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & _ & P1). exact (conj P0 P1).
Qed.

Lemma grf_zsrep_frame : forall za zf (m m' : mem) pv S z, zsrep_hz za zf m pv S z ->
  (forall x, GzStateP.gz_zs_kept pv x -> m' (wa x) = m (wa x)) ->
  (forall lo hi, Frame.stk psegsS m lo hi -> Frame.stk psegsS m' lo hi) ->
  zsrep_hz za zf m' pv S z.
Proof.
  intros za zf m m' pv S z ZS AG STK. unfold zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9)
                  & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegsS m (pv + off) cs ->
                (16 <= off /\ off + Z.of_nat (cells_size cs) <= 24) \/ (40 <= off /\ off + Z.of_nat (cells_size cs) <= 112) ->
                rw_cells psegsS m' (pv + off) cs).
  { intros off cs H O. apply (grf_rw_cells_agree psegsS m m' _ cs H). intros x Hx. apply AG.
    unfold GzStateP.gz_zs_kept. clear - O Hx. lia. }
  destruct (grf_c8_of_cell psegsS m m' _ ni D1 STK) as (ni' & N1).
  destruct (grf_c4_of_cell psegsS m m' _ ai D2 STK) as (ai' & N2).
  destruct (grf_c8_of_cell psegsS m m' _ no D3 STK) as (no' & N3).
  destruct (grf_c4_of_cell psegsS m m' _ ao D4 STK) as (ao' & N4).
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
  exists ni', ai', no', ao', rs. split; [exact N1|]. split; [exact N2|]. split; [exact N3|]. split; [exact N4|].
  apply T; [exact D5| cbn [cells_size csize]; lia].
Qed.

 
 
 

Lemma grf_in_inf_self : forall s, In (is_self_blk s) (gz_inf_blks s).
Proof. intros s. left. reflexivity. Qed.
Lemma grf_in_inf_win : forall s b, is_window_blk s = Some b -> In b (gz_inf_blks s).
Proof. intros s b E. unfold gz_inf_blks. rewrite E. right. left. reflexivity. Qed.

 
Lemma grf_seq_inf_blks : forall s s', ZiSeqR.SEQr s s' -> gz_inf_blks s' = gz_inf_blks s.
Proof.
  intros s s' ((E & _) & _). unfold InflateIeq.icoreq in E. injection E. intros.
  unfold gz_inf_blks. congruence.
Qed.

Lemma grf_is6_scalars_agree : forall (m m' : mem) S P s0, IS6P.is6_scalars m S P s0 ->
  (forall x, S <= x < S + 7176 -> m' (wa x) = m (wa x)) -> 0 <= S -> S + 7176 <= 2^64 -> IS6P.is6_scalars m' S P s0.
Proof.
  intros m m' S P s0 SC AG B0 B1. unfold IS6P.is6_scalars in *.
  exact (grf_fields_agree_in DPSImg.psegsS m m' S _ _ IS6P.is6_SIZE SC IS6P.is6_layout_within AG B0 B1).
Qed.

Lemma grf_is6_arrays_agree : forall (m m' : mem) S s, IS6P.is6_arrays m S s ->
  (forall x, S <= x < S + 7176 -> m' (wa x) = m (wa x)) -> 0 <= S -> S + 7176 <= 2^64 -> IS6P.is6_arrays m' S s.
Proof.
  intros m m' S s AR AG B0 B1. unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA in *.
  destruct AR as (A1 & A2 & A3).
  repeat split; (eapply grf_cells_agree_in; [eassumption | exact AG | lia | lia | lia | lia | right; lia]).
Qed.

 
Lemma grf_inf_at_frame : forall za zf hdr (m m' : mem) L HA pv z s S W h, 0 <= hdr ->
  ZiRepP.srep_inf_at_hz za zf hdr m L HA pv z s S W h ->
  (forall x, 0 <= x < 2^64 -> GzStateP.gz_zs_kept pv x \/ GzStateP.gz_blks_fp L (gz_inf_blks s) x ->
             m' (wa x) = m (wa x)) ->
  (forall lo hi, Frame.stk psegsS m lo hi -> Frame.stk psegsS m' lo hi) ->
  (forall A n, wr_at psegsS m A n -> wr_at psegsS m' A n) ->
  ZiRepP.srep_inf_at_hz za zf hdr m' L HA pv z s S W h.
Proof.
  intros za zf hdr m m' L HA pv z s S W h H0 SAt AG STK WRT.
  destruct SAt as (ZS & GZ & SC & AR & WN & RG & BLK & WRb & APt & IV).
  pose proof BLK as (GS & GW).
  pose proof IV as (_ & (SP & _) & SHI & _ & WP & _).
  assert (BS : 0 <= S /\ S + 7176 <= 2^64)
    by (clear - SP SHI; unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SHI; lia).
  assert (AGT : forall x, S <= x < S + 7176 -> m' (wa x) = m (wa x))
    by exact (grf_ag_grant m m' _ L (gz_inf_blks s) hdr (is_self_blk s) S ZiRepP.IS_SIZE AG H0 GS
                (grf_in_inf_self s) (proj1 BS) (proj2 BS)).
  assert (AGW : W <> 0 -> 0 <= W /\ W + arr_len (is_window s) <= 2^64 /\
                  forall x, W <= x < W + arr_len (is_window s) -> m' (wa x) = m (wa x)).
  { intros WNZ. destruct (WP WNZ) as (_ & _ & (W0 & _) & WHI).
    assert (BW : 0 <= W /\ W + arr_len (is_window s) <= 2^64) by (clear - W0 WHI; lia).
    split; [exact (proj1 BW)|]. split; [exact (proj2 BW)|].
    unfold ogrant_at_hz in GW. destruct (is_window_blk s) as [b|] eqn:EB; [|exfalso; exact (WNZ GW)].
    exact (grf_ag_grant m m' _ L (gz_inf_blks s) hdr b W _ AG H0 GW (grf_in_inf_win s b EB) (proj1 BW) (proj2 BW)). }
  pose proof (grf_zsrep_pv _ _ _ _ _ _ ZS) as BV.
  assert (AGK : forall x, GzStateP.gz_zs_kept pv x -> m' (wa x) = m (wa x)).
  { intros x Hx. apply AG; [clear - BV Hx; unfold GzStateP.gz_zs_kept in Hx; lia| left; exact Hx]. }
  unfold ZiRepP.srep_inf_at_hz.
  split; [exact (grf_zsrep_frame za zf m m' pv S z ZS AGK STK)|].
  split; [exact GZ|].
  split; [exact (grf_is6_scalars_agree m m' S _ _ SC AGT (proj1 BS) (proj2 BS))|].
  split; [exact (grf_is6_arrays_agree m m' S s AR AGT (proj1 BS) (proj2 BS))|].
  split.
  { intros WNZ. destruct (AGW WNZ) as (W0 & W1 & AGW').
    exact (grf_cells_s1_agree DPSImg.psegsS m m' W _ _ (WN WNZ) AGW' W0 W1). }
  split; [exact RG|]. split; [exact BLK|].
  split.
  { destruct WRb as (WS & WW & WZ). split; [exact (WRT _ _ WS)|].
    split; [intros WNZ; exact (WRT _ _ (WW WNZ))| exact (WRT _ _ WZ)]. }
  split; [exact APt| exact IV].
Qed.

 
Lemma grf_inf_at_map : forall za zf hdr (m : mem) L L' HA pv z s S W h,
  ZiRepP.srep_inf_at_hz za zf hdr m L HA pv z s S W h -> (forall b, In b (gz_inf_blks s) -> L' b = L b) ->
  ZiRepP.srep_inf_at_hz za zf hdr m L' HA pv z s S W h.
Proof.
  intros za zf hdr m L L' HA pv z s S W h SAt EQ.
  destruct SAt as (ZS & GZ & SC & AR & WN & RG & BLK & WRb & APt & IV).
  assert (MV : forall b ptr n, In b (gz_inf_blks s) -> grant_at_hz hdr L b ptr n -> grant_at_hz hdr L' b ptr n).
  { intros b ptr n Hin (blk & LB & E & R). exists blk. rewrite (EQ b Hin). exact (conj LB (conj E R)). }
  destruct BLK as (GS & GW).
  unfold ZiRepP.srep_inf_at_hz.
  refine (conj ZS (conj GZ (conj SC (conj AR (conj WN (conj RG (conj _ (conj WRb (conj APt IV))))))))).
  unfold ZiRepP.isk_blocks_hz. split; [exact (MV _ _ _ (grf_in_inf_self s) GS)|].
  unfold ogrant_at_hz in *. destruct (is_window_blk s) as [b|] eqn:EB.
  - exact (MV _ _ _ (grf_in_inf_win s b EB) GW).
  - exact GW.
Qed.

Lemma grf_inf_frame_ok : GzStateP.GZ_INFREP_FRAME GzRepsC.gz_infrepC.
Proof.
  unfold GzStateP.GZ_INFREP_FRAME, GzRepsC.gz_infrepC.
  intros m L pv z st a bs (HA & H) A0 A1 ZF WA. exists HA.
  unfold ZiRepP.srep_inf_h, ZiRepP.srep_inf_hz in *. destruct H as (s' & SQ & S & W & h & SAt).
  exists s'. split; [exact SQ|]. exists S, W, h.
  pose proof (grf_seq_inf_blks st s' SQ) as IB.
  apply (grf_inf_at_frame _ _ _ m _ L HA pv z s' S W h grf_hdr_zc SAt).
  - intros x Hx Hk. apply (grf_write_agree m a bs pv L (gz_inf_blks st) A0 A1 ZF WA x Hx).
    rewrite <- IB. exact Hk.
  - intros lo hi Hs. exact (Frame.stk_write psegsS m lo hi a bs Hs A0 A1).
  - intros A n Hw. exact (Mem.wr_at_write psegsS m A n (wa a) bs Hw).
Qed.

Lemma grf_inf_heap_frame_ok : GzStateP.GZ_INFREP_HEAP_FRAME DPSImg.psegsS GzRepsC.gz_infrepC.
Proof.
  unfold GzStateP.GZ_INFREP_HEAP_FRAME, GzRepsC.gz_infrepC.
  intros m m' L L' pv z st (HA & H) EL MO AG. exists HA.
  unfold ZiRepP.srep_inf_h, ZiRepP.srep_inf_hz in *. destruct H as (s' & SQ & S & W & h & SAt).
  exists s'. split; [exact SQ|]. exists S, W, h.
  pose proof (grf_seq_inf_blks st s' SQ) as IB.
  apply (grf_inf_at_map _ _ _ m' L L'); [| rewrite IB; exact EL].
  apply (grf_inf_at_frame _ _ _ m m' L HA pv z s' S W h grf_hdr_zc SAt).
  - intros x _ Hk. apply AG. rewrite <- IB. exact Hk.
  - intros lo hi Hs. exact (grf_stk_wmono m m' lo hi Hs MO).
  - intros A n Hw. exact (Frame.wr_at_transport DPSImg.psegsS m m' A n Hw MO).
Qed.

 
 
 

Lemma grf_in_def_self : forall ds, In (ds_self_blk ds) (gz_def_blks ds).
Proof. intros ds. left. reflexivity. Qed.
Lemma grf_in_def_opt : forall ds b, (ds_window_blk ds = Some b \/ ds_prev_blk ds = Some b \/ ds_head_blk ds = Some b
                                      \/ ds_pending_buf_blk ds = Some b) -> In b (gz_def_blks ds).
Proof.
  intros ds b H. unfold gz_def_blks. right. rewrite !in_app_iff.
  destruct H as [E|[E|[E|E]]]; rewrite E; cbn [gz_oblk In].
  - left. left. reflexivity.
  - right. left. left. reflexivity.
  - right. right. left. left. reflexivity.
  - right. right. right. left. reflexivity.
Qed.

 
Lemma grf_deq_def_blks : forall ds ds', ZdDeqU.DEQs ds ds' -> gz_def_blks ds' = gz_def_blks ds.
Proof. intros ds ds' DQ. exact (ZdTwinU.DEQs_def_blks ds ds' DQ). Qed.

 
Lemma grf_lib_def_blks : forall ds, LibInvD.def_blks ds = gz_def_blks ds.
Proof. intros ds. reflexivity. Qed.

Lemma grf_ds_scalars_agree : forall (m m' : mem) S p ds0, DS6p.ds6p_scalars m S p ds0 ->
  (forall x, S <= x < S + 5968 -> m' (wa x) = m (wa x)) -> 0 <= S -> S + 5968 <= 2^64 -> DS6p.ds6p_scalars m' S p ds0.
Proof.
  intros m m' S p ds0 SC AG B0 B1. unfold DS6p.ds6p_scalars in *.
  exact (grf_fields_agree_in DPSImg.psegsS m m' S _ _ DS6p.ds6p_SIZE SC DS6p.ds6p_layout_within AG B0 B1).
Qed.

Lemma grf_ds_arrays_agree : forall (m m' : mem) S ds, DS6p.ds6p_arrays m S ds ->
  (forall x, S <= x < S + 5968 -> m' (wa x) = m (wa x)) -> 0 <= S -> S + 5968 <= 2^64 -> DS6p.ds6p_arrays m' S ds.
Proof.
  intros m m' S ds AR AG B0 B1. unfold DS6p.ds6p_arrays, DSLayout.dsl_arrays in *.
  destruct AR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  repeat split; (eapply grf_cells_agree_in; [eassumption | exact AG | lia | lia | lia | lia | right; lia]).
Qed.

 
Lemma grf_def_at_frame : forall za zf hdr (m m' : mem) L HA pv z ds S p gh, 0 <= hdr ->
  ZdRepP.srep_at_hz za zf hdr m L HA pv z ds S p gh ->
  (forall x, 0 <= x < 2^64 -> GzStateP.gz_zs_kept pv x \/ GzStateP.gz_blks_fp L (gz_def_blks ds) x ->
             m' (wa x) = m (wa x)) ->
  (forall lo hi, Frame.stk psegsS m lo hi -> Frame.stk psegsS m' lo hi) ->
  (forall A n, wr_at psegsS m A n -> wr_at psegsS m' A n) ->
  ZdRepP.srep_at_hz za zf hdr m' L HA pv z ds S p gh.
Proof.
  intros za zf hdr m m' L HA pv z ds S p gh H0 SAt AG STK WRT.
  destruct SAt as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & DR & DZ & DB & WA & PA & HD & PB & BLK & WR & AP & IV).
  pose proof BLK as (GS & GW & GP & GH & GB & _).
  pose proof IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SLO & SHI & WLO & WHI & PLO & PHI & HLO & HHI
                    & BLO & BHI & _).
  assert (BS : 0 <= S /\ S + 5968 <= 2^64) by (clear - S0 SHI; unfold DS6p.ds6p_SIZE in SHI; lia).
  assert (BW : 0 <= DSLayout.p_window p /\ DSLayout.p_window p + arr_len (ds_window ds) <= 2^64)
    by (clear - WLO WHI; lia).
  assert (BP : 0 <= DSLayout.p_prev p /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= 2^64)
    by (clear - PLO PHI; lia).
  assert (BH : 0 <= DSLayout.p_head p /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= 2^64)
    by (clear - HLO HHI; lia).
  assert (BB : 0 <= DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= 2^64)
    by (clear - BLO BHI; lia).
  pose proof (grf_zsrep_pv _ _ _ _ _ _ ZS) as BV.
  assert (AGK : forall x, GzStateP.gz_zs_kept pv x -> m' (wa x) = m (wa x)).
  { intros x Hx. apply AG; [clear - BV Hx; unfold GzStateP.gz_zs_kept in Hx; lia| left; exact Hx]. }
  assert (AGT : forall x, S <= x < S + 5968 -> m' (wa x) = m (wa x))
    by exact (grf_ag_grant m m' _ L (gz_def_blks ds) hdr _ S _ AG H0 GS (grf_in_def_self ds) (proj1 BS) (proj2 BS)).
  pose proof (grf_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GW
                (fun b E => grf_in_def_opt ds b (or_introl E)) (proj1 BW) (proj2 BW)) as AGW.
  pose proof (grf_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GP
                (fun b E => grf_in_def_opt ds b (or_intror (or_introl E))) (proj1 BP) (proj2 BP)) as AGP.
  pose proof (grf_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GH
                (fun b E => grf_in_def_opt ds b (or_intror (or_intror (or_introl E)))) (proj1 BH) (proj2 BH)) as AGH.
  pose proof (grf_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GB
                (fun b E => grf_in_def_opt ds b (or_intror (or_intror (or_intror E)))) (proj1 BB) (proj2 BB)) as AGB.
  unfold DS6p.ds6p_windowA, DS6p.ds6p_prevA, DS6p.ds6p_headA, DS6p.ds6p_pendA in WA, PA, HD, PB.
  unfold ZdRepP.srep_at_hz, DS6p.ds6p_windowA, DS6p.ds6p_prevA, DS6p.ds6p_headA, DS6p.ds6p_pendA.
  split; [exact (grf_zsrep_frame za zf m m' pv S z ZS AGK STK)|].
  split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [exact GZ|].
  split; [exact (grf_ds_scalars_agree m m' S p _ SC AGT (proj1 BS) (proj2 BS))|].
  split; [exact (grf_ds_arrays_agree m m' S ds AR AGT (proj1 BS) (proj2 BS))|].
  split; [exact TL|]. split; [exact DR|]. split; [exact DZ|]. split; [exact DB|].
  split; [exact (grf_cells_s1_agree DPSImg.psegsS m m' _ _ _ WA AGW (proj1 BW) (proj2 BW))|].
  split; [exact (grf_cells_s2_agree DPSImg.psegsS m m' _ _ _ PA AGP (proj1 BP) (proj2 BP))|].
  split; [exact (grf_cells_s2_agree DPSImg.psegsS m m' _ _ _ HD AGH (proj1 BH) (proj2 BH))|].
  split; [exact (grf_cells_s1_agree DPSImg.psegsS m m' _ _ _ PB AGB (proj1 BB) (proj2 BB))|].
  split; [exact BLK|].
  split.
  { destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    exact (conj (WRT _ _ W1) (conj (WRT _ _ W2) (conj (WRT _ _ W3) (conj (WRT _ _ W4) (conj (WRT _ _ W5) (WRT _ _ W6)))))). }
  split; [exact AP| exact IV].
Qed.

 
Lemma grf_def_at_map : forall za zf hdr (m : mem) L L' HA pv z ds S p gh,
  ZdRepP.srep_at_hz za zf hdr m L HA pv z ds S p gh -> (forall b, In b (gz_def_blks ds) -> L' b = L b) ->
  ZdRepP.srep_at_hz za zf hdr m L' HA pv z ds S p gh.
Proof.
  intros za zf hdr m L L' HA pv z ds S p gh SAt EQ.
  destruct SAt as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & DR & DZ & DB & WA & PA & HD & PB & BLK & WR & AP & IV).
  assert (MV : forall b ptr n, In b (gz_def_blks ds) -> grant_at_hz hdr L b ptr n -> grant_at_hz hdr L' b ptr n).
  { intros b ptr n Hin (blk & LB & E & R). exists blk. rewrite (EQ b Hin). exact (conj LB (conj E R)). }
  assert (MS : forall ob ptr n, (forall b, ob = Some b -> In b (gz_def_blks ds)) ->
                 ZdRepP.sgrant_at_hz hdr L ob ptr n -> ZdRepP.sgrant_at_hz hdr L' ob ptr n).
  { intros ob ptr n IN (b & Eb & G). exists b. exact (conj Eb (MV b ptr n (IN b Eb) G)). }
  destruct BLK as (GS & GW & GP & GH & GB & BO).
  unfold ZdRepP.srep_at_hz.
  do 16 (split; [assumption|]).
  split; [|exact (conj WR (conj AP IV))].
  unfold ZdRepP.dsk_blocks_hz.
  split; [exact (MV _ _ _ (grf_in_def_self ds) GS)|].
  split; [exact (MS _ _ _ (fun b E => grf_in_def_opt ds b (or_introl E)) GW)|].
  split; [exact (MS _ _ _ (fun b E => grf_in_def_opt ds b (or_intror (or_introl E))) GP)|].
  split; [exact (MS _ _ _ (fun b E => grf_in_def_opt ds b (or_intror (or_intror (or_introl E)))) GH)|].
  split; [exact (MS _ _ _ (fun b E => grf_in_def_opt ds b (or_intror (or_intror (or_intror E)))) GB)|].
  intros b blk Hin Hb. apply (BO b blk Hin).
  rewrite grf_lib_def_blks in Hin. rewrite <- (EQ b Hin). exact Hb.
Qed.

Lemma grf_def_frame_ok : GzStateP.GZ_DEFREP_FRAME GzRepsC.gz_defrepC.
Proof.
  unfold GzStateP.GZ_DEFREP_FRAME, GzRepsC.gz_defrepC.
  intros m L pv z ds a bs (HA & H) A0 A1 ZF WA. exists HA.
  unfold ZdRepP.srep_def_h, ZdRepP.srep_def_hz in *.
  destruct H as (ds' & DQ & (S & p & gh & SAt) & RST).
  exists ds'. split; [exact DQ|]. split; [|exact RST].
  exists S, p, gh.
  pose proof (grf_deq_def_blks ds ds' DQ) as IB.
  apply (grf_def_at_frame _ _ _ m _ L HA pv z ds' S p gh grf_hdr_zc SAt).
  - intros x Hx Hk. apply (grf_write_agree m a bs pv L (gz_def_blks ds) A0 A1 ZF WA x Hx).
    rewrite <- IB. exact Hk.
  - intros lo hi Hs. exact (Frame.stk_write psegsS m lo hi a bs Hs A0 A1).
  - intros A n Hw. exact (Mem.wr_at_write psegsS m A n (wa a) bs Hw).
Qed.

Lemma grf_def_heap_frame_ok : GzStateP.GZ_DEFREP_HEAP_FRAME DPSImg.psegsS GzRepsC.gz_defrepC.
Proof.
  unfold GzStateP.GZ_DEFREP_HEAP_FRAME, GzRepsC.gz_defrepC.
  intros m m' L L' pv z ds (HA & H) EL MO AG. exists HA.
  unfold ZdRepP.srep_def_h, ZdRepP.srep_def_hz in *.
  destruct H as (ds' & DQ & (S & p & gh & SAt) & RST).
  exists ds'. split; [exact DQ|]. split; [|exact RST].
  exists S, p, gh.
  pose proof (grf_deq_def_blks ds ds' DQ) as IB.
  apply (grf_def_at_map _ _ _ m' L L'); [| rewrite IB; exact EL].
  apply (grf_def_at_frame _ _ _ m m' L HA pv z ds' S p gh grf_hdr_zc SAt).
  - intros x _ Hk. apply AG. rewrite <- IB. exact Hk.
  - intros lo hi Hs. exact (grf_stk_wmono m m' lo hi Hs MO).
  - intros A n Hw. exact (Frame.wr_at_transport DPSImg.psegsS m m' A n Hw MO).
Qed.

 
 
 

Lemma grf_rhinv_frame_ok : GzStateP.GZ_RHINV_FRAME DPSImg.psegsS GzRepsC.gz_rhinvC.
Proof.
  unfold GzStateP.GZ_RHINV_FRAME, GzStateP.GZ_HINV_FRAME.
  intros m m' L L' p g H _ _ _. exact H.
Qed.

 
 
 

Theorem gz_infrepC_frame : GzStateP.GZ_INFREP_FRAME GzRepsC.gz_infrepC.
Proof. exact grf_inf_frame_ok. Qed.

Theorem gz_infrepC_heap_frame : GzStateP.GZ_INFREP_HEAP_FRAME DPSImg.psegsS GzRepsC.gz_infrepC.
Proof. exact grf_inf_heap_frame_ok. Qed.

Theorem gz_defrepC_frame : GzStateP.GZ_DEFREP_FRAME GzRepsC.gz_defrepC.
Proof. exact grf_def_frame_ok. Qed.

Theorem gz_defrepC_heap_frame : GzStateP.GZ_DEFREP_HEAP_FRAME DPSImg.psegsS GzRepsC.gz_defrepC.
Proof. exact grf_def_heap_frame_ok. Qed.

Theorem gz_rhinvC_frame : GzStateP.GZ_RHINV_FRAME DPSImg.psegsS GzRepsC.gz_rhinvC.
Proof. exact grf_rhinv_frame_ok. Qed.

 
 
 

 
Lemma grf_zsrep_agree : forall za zf (m m' : mem) pv S z, zsrep_hz za zf m pv S z ->
  (forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)) -> zsrep_hz za zf m' pv S z.
Proof.
  intros za zf m m' pv S z ZS AG. unfold zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9)
                  & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegsS m (pv + off) cs -> 0 <= off /\ off + Z.of_nat (cells_size cs) <= 112 ->
                rw_cells psegsS m' (pv + off) cs).
  { intros off cs H O. apply (grf_rw_cells_agree psegsS m m' _ cs H). intros x Hx. apply AG. clear - O Hx. lia. }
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

 
Lemma grf_inf_at_agree : forall za zf hdr (m m' : mem) L HA pv z s S W h, 0 <= hdr ->
  ZiRepP.srep_inf_at_hz za zf hdr m L HA pv z s S W h ->
  (forall x, 0 <= x < 2^64 -> (pv <= x < pv + 112) \/ GzStateP.gz_blks_fp L (gz_inf_blks s) x ->
             m' (wa x) = m (wa x)) ->
  ZiRepP.srep_inf_at_hz za zf hdr m' L HA pv z s S W h.
Proof.
  intros za zf hdr m m' L HA pv z s S W h H0 SAt AG.
  destruct SAt as (ZS & GZ & SC & AR & WN & RG & BLK & WRb & APt & IV).
  pose proof BLK as (GS & GW).
  pose proof IV as (_ & (SP & _) & SHI & _ & WP & _).
  assert (BS : 0 <= S /\ S + 7176 <= 2^64)
    by (clear - SP SHI; unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SHI; lia).
  assert (AGT : forall x, S <= x < S + 7176 -> m' (wa x) = m (wa x))
    by exact (grf_ag_grant m m' _ L (gz_inf_blks s) hdr (is_self_blk s) S ZiRepP.IS_SIZE AG H0 GS
                (grf_in_inf_self s) (proj1 BS) (proj2 BS)).
  assert (AGW : W <> 0 -> 0 <= W /\ W + arr_len (is_window s) <= 2^64 /\
                  forall x, W <= x < W + arr_len (is_window s) -> m' (wa x) = m (wa x)).
  { intros WNZ. destruct (WP WNZ) as (_ & _ & (W0 & _) & WHI).
    assert (BW : 0 <= W /\ W + arr_len (is_window s) <= 2^64) by (clear - W0 WHI; lia).
    split; [exact (proj1 BW)|]. split; [exact (proj2 BW)|].
    unfold ogrant_at_hz in GW. destruct (is_window_blk s) as [b|] eqn:EB; [|exfalso; exact (WNZ GW)].
    exact (grf_ag_grant m m' _ L (gz_inf_blks s) hdr b W _ AG H0 GW (grf_in_inf_win s b EB) (proj1 BW) (proj2 BW)). }
  pose proof (grf_zsrep_pv _ _ _ _ _ _ ZS) as BV.
  assert (AGZ : forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)).
  { intros x Hx. apply AG; [clear - BV Hx; lia| left; exact Hx]. }
  unfold ZiRepP.srep_inf_at_hz.
  split; [exact (grf_zsrep_agree za zf m m' pv S z ZS AGZ)|].
  split; [exact GZ|].
  split; [exact (grf_is6_scalars_agree m m' S _ _ SC AGT (proj1 BS) (proj2 BS))|].
  split; [exact (grf_is6_arrays_agree m m' S s AR AGT (proj1 BS) (proj2 BS))|].
  split.
  { intros WNZ. destruct (AGW WNZ) as (W0 & W1 & AGW').
    exact (grf_cells_s1_agree DPSImg.psegsS m m' W _ _ (WN WNZ) AGW' W0 W1). }
  split; [exact RG|]. split; [exact BLK|].
  split.
  { destruct WRb as (WS & WW & WZ). split.
    - apply (grf_wr_at_agree psegsS m m' S _ WS). intros x Hx. apply AGT. exact Hx.
    - split.
      + intros WNZ. destruct (AGW WNZ) as (_ & _ & AGW'). exact (grf_wr_at_agree psegsS m m' W _ (WW WNZ) AGW').
      + exact (grf_wr_at_agree psegsS m m' pv 112 WZ AGZ). }
  split; [exact APt| exact IV].
Qed.

 
Lemma grf_def_at_agree : forall za zf hdr (m m' : mem) L HA pv z ds S p gh, 0 <= hdr ->
  ZdRepP.srep_at_hz za zf hdr m L HA pv z ds S p gh ->
  (forall x, 0 <= x < 2^64 -> (pv <= x < pv + 112) \/ GzStateP.gz_blks_fp L (gz_def_blks ds) x ->
             m' (wa x) = m (wa x)) ->
  ZdRepP.srep_at_hz za zf hdr m' L HA pv z ds S p gh.
Proof.
  intros za zf hdr m m' L HA pv z ds S p gh H0 SAt AG.
  destruct SAt as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & DR & DZ & DB & WA & PA & HD & PB & BLK & WR & AP & IV).
  pose proof BLK as (GS & GW & GP & GH & GB & _).
  pose proof IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SLO & SHI & WLO & WHI & PLO & PHI & HLO & HHI
                    & BLO & BHI & _).
  assert (BS : 0 <= S /\ S + 5968 <= 2^64) by (clear - S0 SHI; unfold DS6p.ds6p_SIZE in SHI; lia).
  assert (BW : 0 <= DSLayout.p_window p /\ DSLayout.p_window p + arr_len (ds_window ds) <= 2^64)
    by (clear - WLO WHI; lia).
  assert (BP : 0 <= DSLayout.p_prev p /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= 2^64)
    by (clear - PLO PHI; lia).
  assert (BH : 0 <= DSLayout.p_head p /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= 2^64)
    by (clear - HLO HHI; lia).
  assert (BB : 0 <= DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= 2^64)
    by (clear - BLO BHI; lia).
  pose proof (grf_zsrep_pv _ _ _ _ _ _ ZS) as BV.
  assert (AGZ : forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)).
  { intros x Hx. apply AG; [clear - BV Hx; lia| left; exact Hx]. }
  assert (AGT : forall x, S <= x < S + 5968 -> m' (wa x) = m (wa x))
    by exact (grf_ag_grant m m' _ L (gz_def_blks ds) hdr _ S _ AG H0 GS (grf_in_def_self ds) (proj1 BS) (proj2 BS)).
  pose proof (grf_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GW
                (fun b E => grf_in_def_opt ds b (or_introl E)) (proj1 BW) (proj2 BW)) as AGW.
  pose proof (grf_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GP
                (fun b E => grf_in_def_opt ds b (or_intror (or_introl E))) (proj1 BP) (proj2 BP)) as AGP.
  pose proof (grf_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GH
                (fun b E => grf_in_def_opt ds b (or_intror (or_intror (or_introl E)))) (proj1 BH) (proj2 BH)) as AGH.
  pose proof (grf_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GB
                (fun b E => grf_in_def_opt ds b (or_intror (or_intror (or_intror E)))) (proj1 BB) (proj2 BB)) as AGB.
  unfold DS6p.ds6p_windowA, DS6p.ds6p_prevA, DS6p.ds6p_headA, DS6p.ds6p_pendA in WA, PA, HD, PB.
  unfold ZdRepP.srep_at_hz, DS6p.ds6p_windowA, DS6p.ds6p_prevA, DS6p.ds6p_headA, DS6p.ds6p_pendA.
  split; [exact (grf_zsrep_agree za zf m m' pv S z ZS AGZ)|].
  split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [exact GZ|].
  split; [exact (grf_ds_scalars_agree m m' S p _ SC AGT (proj1 BS) (proj2 BS))|].
  split; [exact (grf_ds_arrays_agree m m' S ds AR AGT (proj1 BS) (proj2 BS))|].
  split; [exact TL|]. split; [exact DR|]. split; [exact DZ|]. split; [exact DB|].
  split; [exact (grf_cells_s1_agree DPSImg.psegsS m m' _ _ _ WA AGW (proj1 BW) (proj2 BW))|].
  split; [exact (grf_cells_s2_agree DPSImg.psegsS m m' _ _ _ PA AGP (proj1 BP) (proj2 BP))|].
  split; [exact (grf_cells_s2_agree DPSImg.psegsS m m' _ _ _ HD AGH (proj1 BH) (proj2 BH))|].
  split; [exact (grf_cells_s1_agree DPSImg.psegsS m m' _ _ _ PB AGB (proj1 BB) (proj2 BB))|].
  split; [exact BLK|].
  split.
  { destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [apply (grf_wr_at_agree psegsS m m' S _ W1); intros x Hx; apply AGT; exact Hx|].
    split; [exact (grf_wr_at_agree psegsS m m' _ _ W2 AGW)|].
    split; [exact (grf_wr_at_agree psegsS m m' _ _ W3 AGP)|].
    split; [exact (grf_wr_at_agree psegsS m m' _ _ W4 AGH)|].
    split; [exact (grf_wr_at_agree psegsS m m' _ _ W5 AGB)|].
    rewrite PS in W6 |- *. exact (grf_wr_at_agree psegsS m m' pv 112 W6 AGZ). }
  split; [exact AP| exact IV].
Qed.

 
Lemma gz_infrepC_agree : forall (m m' : word -> option byte) (L L' : N -> option block) (pv : Z) (z : ZIface.zstrm)
    (st : InflateState.inflate_state),
  GzRepsC.gz_infrepC m L pv z st -> (forall b, In b (GzStateS.gz_inf_blks st) -> L' b = L b) ->
  (forall a, (pv <= a < pv + 112) \/ GzStateP.gz_blks_fp L (GzStateS.gz_inf_blks st) a -> m' (wa a) = m (wa a)) ->
  GzRepsC.gz_infrepC m' L' pv z st.
Proof.
  intros m m' L L' pv z st (HA & H) EL AG. exists HA.
  unfold ZiRepP.srep_inf_h, ZiRepP.srep_inf_hz in *. destruct H as (s' & SQ & S & W & h & SAt).
  exists s'. split; [exact SQ|]. exists S, W, h.
  pose proof (grf_seq_inf_blks st s' SQ) as IB.
  apply (grf_inf_at_map _ _ _ m' L L'); [| rewrite IB; exact EL].
  apply (grf_inf_at_agree _ _ _ m m' L HA pv z s' S W h grf_hdr_zc SAt).
  intros x _ Hk. apply AG. rewrite <- IB. exact Hk.
Qed.

Lemma gz_defrepC_agree : forall (m m' : word -> option byte) (L L' : N -> option block) (pv : Z) (z : ZIface.zstrm)
    (ds : DeflateState.deflate_state),
  GzRepsC.gz_defrepC m L pv z ds -> (forall b, In b (GzStateS.gz_def_blks ds) -> L' b = L b) ->
  (forall a, (pv <= a < pv + 112) \/ GzStateP.gz_blks_fp L (GzStateS.gz_def_blks ds) a -> m' (wa a) = m (wa a)) ->
  GzRepsC.gz_defrepC m' L' pv z ds.
Proof.
  intros m m' L L' pv z ds (HA & H) EL AG. exists HA.
  unfold ZdRepP.srep_def_h, ZdRepP.srep_def_hz in *.
  destruct H as (ds' & DQ & (S & p & gh & SAt) & RST).
  exists ds'. split; [exact DQ|]. split; [|exact RST].
  exists S, p, gh.
  pose proof (grf_deq_def_blks ds ds' DQ) as IB.
  apply (grf_def_at_map _ _ _ m' L L'); [| rewrite IB; exact EL].
  apply (grf_def_at_agree _ _ _ m m' L HA pv z ds' S p gh grf_hdr_zc SAt).
  intros x _ Hk. apply AG. rewrite <- IB. exact Hk.
Qed.
