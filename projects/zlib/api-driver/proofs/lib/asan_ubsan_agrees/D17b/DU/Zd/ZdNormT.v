(*              (Part D, the deflate top, W r3 / F0b,           ): the NORMAL twin of the call. [normT X] is X with every
   array memory holds by its low bytes reduced to them: prev, head, the six tree halves and bl_count to 16 bits, depth to
   8, and the two 32-bit match pointers (match_start, prev_match) to 32 bits. srep_at says nothing about those cells
   beyond their low bytes, so a twin can hold any Z there; the run's SAFE (fw_wf, the arm bridges' DRUN / cty) needs them
   in range (                        ). normT X has the same memory representation as X (srep_at_normT), stays a twin
   wherever the model state's own cells are in range (DEQs_normT), and has cty by construction (cty_normT). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters DeflateDeq Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInvKeep DeflateInv TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel FillWinMem STower DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdNormW.
Import ListNotations.
Local Open Scope Z_scope.

Definition amap16 (a : arr) : arr := arr_init (arr_len a) (fun i => wrap16 (arr_get a i)).

Definition normT (s : deflate_state) : deflate_state :=
  set_prev_match
    (set_match_start
       (set_depth
          (set_bl_count
             (set_bl_tree_dl
                (set_bl_tree_fc
                   (set_dyn_dtree_dl
                      (set_dyn_dtree_fc
                         (set_dyn_ltree_dl
                            (set_dyn_ltree_fc
                               (set_head (set_prev s (amap16 (ds_prev s))) (amap16 (ds_head s)))
                               (amap16 (ds_dyn_ltree_fc s)))
                            (amap16 (ds_dyn_ltree_dl s)))
                         (amap16 (ds_dyn_dtree_fc s)))
                      (amap16 (ds_dyn_dtree_dl s)))
                   (amap16 (ds_bl_tree_fc s)))
                (amap16 (ds_bl_tree_dl s)))
             (amap16 (ds_bl_count s)))
          (amap8 (ds_depth s)))
       (wrap32 (ds_match_start s)))
    (wrap32 (ds_prev_match s)).

Lemma amap16_len : forall a, arr_len (amap16 a) = arr_len a.
Proof. reflexivity. Qed.
Lemma amap16_get : forall a i, arr_get (amap16 a) i = wrap16 (arr_get a i).
Proof. intros a i. unfold amap16. exact (arr_get_init (arr_len a) (fun j => wrap16 (arr_get a j)) i). Qed.

Lemma wrap16_mod16 : forall v, wrap16 v mod 2 ^ 16 = v mod 2 ^ 16.
Proof. intros v. rewrite wrap16_mod. apply Z.mod_mod. lia. Qed.
Lemma wrap32_mod32 : forall v, wrap32 v mod 2 ^ 32 = v mod 2 ^ 32.
Proof. intros v. rewrite wrap32_mod. apply Z.mod_mod. lia. Qed.

(** two-byte cells hold the low 16 bits (any stride, any segments) *)
Lemma cells2_wrap16 : forall segs mem P st n f, MemRel.cells segs mem P st 2 n f ->
  MemRel.cells segs mem P st 2 n (fun i => wrap16 (f i)).
Proof.
  intros segs mem P st n f H i Hi. specialize (H i Hi). unfold MemRel.cell in *. rewrite H. f_equal.
  apply FillWinMem.Z_to_le_bytes_eqm. change (8 * Z.of_nat 2) with 16. symmetry. apply wrap16_mod16.
Qed.
Lemma cells1_wrap8' : forall segs mem P st n f, MemRel.cells segs mem P st 1 n f ->
  MemRel.cells segs mem P st 1 n (fun i => wrap8 (f i)).
Proof.
  intros segs mem P st n f H i Hi. specialize (H i Hi). unfold MemRel.cell in *. rewrite H. f_equal.
  apply FillWinMem.Z_to_le_bytes_eqm. change (8 * Z.of_nat 1) with 8. symmetry. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdNormW.wrap8_mod.
Qed.
Lemma cells_ext : forall segs mem P st w n f g, (forall i, f i = g i) ->
  MemRel.cells segs mem P st w n f -> MemRel.cells segs mem P st w n g.
Proof. intros segs mem P st w n f g E H i Hi. rewrite <- E. exact (H i Hi). Qed.

(** ===== the fields of normT ===== *)
Lemma normT_prev : forall s, ds_prev (normT s) = amap16 (ds_prev s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_head : forall s, ds_head (normT s) = amap16 (ds_head s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_lfc : forall s, ds_dyn_ltree_fc (normT s) = amap16 (ds_dyn_ltree_fc s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_ldl : forall s, ds_dyn_ltree_dl (normT s) = amap16 (ds_dyn_ltree_dl s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_dfc : forall s, ds_dyn_dtree_fc (normT s) = amap16 (ds_dyn_dtree_fc s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_ddl : forall s, ds_dyn_dtree_dl (normT s) = amap16 (ds_dyn_dtree_dl s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_bfc : forall s, ds_bl_tree_fc (normT s) = amap16 (ds_bl_tree_fc s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_bdl : forall s, ds_bl_tree_dl (normT s) = amap16 (ds_bl_tree_dl s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_blc : forall s, ds_bl_count (normT s) = amap16 (ds_bl_count s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_depth : forall s, ds_depth (normT s) = amap8 (ds_depth s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_ms : forall s, ds_match_start (normT s) = wrap32 (ds_match_start s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_pm : forall s, ds_prev_match (normT s) = wrap32 (ds_prev_match s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_core : forall s, dcoreq (normT s) = dcoreq s. Proof. intros s; destruct s; reflexivity. Qed.
(* the fields normT keeps (rewrite lemmas, never conversion: two record shapes compared by conversion can take minutes) *)
Lemma nT_status : forall s, ds_status (normT s) = ds_status s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_pending : forall s, ds_pending (normT s) = ds_pending s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_pending_out : forall s, ds_pending_out (normT s) = ds_pending_out s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_pbs : forall s, ds_pending_buf_size (normT s) = ds_pending_buf_size s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_bi_valid : forall s, ds_bi_valid (normT s) = ds_bi_valid s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_bi_buf : forall s, ds_bi_buf (normT s) = ds_bi_buf s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_wrap : forall s, ds_wrap (normT s) = ds_wrap s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_strstart : forall s, ds_strstart (normT s) = ds_strstart s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_lookahead : forall s, ds_lookahead (normT s) = ds_lookahead s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_w_bits : forall s, ds_w_bits (normT s) = ds_w_bits s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_hash_bits : forall s, ds_hash_bits (normT s) = ds_hash_bits s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_level : forall s, ds_level (normT s) = ds_level s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_w_size : forall s, ds_w_size (normT s) = ds_w_size s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_w_mask : forall s, ds_w_mask (normT s) = ds_w_mask s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_hash_size : forall s, ds_hash_size (normT s) = ds_hash_size s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_hash_mask : forall s, ds_hash_mask (normT s) = ds_hash_mask s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_hash_shift : forall s, ds_hash_shift (normT s) = ds_hash_shift s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_lit_bufsize : forall s, ds_lit_bufsize (normT s) = ds_lit_bufsize s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_window_size : forall s, ds_window_size (normT s) = ds_window_size s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_high_water : forall s, ds_high_water (normT s) = ds_high_water s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_insert : forall s, ds_insert (normT s) = ds_insert s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_gzhead : forall s, ds_gzhead (normT s) = ds_gzhead s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_window : forall s, ds_window (normT s) = ds_window s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_pending_buf : forall s, ds_pending_buf (normT s) = ds_pending_buf s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_heap : forall s, ds_heap (normT s) = ds_heap s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_self_blk : forall s, ds_self_blk (normT s) = ds_self_blk s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_window_blk : forall s, ds_window_blk (normT s) = ds_window_blk s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_prev_blk : forall s, ds_prev_blk (normT s) = ds_prev_blk s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_head_blk : forall s, ds_head_blk (normT s) = ds_head_blk s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_pending_buf_blk : forall s, ds_pending_buf_blk (normT s) = ds_pending_buf_blk s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_strm : forall s, ds_strm (normT s) = ds_strm s. Proof. intros s; destruct s; reflexivity. Qed.
#[local] Hint Rewrite nT_status nT_pending nT_pending_out nT_pbs nT_bi_valid nT_bi_buf nT_wrap nT_strstart nT_lookahead
  nT_w_bits nT_hash_bits nT_level nT_w_size nT_w_mask nT_hash_size nT_hash_mask nT_hash_shift nT_lit_bufsize
  nT_window_size nT_high_water nT_insert nT_gzhead nT_window nT_pending_buf nT_heap nT_self_blk nT_window_blk
  nT_prev_blk nT_head_blk nT_pending_buf_blk nT_strm normT_prev normT_head normT_lfc normT_ldl normT_dfc normT_ddl
  normT_bfc normT_bdl normT_blc normT_depth amap16_len amap8_len : nT.
(* the field lemmas first, the array lengths last: amap16_len also matches ds_prev (normT X) up to conversion, and
   the kernel then has to check that conversion the slow way (one Qed did not finish in 200 s) *)
Ltac nt_rw :=
  rewrite ?nT_status, ?nT_pending, ?nT_pending_out, ?nT_pbs, ?nT_bi_valid, ?nT_bi_buf, ?nT_wrap, ?nT_strstart,
    ?nT_lookahead, ?nT_w_bits, ?nT_hash_bits, ?nT_level, ?nT_w_size, ?nT_w_mask, ?nT_hash_size, ?nT_hash_mask,
    ?nT_hash_shift, ?nT_lit_bufsize, ?nT_window_size, ?nT_high_water, ?nT_insert, ?nT_gzhead, ?nT_window,
    ?nT_pending_buf, ?nT_heap, ?nT_self_blk, ?nT_window_blk, ?nT_prev_blk, ?nT_head_blk, ?nT_pending_buf_blk, ?nT_strm,
    ?normT_prev, ?normT_head, ?normT_lfc, ?normT_ldl, ?normT_dfc, ?normT_ddl, ?normT_bfc, ?normT_bdl, ?normT_blc,
    ?normT_depth;
  rewrite ?amap16_len, ?amap8_len.

(** ===== a twin stays a twin ===== *)
Lemma agree_wrap16 : forall lo hi a b, agree lo hi a b -> (forall i, lo <= i < hi -> 0 <= arr_get a i < 65536) ->
  agree lo hi a (amap16 b).
Proof. intros lo hi a b H R i Hi. rewrite amap16_get, (H i Hi). apply wrap16_id. specialize (R i Hi). lia. Qed.

Lemma prev_agree_wrap16 : forall Ins str ws p1 p2, 0 < ws -> prev_agree Ins str ws p1 p2 ->
  (forall i, 0 <= i < ws -> 0 <= arr_get p1 i < 65536) -> prev_agree Ins str ws p1 (amap16 p2).
Proof.
  intros Ins str ws p1 p2 W H R p Ip Lp. rewrite amap16_get, (H p Ip Lp). apply wrap16_id.
  assert (M : 0 <= p mod ws < ws) by (apply Z.mod_pos_bound; lia). specialize (R _ M). lia.
Qed.

(** a twin of s1 stays a twin after normalisation, when s1's own tree frequencies and match pointers are in range (its
    window / prev / head ranges come with DEQs' dcells) *)
Lemma DEQs_normT : forall s1 X, ZdDeqU.DEQs s1 X -> 0 < ds_w_size s1 ->
  (forall i, 0 <= i < L_CODES -> 0 <= arr_get (ds_dyn_ltree_fc s1) i < 65536) ->
  (forall i, 0 <= i < D_CODES -> 0 <= arr_get (ds_dyn_dtree_fc s1) i < 65536) ->
  (forall i, 0 <= i < BL_CODES -> 0 <= arr_get (ds_bl_tree_fc s1) i < 65536) ->
  0 <= ds_match_start s1 < 2 ^ 32 -> 0 <= ds_prev_match s1 < 2 ^ 32 ->
  ZdDeqU.DEQs s1 (normT X).
Proof.
  intros s1 X (DR & HZ & R) W RL RD RB RMS RPM.
  pose proof R as (_ & _ & _ & (_ & RP & RH) & _).
  unfold ZdDeqU.DEQs. split; [| split; [| exact R]].
  - unfold DREL, DRELh in DR |- *.
    destruct DR as (CORE & MS & PM & LENS & HD & WIN & PB & SB & FL & FD & FB & PRV).
    rewrite normT_core, normT_ms, normT_pm. autorewrite with nT.
    split; [exact CORE|].
    split; [intros C; rewrite (MS C); apply wrap32_id; lia|].
    split; [intros C; rewrite (PM C); apply wrap32_id; lia|].
    split; [exact LENS|].
    split; [exact (agree_wrap16 _ _ _ _ HD RH)|].
    split; [exact WIN|]. split; [exact PB|]. split; [exact SB|].
    split; [exact (agree_wrap16 _ _ _ _ FL RL)|].
    split; [exact (agree_wrap16 _ _ _ _ FD RD)|].
    split; [exact (agree_wrap16 _ _ _ _ FB RB)|].
    intros L0. destruct (PRV L0) as (Ins & HC & PA). exists Ins. split; [exact HC|].
    exact (prev_agree_wrap16 _ _ _ _ _ W PA RP).
  - (* zlib 1.4 (the HZ restatement): the pair reads the twin only through its prev, in the raw agreement *)
    destruct HZ as [HN HR]. split; [| exact HR].
    intros L0 M. destruct (HN L0 M) as (Ins & HC & HB & HE & PA).
    exists Ins. split; [exact HC | split; [exact HB | split; [exact HE |]]].
    rewrite normT_prev. exact (prev_agree_wrap16 _ _ _ _ _ W PA RP).
Qed.

(** ===== the normal twin's cells are in range ===== *)
Lemma u16a_amap16 : forall a, DeflateInvKeep.u16a (amap16 a).
Proof. intros a i _. rewrite amap16_get. apply wrap16_range. Qed.
Lemma u8a_amap8 : forall a, DeflateInvKeep.u8a (amap8 a).
Proof. intros a i _. rewrite amap8_get. apply wrap8_byte. Qed.

(* zin keeps every array but the input, which it empties *)
Lemma zin_arrays : forall s,
  ds_dyn_ltree_fc (DeflateInv.zin s) = ds_dyn_ltree_fc s /\ ds_dyn_ltree_dl (DeflateInv.zin s) = ds_dyn_ltree_dl s
  /\ ds_dyn_dtree_fc (DeflateInv.zin s) = ds_dyn_dtree_fc s /\ ds_dyn_dtree_dl (DeflateInv.zin s) = ds_dyn_dtree_dl s
  /\ ds_bl_tree_fc (DeflateInv.zin s) = ds_bl_tree_fc s /\ ds_bl_tree_dl (DeflateInv.zin s) = ds_bl_tree_dl s
  /\ ds_bl_count (DeflateInv.zin s) = ds_bl_count s /\ ds_depth (DeflateInv.zin s) = ds_depth s
  /\ ds_pending_buf (DeflateInv.zin s) = ds_pending_buf s /\ ds_window (DeflateInv.zin s) = ds_window s
  /\ ds_prev (DeflateInv.zin s) = ds_prev s /\ ds_head (DeflateInv.zin s) = ds_head s
  /\ cs_input (ds_strm (DeflateInv.zin s)) = DeflateInvKeep.arr0.
Proof. intros s. destruct s; repeat split; reflexivity. Qed.

Lemma cty_normT : forall s, ZdRepU.dsk_bytes s -> DeflateInvKeep.cty (DeflateInv.zin (normT s)).
Proof.
  intros s (BW & BP).
  destruct (zin_arrays (normT s)) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13).
  constructor.
  - rewrite E1, normT_lfc. apply u16a_amap16.
  - rewrite E2, normT_ldl. apply u16a_amap16.
  - rewrite E3, normT_dfc. apply u16a_amap16.
  - rewrite E4, normT_ddl. apply u16a_amap16.
  - rewrite E5, normT_bfc. apply u16a_amap16.
  - rewrite E6, normT_bdl. apply u16a_amap16.
  - rewrite E7, normT_blc. apply u16a_amap16.
  - rewrite E8, normT_depth. apply u8a_amap8.
  - rewrite E9, nT_pending_buf. exact BP.
  - rewrite E10, nT_window. exact BW.
  - rewrite E11, normT_prev. apply u16a_amap16.
  - rewrite E12, normT_head. apply u16a_amap16.
  - rewrite E13. exact DeflateInv.u8a_arr0.
Qed.

Lemma normT_ms_range : forall s, 0 <= ds_match_start (normT s) < 2 ^ 32.
Proof. intros s. rewrite normT_ms. apply wrap32_range. Qed.
Lemma normT_pm_range : forall s, 0 <= ds_prev_match (normT s) < 2 ^ 32.
Proof. intros s. rewrite normT_pm. apply wrap32_range. Qed.

(** ===== the same memory representation ===== *)
Lemma prevA_normT : forall (m : word -> option byte) p X, DS6u.ds6u_prevA m p X -> DS6u.ds6u_prevA m p (normT X).
Proof.
  intros m p X H. unfold DS6u.ds6u_prevA in *. rewrite normT_prev, amap16_len.
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_prev X) i))); [intros i; rewrite amap16_get; reflexivity|].
  exact (cells2_wrap16 _ _ _ _ _ _ H).
Qed.
Lemma headA_normT : forall (m : word -> option byte) p X, DS6u.ds6u_headA m p X -> DS6u.ds6u_headA m p (normT X).
Proof.
  intros m p X H. unfold DS6u.ds6u_headA in *. rewrite normT_head, amap16_len.
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_head X) i))); [intros i; rewrite amap16_get; reflexivity|].
  exact (cells2_wrap16 _ _ _ _ _ _ H).
Qed.

Lemma arrays_normT : forall (m : word -> option byte) S X, DS6u.ds6u_arrays m S X -> DS6u.ds6u_arrays m S (normT X).
Proof.
  intros m S X H. unfold DS6u.ds6u_arrays, DSLayout.dsl_arrays in *.
  rewrite normT_lfc, normT_ldl, normT_dfc, normT_ddl, normT_bfc, normT_bdl, normT_blc, normT_depth.
  assert (Eh : ds_heap (normT X) = ds_heap X) by (destruct X; reflexivity). rewrite Eh.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_ltree_fc X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H1)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_ltree_dl X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H2)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_dtree_fc X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H3)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_dtree_dl X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H4)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_bl_tree_fc X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H5)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_bl_tree_dl X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H6)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_bl_count X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H7)]|].
  split; [exact H8|].
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap8 (arr_get (ds_depth X) i))); [intros i; rewrite amap8_get; reflexivity|].
  exact (cells1_wrap8' _ _ _ _ _ _ H9).
Qed.

(** the scalar fields: only match_start / prev_match change, each to a value with the same 4-byte cell *)
Lemma scalars_normT : forall (m : word -> option byte) S p X gh,
  DS6u.ds6u_scalars m S p (set_gzhead X gh) -> DS6u.ds6u_scalars m S p (set_gzhead (normT X) gh).
Proof.
  intros m S p X gh H. unfold DS6u.ds6u_scalars in *.
  refine (STower.fields_eqm_transfer _ _ _ _ _ _ H _).
  destruct X. unfold normT, DS6u.ds6u_vals, DSLayout.dsl_vals, DS6u.ds6u_layout, DSLayout.dsl_layout.
  cbn -[Z.pow Z.modulo wrap32].
  repeat split; first [reflexivity | symmetry; apply wrap32_mod32].
Qed.

Lemma tl_normT : forall X, TreeModel.tree_lens X -> TreeModel.tree_lens (normT X).
Proof. intros X H. unfold TreeModel.tree_lens in *. nt_rw. exact H. Qed.
Lemma rg_normT : forall X, ZdRepU.dsk_ranges X -> ZdRepU.dsk_ranges (normT X).
Proof. intros X H. unfold ZdRepU.dsk_ranges in *. autorewrite with nT. exact H. Qed.
Lemma sz_normT : forall X, ZdRepU.dsizesU X -> ZdRepU.dsizesU (normT X).
Proof.
  intros X H. unfold ZdRepU.dsizesU in *.
  rewrite nT_w_bits, nT_hash_bits, nT_w_size, nT_w_mask, nT_hash_size, nT_hash_mask, nT_hash_shift, nT_lit_bufsize,
    nT_window_size, nT_window, normT_prev, normT_head, nT_pending_buf, nT_pbs, !amap16_len.
  exact H.
Qed.
Lemma by_normT : forall X, ZdRepU.dsk_bytes X -> ZdRepU.dsk_bytes (normT X).
Proof. intros X H. unfold ZdRepU.dsk_bytes in *. autorewrite with nT. exact H. Qed.
Lemma wa_normT : forall (m : word -> option byte) p X, DS6u.ds6u_windowA m p X -> DS6u.ds6u_windowA m p (normT X).
Proof. intros m p X H. unfold DS6u.ds6u_windowA in *. autorewrite with nT. exact H. Qed.
Lemma pba_normT : forall (m : word -> option byte) p X, DS6u.ds6u_pendA m p X -> DS6u.ds6u_pendA m p (normT X).
Proof. intros m p X H. unfold DS6u.ds6u_pendA in *. autorewrite with nT. exact H. Qed.
Lemma bl_normT : forall hdr L X S p, ZdRepU.dsk_blocks_hz hdr L X S p -> ZdRepU.dsk_blocks_hz hdr L (normT X) S p.
Proof. intros hdr L X S p H. unfold ZdRepU.dsk_blocks_hz, ZdRepU.dsk_bout, LibInvD.def_blks in *. nt_rw. exact H. Qed.
Lemma wr_normT : forall (m : word -> option byte) X S p, ZdRepU.dsk_wr m X S p -> ZdRepU.dsk_wr m (normT X) S p.
Proof. intros m X S p H. unfold ZdRepU.dsk_wr in *. nt_rw. exact H. Qed.
Lemma ap_normT : forall pv S p X, ZdRepU.dsk_apart pv S p X -> ZdRepU.dsk_apart pv S p (normT X).
Proof. intros pv S p X H. unfold ZdRepU.dsk_apart in *. nt_rw. exact H. Qed.
Lemma iv_normT : forall X S p, ZdRepU.dsk_inv X S p -> ZdRepU.dsk_inv (normT X) S p.
Proof. intros X S p H. unfold ZdRepU.dsk_inv in *. nt_rw. exact H. Qed.

Lemma srep_at_normT : forall (m : word -> option byte) L HA pv z X S p gh,
  ZdRepU.srep_at m L HA pv z X S p gh -> ZdRepU.srep_at m L HA pv z (normT X) S p gh.
Proof.
  intros m L HA pv z X S p gh H. unfold ZdRepU.srep_at, ZdRepU.srep_at_hz in *.
  destruct H as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & SZ & BY & WA & PA & HDA & PBA & BL & WR & AP & IV).
  split; [exact ZS|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
  split; [rewrite nT_gzhead; exact GZ|].
  split; [exact (scalars_normT m S p X gh SC)|].
  split; [exact (arrays_normT m S X AR)|].
  split; [exact (tl_normT X TL)|].
  split; [exact (rg_normT X RG)|].
  split; [exact (sz_normT X SZ)|].
  split; [exact (by_normT X BY)|].
  split; [exact (wa_normT m p X WA)|].
  split; [exact (prevA_normT m p X PA)|].
  split; [exact (headA_normT m p X HDA)|].
  split; [exact (pba_normT m p X PBA)|].
  split; [exact (bl_normT _ L X S p BL)|].
  split; [exact (wr_normT m X S p WR)|].
  split; [exact (ap_normT pv S p X AP)|].
  exact (iv_normT X S p IV).
Qed.
