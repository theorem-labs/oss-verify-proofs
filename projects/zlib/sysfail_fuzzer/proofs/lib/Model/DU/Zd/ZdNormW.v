(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateSetters DeflateDeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel FillWinMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
Local Open Scope Z_scope.

Definition amap8 (a : arr) : arr := arr_init (arr_len a) (fun i => wrap8 (arr_get a i)).
Definition normw (s : deflate_state) : deflate_state :=
  set_window (set_pending_buf s (amap8 (ds_pending_buf s))) (amap8 (ds_window s)).

Lemma amap8_len : forall a, arr_len (amap8 a) = arr_len a.
Proof. reflexivity. Qed.
Lemma amap8_get : forall a i, arr_get (amap8 a) i = wrap8 (arr_get a i).
Proof. intros a i. unfold amap8. exact (arr_get_init (arr_len a) (fun j => wrap8 (arr_get a j)) i). Qed.

Lemma wrap8_byte : forall v, 0 <= wrap8 v < 256.
Proof. intros v. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma wrap8_id : forall v, 0 <= v < 256 -> wrap8 v = v.
Proof. intros v H. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma wrap8_mod : forall v, wrap8 v mod 2 ^ 8 = v mod 2 ^ 8.
Proof. intros v. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_mod. lia. Qed.

 
Lemma cells1_wrap8 : forall segs mem P n f, MemRel.cells segs mem P 1 1 n f ->
  MemRel.cells segs mem P 1 1 n (fun i => wrap8 (f i)).
Proof.
  intros segs mem P n f H i Hi. specialize (H i Hi). unfold MemRel.cell in *. rewrite H. f_equal.
  apply FillWinMem.Z_to_le_bytes_eqm. change (8 * Z.of_nat 1) with 8. symmetry. apply wrap8_mod.
Qed.

Lemma normw_window : forall s, ds_window (normw s) = amap8 (ds_window s).
Proof. intros s. unfold normw. autorewrite with dsf. reflexivity. Qed.
Lemma normw_pending_buf : forall s, ds_pending_buf (normw s) = amap8 (ds_pending_buf s).
Proof. intros s. unfold normw. autorewrite with dsf. reflexivity. Qed.

 
Lemma normw_bytes : forall s,
  (forall i, 0 <= i < arr_len (ds_window (normw s)) -> 0 <= arr_get (ds_window (normw s)) i < 256)
  /\ (forall i, 0 <= i < arr_len (ds_pending_buf (normw s)) -> 0 <= arr_get (ds_pending_buf (normw s)) i < 256).
Proof.
  intros s. rewrite normw_window, normw_pending_buf.
  split; intros i _; rewrite amap8_get; apply wrap8_byte.
Qed.

 
Lemma DEQs_normw : forall s1 X, ZdDeqU.DEQs s1 X ->
  (forall i, 0 <= i < ds_high_water s1 -> 0 <= arr_get (ds_window s1) i < 256) ->
  (forall i, ds_pending_out s1 <= i < ds_pending_out s1 + ds_pending s1 -> 0 <= arr_get (ds_pending_buf s1) i < 256) ->
  (forall i, ds_lit_bufsize s1 <= i < ds_lit_bufsize s1 + ds_sym_next s1 -> 0 <= arr_get (ds_pending_buf s1) i < 256) ->
  ZdDeqU.DEQs s1 (normw X).
Proof.
  intros s1 X (DR & HZ & R) BW BP BS.
  unfold ZdDeqU.DEQs. split; [| split; [| exact R]].
  - unfold DREL, DRELh in DR |- *.
    destruct DR as (CORE & MS & PM & LENS & HD & WIN & PB & SB & FL & FD & FB & PRV).
    

    unfold dcoreq in CORE |- *. rewrite ?normw_window, ?normw_pending_buf.
    rewrite !amap8_len.
    split; [exact CORE|]. split; [exact MS|]. split; [exact PM|]. split; [exact LENS|]. split; [exact HD|].
    split; [intros i Hi; rewrite amap8_get, (WIN i Hi); apply wrap8_id; apply BW; lia|].
    split; [intros i Hi; rewrite amap8_get, (PB i Hi); apply wrap8_id; apply BP; lia|].
    split; [intros i Hi; rewrite amap8_get, (SB i Hi); apply wrap8_id; apply BS; lia|].
    split; [exact FL|]. split; [exact FD|]. split; [exact FB| exact PRV].
  -  
    apply (ZdHzNewU.HZ14_by s1 X); [exact HZ | reflexivity |]. unfold normw. autorewrite with dsf. reflexivity.
Qed.
