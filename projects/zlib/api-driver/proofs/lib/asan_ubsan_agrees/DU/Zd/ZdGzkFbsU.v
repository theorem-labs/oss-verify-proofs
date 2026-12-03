(*         (Part D, FG (C),           ): the gzhead transfer of fb_safe (RefFlushBlk11), the flush block's safety.
   One congruence walk over fb_safe's 16-let body is past the file time limit, so its dynamic branch is restated in
   stages, each a conversion of the original text: fbx7 (the block the flush sends: stored, static or dynamic), fbt2
   (from X6 on: the block type choice, the send, the tail) and fb_then (the tree builds X1 .. X5 and mb, then fbt2);
   fb_safe_eq states fb_safe through them. Each stage is transferred alone. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel ScanModel SendModel CompressModel BuildTreeModel GenBitlenModel
  RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdGzkTac ZdGzkBtU ZdGzkFbU.
Import ListNotations.
Local Open Scope Z_scope.

(** the block the flush sends (fb_safe's X7) *)
Definition fbx7 (X6 : deflate_state) (buf : option Z) (len last mb : Z) (sto sta : bool) : deflate_state :=
  if sto then tr_stored_block X6 buf len last
  else if sta
  then (let s := send_bits X6 (Z.shiftl STATIC_TREES 1 + last) 3 in
        compress_block s static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl)
  else (let s := send_bits X6 (Z.shiftl DYN_TREES 1 + last) 3 in
        let s := send_all_trees s (ds_l_max_code s + 1) (ds_d_max_code s + 1) (mb + 1) in
        compress_block s (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s)).

Lemma fbx7_gz : forall X6 g buf len last mb sto sta,
  fbx7 (set_gzhead X6 g) buf len last mb sto sta = set_gzhead (fbx7 X6 buf len last mb sto sta) g.
Proof.
  intros. unfold fbx7. destruct sto; [autorewrite with gzsw; reflexivity|].
  (*                (      G12,     speed fix): one bottom-up pass of the gzsw base first (2.5 s u with autorewrite) *)
  destruct sta; cbv zeta; first [ ((rewrite_strat (bottomup (hints gzsw))); reflexivity) | (autorewrite with gzsw; reflexivity) ].
Qed.
#[export] Hint Rewrite fbx7_gz : gzk.

(** from X6 on (the text of fb_safe's dynamic branch, the trees given) *)
Definition fbt2 (PBL : Z) (ds : deflate_state) (buf : option Z) (len last : Z)
    (s0 X1 X2 X3 X4 X5 : deflate_state) (mcl mcd mb : Z) : Prop :=
  let X6 := set_opt_len X5 (wrap64 (ds_opt_len X5 + 3 * (mb + 1) + 5 + 5 + 4)) in
  let opt_lenb := Z.shiftr (wrap64 (ds_opt_len X6 + 3 + 7)) 3 in
  let static_lenb := Z.shiftr (wrap64 (ds_static_len X6 + 3 + 7)) 3 in
  let opt_lenb0 := if (static_lenb <=? opt_lenb) || (ds_strategy X6 =? Z_FIXED) then static_lenb else opt_lenb in
  let sto := (wrap64 (len + 4) <=? opt_lenb0) && match buf with Some _ => true | None => false end in
  let sta := static_lenb =? opt_lenb0 in
  let X7 := fbx7 X6 buf len last mb sto sta in
  bt_safe s0 TL /\ bt_safe X1 TD
  /\ (0 <= mcl /\ mcl + 1 < 573) /\ (forall i, 0 <= i <= mcl -> 0 <= Len X2 TL i <= 15)
  /\ (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl X2 TL) i < 65536)
  /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X2) i < 65536)
  /\ (0 <= mcd /\ mcd + 1 < 61) /\ (forall i, 0 <= i <= mcd -> 0 <= Len X3 TD i <= 15)
  /\ (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl X3 TD) i < 65536)
  /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X3) i < 65536)
  /\ bt_safe X4 TB
  /\ (forall k, 0 <= k < 39 -> 0 <= arr_get (tree_dl X5 TB) k < 65536)
  /\ (0 <= ds_opt_len X5 < 2 ^ 64) /\ (0 <= ds_static_len X5 < 2 ^ 64) /\ (0 <= ds_strategy X5 <= 4)
  /\ (if sto then sto_ok PBL ds X6 buf len last
      else if sta then stat_ok PBL X6 last
      else dyn_ok PBL last X6 mb)
  /\ RefFlushBlk11.tail_ok PBL X7 last.

(** the tree builds, then fbt2 *)
Definition fb_then (PBL : Z) (ds : deflate_state) (buf : option Z) (len last : Z) : Prop :=
  let s0 := if cs_data_type (ds_strm ds) =? Z_UNKNOWN
            then set_strm ds (cset_data_type (ds_strm ds) (detect_data_type ds)) else ds in
  let X1 := build_tree s0 TL in
  let X2 := build_tree X1 TD in
  let mcl := ds_l_max_code X2 in
  let X3 := scan_tree X2 TL mcl in
  let mcd := ds_d_max_code X3 in
  let X4 := scan_tree X3 TD mcd in
  let X5 := build_tree X4 TB in
  let mb := build_bl_tree_loop 17 X5 18 in
  fbt2 PBL ds buf len last s0 X1 X2 X3 X4 X5 mcl mcd mb.

Lemma fb_safe_eq : forall ds buf len last,
  fb_safe ds buf len last <->
  (let PBL := arr_len (ds_pending_buf ds) in
   0 <= ds_level ds < 100 /\ - 2 ^ 31 <= cs_data_type (ds_strm ds) < 2 ^ 31 /\ 0 < PBL
   /\ cs_data_type (ds_strm (tr_flush_block ds buf len last))
        = (if (0 <? ds_level ds) && (cs_data_type (ds_strm ds) =? Z_UNKNOWN) then detect_data_type ds
           else cs_data_type (ds_strm ds))
   /\ if 0 <? ds_level ds then
        (cs_data_type (ds_strm ds) = Z_UNKNOWN -> forall k, 0 <= k < 573 -> 0 <= arr_get (ds_dyn_ltree_fc ds) k < 65536)
        /\ fb_then PBL ds buf len last
      else
        match buf with
        | Some _ => sto_ok PBL ds ds buf len last /\ RefFlushBlk11.tail_ok PBL (tr_stored_block ds buf len last) last
        | None => stat_ok PBL ds last
                  /\ RefFlushBlk11.tail_ok PBL (compress_block (send_bits ds (Z.shiftl STATIC_TREES 1 + last) 3)
                                                 static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl) last
        end).
Proof. intros. split; intros H; exact H. Qed.

Lemma fbt2_gz : forall PBL ds buf len last s0 X1 X2 X3 X4 X5 mcl mcd mb g,
  fbt2 PBL (set_gzhead ds g) buf len last (set_gzhead s0 g) (set_gzhead X1 g) (set_gzhead X2 g) (set_gzhead X3 g)
       (set_gzhead X4 g) (set_gzhead X5 g) mcl mcd mb
  <-> fbt2 PBL ds buf len last s0 X1 X2 X3 X4 X5 mcl mcd mb.
Proof. intros. cbv beta delta [fbt2]. gzkf g. Qed.
#[export] Hint Rewrite fbt2_gz : gzk.

Lemma fb_then_gz : forall PBL ds buf len last g,
  fb_then PBL (set_gzhead ds g) buf len last <-> fb_then PBL ds buf len last.
Proof. intros. cbv beta delta [fb_then]. gzkf g. Qed.
#[export] Hint Rewrite fb_then_gz : gzk.

Lemma fb_safe_gz : forall ds g buf len last, fb_safe (set_gzhead ds g) buf len last <-> fb_safe ds buf len last.
Proof. intros. rewrite !fb_safe_eq. gzkf g. Qed.
