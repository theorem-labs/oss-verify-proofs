(*         (ZD2_U, deflateSetDictionary,           ): model facts for setdict's E1 body (SetDict6uC). (1) avo: fill_window
   and setdict_outer never read strm->avail_out, so they commute with setting it (the call's model has avail_out 0, the
   memory holds the driver's value, and fill_window's representation reads every z_stream scalar). (2) the outer loop's
   invariants across fill_window (DeflInvFw's fwt facts) and across the insert loop (only ins_h, prev, head change).
   Model only: no D6U / DU file. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel FillWinModel DeflateInvKeep DeflateInv DeflInvFw.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition avo (s : deflate_state) (c : Z) : deflate_state := set_strm s (cset_avail_out (ds_strm s) c).

(** one pass of setdict's insert loop *)
Definition sd_step (s : deflate_state) (str : Z) : deflate_state :=
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
  let s1 := set_ins_h s h in
  let s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) h)) in
  set_head s2 (arr_set (ds_head s2) h (wrap16 str)).

Lemma setdict_inner_step : forall k s str n,
  setdict_inner (S k) s str n
  = if negb (n - 1 =? 0) then setdict_inner k (sd_step s str) (str + 1) (n - 1) else (sd_step s str, str + 1).
Proof. intros k s str n. reflexivity. Qed.

Create HintDb avo.

Section AVO.
Variable c : Z.

Lemma avo_window_size : forall s, ds_window_size (avo s c) = ds_window_size s. Proof. reflexivity. Qed.
Lemma avo_lookahead : forall s, ds_lookahead (avo s c) = ds_lookahead s. Proof. reflexivity. Qed.
Lemma avo_strstart : forall s, ds_strstart (avo s c) = ds_strstart s. Proof. reflexivity. Qed.
Lemma avo_w_size : forall s, ds_w_size (avo s c) = ds_w_size s. Proof. reflexivity. Qed.
Lemma avo_window : forall s, ds_window (avo s c) = ds_window s. Proof. reflexivity. Qed.
Lemma avo_match_start : forall s, ds_match_start (avo s c) = ds_match_start s. Proof. reflexivity. Qed.
Lemma avo_block_start : forall s, ds_block_start (avo s c) = ds_block_start s. Proof. reflexivity. Qed.
Lemma avo_insert : forall s, ds_insert (avo s c) = ds_insert s. Proof. reflexivity. Qed.
Lemma avo_ins_h : forall s, ds_ins_h (avo s c) = ds_ins_h s. Proof. reflexivity. Qed.
Lemma avo_prev : forall s, ds_prev (avo s c) = ds_prev s. Proof. reflexivity. Qed.
Lemma avo_head : forall s, ds_head (avo s c) = ds_head s. Proof. reflexivity. Qed.
Lemma avo_w_mask : forall s, ds_w_mask (avo s c) = ds_w_mask s. Proof. reflexivity. Qed.
Lemma avo_high_water : forall s, ds_high_water (avo s c) = ds_high_water s. Proof. reflexivity. Qed.
Lemma avo_hash_size : forall s, ds_hash_size (avo s c) = ds_hash_size s. Proof. reflexivity. Qed.
Lemma avo_wrap : forall s, ds_wrap (avo s c) = ds_wrap s. Proof. reflexivity. Qed.
Lemma avo_avail_in : forall s, cs_avail_in (ds_strm (avo s c)) = cs_avail_in (ds_strm s). Proof. reflexivity. Qed.
Lemma avo_update_hash : forall s h x, update_hash (avo s c) h x = update_hash s h x. Proof. reflexivity. Qed.
Lemma avo_set_window : forall s v, set_window (avo s c) v = avo (set_window s v) c. Proof. reflexivity. Qed.
Lemma avo_set_match_start : forall s v, set_match_start (avo s c) v = avo (set_match_start s v) c. Proof. reflexivity. Qed.
Lemma avo_set_strstart : forall s v, set_strstart (avo s c) v = avo (set_strstart s v) c. Proof. reflexivity. Qed.
Lemma avo_set_block_start : forall s v, set_block_start (avo s c) v = avo (set_block_start s v) c. Proof. reflexivity. Qed.
Lemma avo_set_insert : forall s v, set_insert (avo s c) v = avo (set_insert s v) c. Proof. reflexivity. Qed.
Lemma avo_set_head : forall s v, set_head (avo s c) v = avo (set_head s v) c. Proof. reflexivity. Qed.
Lemma avo_set_prev : forall s v, set_prev (avo s c) v = avo (set_prev s v) c. Proof. reflexivity. Qed.
Lemma avo_set_ins_h : forall s v, set_ins_h (avo s c) v = avo (set_ins_h s v) c. Proof. reflexivity. Qed.
Lemma avo_set_lookahead : forall s v, set_lookahead (avo s c) v = avo (set_lookahead s v) c. Proof. reflexivity. Qed.
Lemma avo_set_high_water : forall s v, set_high_water (avo s c) v = avo (set_high_water s v) c. Proof. reflexivity. Qed.
Lemma avo_slide_hash : forall s, slide_hash (avo s c) = avo (slide_hash s) c. Proof. reflexivity. Qed.
Lemma avo_fwi_step : forall s str, fwi_step (avo s c) str = avo (fwi_step s str) c. Proof. reflexivity. Qed.
Lemma avo_sd_step : forall s str, sd_step (avo s c) str = avo (sd_step s str) c. Proof. reflexivity. Qed.

Hint Rewrite avo_window_size avo_lookahead avo_strstart avo_w_size avo_window avo_match_start avo_block_start
  avo_insert avo_ins_h avo_prev avo_head avo_w_mask avo_high_water avo_hash_size avo_wrap avo_avail_in avo_update_hash
  avo_set_window avo_set_match_start avo_set_strstart avo_set_block_start avo_set_insert avo_set_head avo_set_prev
  avo_set_ins_h avo_set_lookahead avo_set_high_water avo_slide_hash avo_fwi_step avo_sd_step : avo.

Local Ltac split_ifs :=
  repeat (autorewrite with avo; cbn [fst snd]; cbv beta iota zeta;
          match goal with |- context [if ?b then _ else _] => destruct b end);
  autorewrite with avo; cbn [fst snd]; cbv beta iota zeta.

Lemma avo_fw_slide : forall s ws more, fw_slide (avo s c) ws more = avo (fw_slide s ws more) c.
Proof. intros s ws more. unfold fw_slide. cbv zeta. split_ifs; reflexivity. Qed.

Lemma avo_read_buf : forall s off size,
  read_buf (avo s c) (RB_window off) size = (avo (fst (read_buf s (RB_window off) size)) c, snd (read_buf s (RB_window off) size)).
Proof.
  intros s off size. destruct s. destruct ds_strm. unfold read_buf, avo. dsr.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end; dsr); reflexivity.
Qed.

Lemma avo_fill_window_insert : forall f s str, fill_window_insert f (avo s c) str = avo (fill_window_insert f s str) c.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|].
  rewrite !fill_window_insert_step'. autorewrite with avo.
  destruct (negb (ds_insert s =? 0)); [|reflexivity]. cbv zeta. autorewrite with avo.
  destruct (_ <? MIN_MATCH); [reflexivity | apply IH].
Qed.
Hint Rewrite avo_fw_slide avo_read_buf avo_fill_window_insert : avo.

Lemma avo_fw_insert : forall s, fw_insert (avo s c) = avo (fw_insert s) c.
Proof. intros s. unfold fw_insert. cbv zeta. split_ifs; reflexivity. Qed.
Hint Rewrite avo_fw_insert : avo.

Lemma avo_fill_window_body : forall s ws,
  fill_window_body (avo s c) ws = (avo (fst (fill_window_body s ws)) c, snd (fill_window_body s ws)).
Proof.
  intros s ws. rewrite !fill_window_body_eq. unfold fw_more. autorewrite with avo.
  destruct (ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s); cbv beta iota zeta; autorewrite with avo.
  - destruct (cs_avail_in (ds_strm (fw_slide s ws (wrap32 (ds_window_size s - ds_lookahead s - ds_strstart s)))) =? 0);
      cbn [fst snd]; [reflexivity|].
    destruct (read_buf _ _ _) as [s2 n]. cbn [fst snd]. cbv beta iota zeta. autorewrite with avo. reflexivity.
  - destruct (cs_avail_in (ds_strm s) =? 0); cbn [fst snd]; [reflexivity|].
    destruct (read_buf _ _ _) as [s2 n]. cbn [fst snd]. cbv beta iota zeta. autorewrite with avo. reflexivity.
Qed.

Lemma avo_fill_window_loop : forall f s ws, fill_window_loop f (avo s c) ws = avo (fill_window_loop f s ws) c.
Proof.
  induction f as [|f IH]; intros s ws; [reflexivity|]. cbn [fill_window_loop].
  rewrite avo_fill_window_body. destruct (fill_window_body s ws) as [s1 brk]. cbn [fst snd]. cbv beta iota.
  destruct brk; [reflexivity|]. autorewrite with avo. destruct (_ && _); [apply IH | reflexivity].
Qed.

Lemma avo_fill_window_high : forall s, fill_window_high (avo s c) = avo (fill_window_high s) c.
Proof. intros s. unfold fill_window_high. cbv zeta. split_ifs; reflexivity. Qed.

Lemma avo_fill_window : forall s, fill_window (avo s c) = avo (fill_window s) c.
Proof. intros s. unfold fill_window. rewrite avo_w_size, avo_fill_window_loop. apply avo_fill_window_high. Qed.
Hint Rewrite avo_fill_window : avo.

Lemma avo_setdict_inner : forall k s str n,
  setdict_inner k (avo s c) str n = (avo (fst (setdict_inner k s str n)) c, snd (setdict_inner k s str n)).
Proof.
  induction k as [|k IH]; intros s str n; [reflexivity|].
  rewrite !setdict_inner_step. autorewrite with avo.
  destruct (negb (n - 1 =? 0)); [apply IH | reflexivity].
Qed.

Lemma avo_setdict_outer : forall f s, setdict_outer f (avo s c) = avo (setdict_outer f s) c.
Proof.
  induction f as [|f IH]; intros s; [reflexivity|]. cbn [setdict_outer]. autorewrite with avo.
  destruct (MIN_MATCH <=? ds_lookahead s); [|reflexivity]. cbv zeta.
  rewrite avo_setdict_inner. destruct (setdict_inner _ s _ _) as [s1 str1]. cbn [fst snd]. cbv beta iota.
  autorewrite with avo. apply IH.
Qed.
End AVO.

(* ===================================================================== *)
(** ** the same for set_gzhead: srep_at's struct holds the gzhead pointer, the model an id *)

Definition gzo (s : deflate_state) (c : Z) : deflate_state := set_gzhead s c.

Create HintDb gzo.

Section GZO.
Variable c : Z.

Lemma gzo_window_size : forall s, ds_window_size (gzo s c) = ds_window_size s. Proof. reflexivity. Qed.
Lemma gzo_lookahead : forall s, ds_lookahead (gzo s c) = ds_lookahead s. Proof. reflexivity. Qed.
Lemma gzo_strstart : forall s, ds_strstart (gzo s c) = ds_strstart s. Proof. reflexivity. Qed.
Lemma gzo_w_size : forall s, ds_w_size (gzo s c) = ds_w_size s. Proof. reflexivity. Qed.
Lemma gzo_window : forall s, ds_window (gzo s c) = ds_window s. Proof. reflexivity. Qed.
Lemma gzo_match_start : forall s, ds_match_start (gzo s c) = ds_match_start s. Proof. reflexivity. Qed.
Lemma gzo_block_start : forall s, ds_block_start (gzo s c) = ds_block_start s. Proof. reflexivity. Qed.
Lemma gzo_insert : forall s, ds_insert (gzo s c) = ds_insert s. Proof. reflexivity. Qed.
Lemma gzo_ins_h : forall s, ds_ins_h (gzo s c) = ds_ins_h s. Proof. reflexivity. Qed.
Lemma gzo_prev : forall s, ds_prev (gzo s c) = ds_prev s. Proof. reflexivity. Qed.
Lemma gzo_head : forall s, ds_head (gzo s c) = ds_head s. Proof. reflexivity. Qed.
Lemma gzo_w_mask : forall s, ds_w_mask (gzo s c) = ds_w_mask s. Proof. reflexivity. Qed.
Lemma gzo_high_water : forall s, ds_high_water (gzo s c) = ds_high_water s. Proof. reflexivity. Qed.
Lemma gzo_hash_size : forall s, ds_hash_size (gzo s c) = ds_hash_size s. Proof. reflexivity. Qed.
Lemma gzo_wrap : forall s, ds_wrap (gzo s c) = ds_wrap s. Proof. reflexivity. Qed.
Lemma gzo_avail_in : forall s, cs_avail_in (ds_strm (gzo s c)) = cs_avail_in (ds_strm s). Proof. reflexivity. Qed.
Lemma gzo_update_hash : forall s h x, update_hash (gzo s c) h x = update_hash s h x. Proof. reflexivity. Qed.
Lemma gzo_set_window : forall s v, set_window (gzo s c) v = gzo (set_window s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_match_start : forall s v, set_match_start (gzo s c) v = gzo (set_match_start s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_strstart : forall s v, set_strstart (gzo s c) v = gzo (set_strstart s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_block_start : forall s v, set_block_start (gzo s c) v = gzo (set_block_start s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_insert : forall s v, set_insert (gzo s c) v = gzo (set_insert s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_head : forall s v, set_head (gzo s c) v = gzo (set_head s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_prev : forall s v, set_prev (gzo s c) v = gzo (set_prev s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_ins_h : forall s v, set_ins_h (gzo s c) v = gzo (set_ins_h s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_lookahead : forall s v, set_lookahead (gzo s c) v = gzo (set_lookahead s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_high_water : forall s v, set_high_water (gzo s c) v = gzo (set_high_water s v) c. Proof. reflexivity. Qed.
Lemma gzo_slide_hash : forall s, slide_hash (gzo s c) = gzo (slide_hash s) c. Proof. reflexivity. Qed.
Lemma gzo_fwi_step : forall s str, fwi_step (gzo s c) str = gzo (fwi_step s str) c. Proof. reflexivity. Qed.
Lemma gzo_sd_step : forall s str, sd_step (gzo s c) str = gzo (sd_step s str) c. Proof. reflexivity. Qed.

Hint Rewrite gzo_window_size gzo_lookahead gzo_strstart gzo_w_size gzo_window gzo_match_start gzo_block_start
  gzo_insert gzo_ins_h gzo_prev gzo_head gzo_w_mask gzo_high_water gzo_hash_size gzo_wrap gzo_avail_in gzo_update_hash
  gzo_set_window gzo_set_match_start gzo_set_strstart gzo_set_block_start gzo_set_insert gzo_set_head gzo_set_prev
  gzo_set_ins_h gzo_set_lookahead gzo_set_high_water gzo_slide_hash gzo_fwi_step gzo_sd_step : gzo.

Local Ltac split_ifs :=
  repeat (autorewrite with gzo; cbn [fst snd]; cbv beta iota zeta;
          match goal with |- context [if ?b then _ else _] => destruct b end);
  autorewrite with gzo; cbn [fst snd]; cbv beta iota zeta.

Lemma gzo_fw_slide : forall s ws more, fw_slide (gzo s c) ws more = gzo (fw_slide s ws more) c.
Proof. intros s ws more. unfold fw_slide. cbv zeta. split_ifs; reflexivity. Qed.

Lemma gzo_read_buf : forall s off size,
  read_buf (gzo s c) (RB_window off) size = (gzo (fst (read_buf s (RB_window off) size)) c, snd (read_buf s (RB_window off) size)).
Proof.
  intros s off size. destruct s. destruct ds_strm. unfold read_buf, gzo. dsr.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end; dsr); reflexivity.
Qed.

Lemma gzo_fill_window_insert : forall f s str, fill_window_insert f (gzo s c) str = gzo (fill_window_insert f s str) c.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|].
  rewrite !fill_window_insert_step'. autorewrite with gzo.
  destruct (negb (ds_insert s =? 0)); [|reflexivity]. cbv zeta. autorewrite with gzo.
  destruct (_ <? MIN_MATCH); [reflexivity | apply IH].
Qed.
Hint Rewrite gzo_fw_slide gzo_read_buf gzo_fill_window_insert : gzo.

Lemma gzo_fw_insert : forall s, fw_insert (gzo s c) = gzo (fw_insert s) c.
Proof. intros s. unfold fw_insert. cbv zeta. split_ifs; reflexivity. Qed.
Hint Rewrite gzo_fw_insert : gzo.

Lemma gzo_fill_window_body : forall s ws,
  fill_window_body (gzo s c) ws = (gzo (fst (fill_window_body s ws)) c, snd (fill_window_body s ws)).
Proof.
  intros s ws. rewrite !fill_window_body_eq. unfold fw_more. autorewrite with gzo.
  destruct (ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s); cbv beta iota zeta; autorewrite with gzo.
  - destruct (cs_avail_in (ds_strm (fw_slide s ws (wrap32 (ds_window_size s - ds_lookahead s - ds_strstart s)))) =? 0);
      cbn [fst snd]; [reflexivity|].
    destruct (read_buf _ _ _) as [s2 n]. cbn [fst snd]. cbv beta iota zeta. autorewrite with gzo. reflexivity.
  - destruct (cs_avail_in (ds_strm s) =? 0); cbn [fst snd]; [reflexivity|].
    destruct (read_buf _ _ _) as [s2 n]. cbn [fst snd]. cbv beta iota zeta. autorewrite with gzo. reflexivity.
Qed.

Lemma gzo_fill_window_loop : forall f s ws, fill_window_loop f (gzo s c) ws = gzo (fill_window_loop f s ws) c.
Proof.
  induction f as [|f IH]; intros s ws; [reflexivity|]. cbn [fill_window_loop].
  rewrite gzo_fill_window_body. destruct (fill_window_body s ws) as [s1 brk]. cbn [fst snd]. cbv beta iota.
  destruct brk; [reflexivity|]. autorewrite with gzo. destruct (_ && _); [apply IH | reflexivity].
Qed.

Lemma gzo_fill_window_high : forall s, fill_window_high (gzo s c) = gzo (fill_window_high s) c.
Proof. intros s. unfold fill_window_high. cbv zeta. split_ifs; reflexivity. Qed.

Lemma gzo_fill_window : forall s, fill_window (gzo s c) = gzo (fill_window s) c.
Proof. intros s. unfold fill_window. rewrite gzo_w_size, gzo_fill_window_loop. apply gzo_fill_window_high. Qed.
Hint Rewrite gzo_fill_window : gzo.

Lemma gzo_setdict_inner : forall k s str n,
  setdict_inner k (gzo s c) str n = (gzo (fst (setdict_inner k s str n)) c, snd (setdict_inner k s str n)).
Proof.
  induction k as [|k IH]; intros s str n; [reflexivity|].
  rewrite !setdict_inner_step. autorewrite with gzo.
  destruct (negb (n - 1 =? 0)); [apply IH | reflexivity].
Qed.

Lemma gzo_setdict_outer : forall f s, setdict_outer f (gzo s c) = gzo (setdict_outer f s) c.
Proof.
  induction f as [|f IH]; intros s; [reflexivity|]. cbn [setdict_outer]. autorewrite with gzo.
  destruct (MIN_MATCH <=? ds_lookahead s); [|reflexivity]. cbv zeta.
  rewrite gzo_setdict_inner. destruct (setdict_inner _ s _ _) as [s1 str1]. cbn [fst snd]. cbv beta iota.
  autorewrite with gzo. apply IH.
Qed.
End GZO.


(* ===================================================================== *)
(** ** the insert loop changes only ins_h, prev and head *)

Definition z3 (s : deflate_state) : deflate_state := set_ins_h (set_prev (set_head s arr0) arr0) 0.

Lemma z3_step : forall s str, z3 (sd_step s str) = z3 s.
Proof. intros s str. reflexivity. Qed.

Lemma z3_inner : forall k s str n, z3 (fst (setdict_inner k s str n)) = z3 s.
Proof.
  induction k as [|k IH]; intros s str n; [reflexivity|].
  rewrite setdict_inner_step. destruct (negb (n - 1 =? 0)); [rewrite IH|]; apply z3_step.
Qed.

Lemma z3_fields : forall s t, z3 t = z3 s ->
  ds_w_size t = ds_w_size s /\ ds_window t = ds_window s /\ ds_window_size t = ds_window_size s
  /\ ds_w_mask t = ds_w_mask s /\ ds_hash_size t = ds_hash_size s /\ ds_hash_mask t = ds_hash_mask s
  /\ ds_hash_shift t = ds_hash_shift s /\ ds_insert t = ds_insert s /\ ds_strstart t = ds_strstart s
  /\ ds_lookahead t = ds_lookahead s /\ ds_match_start t = ds_match_start s /\ ds_high_water t = ds_high_water s
  /\ ds_strm t = ds_strm s /\ ds_wrap t = ds_wrap s /\ ds_block_start t = ds_block_start s.
Proof.
  intros s t E.
  repeat split;
    [ apply (f_equal ds_w_size) in E | apply (f_equal ds_window) in E | apply (f_equal ds_window_size) in E
    | apply (f_equal ds_w_mask) in E | apply (f_equal ds_hash_size) in E | apply (f_equal ds_hash_mask) in E
    | apply (f_equal ds_hash_shift) in E | apply (f_equal ds_insert) in E | apply (f_equal ds_strstart) in E
    | apply (f_equal ds_lookahead) in E | apply (f_equal ds_match_start) in E | apply (f_equal ds_high_water) in E
    | apply (f_equal ds_strm) in E | apply (f_equal ds_wrap) in E | apply (f_equal ds_block_start) in E ];
    exact E.
Qed.

(** fill_window's precondition one outer pass later: the insert loop's state with strstart += lookahead - 2,
    lookahead = 2 *)
Lemma fw_wf_after_inner : forall ws hs s s1,
  fw_wf ws hs s -> z3 s1 = z3 s -> arr_len (ds_prev s1) = ws -> arr_len (ds_head s1) = hs ->
  0 <= ds_ins_h s1 < 2 ^ 32 ->
  (forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s1) i < 65536) ->
  (forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s1) i < 65536) ->
  2 <= ds_lookahead s ->
  fw_wf ws hs (set_lookahead (set_strstart s1 (ds_strstart s + (ds_lookahead s - 2))) 2).
Proof.
  intros ws hs s s1 HW E PL HL IH PB HB L2.
  destruct (z3_fields s s1 E) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
  destruct HW; constructor; dsr; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15;
    try assumption; try lia.
Qed.

(* ===================================================================== *)
(** ** fill_window: input moves into lookahead, strstart - block_start stays, ins_h stays a 16-bit hash *)

Lemma fw_cons : forall ws hs s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  ds_lookahead (fill_window s) + cs_avail_in (ds_strm (fill_window s)) = ds_lookahead s + cs_avail_in (ds_strm s)
  /\ ds_strstart (fill_window s) - ds_block_start (fill_window s) = ds_strstart s - ds_block_start s
  /\ 0 <= ds_ins_h (fill_window s) < 2 ^ 16
  /\ ds_hash_mask (fill_window s) = ds_hash_mask s.
Proof.
  intros ws hs s HW HL Hhm Hih POW.
  pose proof (fw_hash_mask _ _ (fwz_fill_window s)) as EHM.
  unfold fill_window in *. rewrite (wf_ws _ _ _ HW) in *.
  pose proof (wf_look _ _ _ HW) as L0.
  destruct (fw_loop_facts ws hs 263 s HW HL Hhm Hih POW ltac:(change (Z.of_nat 263) with 263; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia))
    as (HW1 & T1 & _ & IH1 & _).
  set (s1 := fill_window_loop 263 s ws) in *.
  destruct (fw_high_facts ws hs s1 HW1) as (_ & _ & _ & Est & Elk & Ebs & _ & Eih & _ & _ & _ & Estrm & _).
  rewrite Est, Elk, Ebs, Eih, Estrm.
  split; [exact (t_cons _ _ T1)|]. split; [exact (t_bs _ _ T1)|]. split; [exact IH1 | exact EHM].
Qed.
