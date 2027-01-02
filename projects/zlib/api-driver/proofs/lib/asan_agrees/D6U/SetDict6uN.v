(*         (ZD2_U, deflateSetDictionary,           ): more model facts for setdict's E1 body (SetDict6uC) and its
   bridge. (1) fill_window for ANY ins_h (DeflInvFw.fw_loop_facts asks a 16-bit one): input moves into lookahead,
   strstart - block_start stays, and from lookahead < 3 it ends with lookahead < 3 or a 16-bit ins_h (the insert block
   recomputes ins_h whenever lookahead + insert reaches 3). (2) nm: fill_window and setdict_outer read ins_h and
   match_start only mod 2^32 (update_hash shifts then wraps, the slide wraps match_start), so a state whose two fields
   are changed by multiples of 2^32 gives the same results up to the same change: srep_def holds them as 4-byte cells
   with no range, fill_window_correct asks them in [0, 2^32). Model only. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import AdlerModel FillWinModel DeflateInvKeep DeflateInv DeflInvFw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import SetDict6uM.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_SetDict6uN () := KReplay.lz_vm "##;{I47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tn,7Numbers7BinNums1Z!sD/!tm$5Logic2eq00C9!tfT3D6U:SetDict6uN2kz!ut<3fstC!upe7!up&=setdict_innerK!uK;1C!s@78eq_ind_r!x9<4prod!vK4!sF-bool!xZ>4negbC56Stdlib6ZArith6BinInt1Z3eq!sC>subK!x1?2!sD=8positive03!si@1!xZdM7sd_step!u>=addK!v~A1K!|Y@2!tteB!y=0!u#%!zCvouter!v$=lebC!~Sr9MIN_MATCH!t$s<ds_lookahead!uJ<6to_nat!tKs;ds_strstar!t&g9!t&&Lz;fill_window!u's=set!vQ-!wVsset!v2,!#7Jc8kz!{s%!#5p76!#5p$!t5e>kz_!w9-".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(* ===================================================================== *)
(** ** (1) fill_window, any ins_h *)

Definition FWP (ws : Z) (s : deflate_state) : Prop :=
  ds_w_size s = ws /\ 262 <= ws /\ 0 <= ds_insert s /\ 0 <= ds_hash_mask s < 2 ^ 16.

Definition HR (s : deflate_state) : Prop := 0 <= ds_ins_h s < 2 ^ 16.

Lemma fw_insert_props : forall s,
  0 <= ds_insert s -> 0 <= ds_hash_mask s < 2 ^ 16 ->
  ds_w_size (fw_insert s) = ds_w_size s /\ 0 <= ds_insert (fw_insert s) /\ ds_hash_mask (fw_insert s) = ds_hash_mask s
  /\ ds_lookahead (fw_insert s) = ds_lookahead s /\ ds_strstart (fw_insert s) = ds_strstart s
  /\ ds_block_start (fw_insert s) = ds_block_start s /\ ds_strm (fw_insert s) = ds_strm s
  /\ (MIN_MATCH <= ds_lookahead s + ds_insert s -> HR (fw_insert s))
  /\ (ds_lookahead s + ds_insert s < MIN_MATCH -> fw_insert s = s).
Proof.
  intros s Hin Hhm. unfold fw_insert.
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s + ds_insert s)) as [C|C].
  - cbv zeta.
    set (s2 := set_ins_h (set_ins_h s _) _).
    assert (F2 : ds_w_size s2 = ds_w_size s /\ ds_insert s2 = ds_insert s /\ ds_hash_mask s2 = ds_hash_mask s
                 /\ ds_lookahead s2 = ds_lookahead s /\ ds_strstart s2 = ds_strstart s
                 /\ ds_block_start s2 = ds_block_start s /\ ds_strm s2 = ds_strm s) by (repeat split; reflexivity).
    destruct F2 as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
    assert (I2 : HR s2) by (unfold HR; subst s2; dsr; apply update_hash_range16; dsr; exact Hhm).
    pose proof (fill_window_insert_rel (Z.to_nat (ds_insert s2)) s2 (ds_strstart s - ds_insert s) ltac:(lia)) as R.
    pose proof (fill_window_insert_ih (Z.to_nat (ds_insert s2)) s2 (ds_strstart s - ds_insert s) ltac:(lia) I2) as IHr.
    destruct R as [Rz Rstr Rlook Rbs Rms Rhw Rwin Rstrm Rws Rhs Rwm Rhm Rhsh Rhl Rpl Rins].
    specialize (Rins ltac:(lia)).
    split; [congruence|]. split; [lia|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
    split; [congruence|]. split; [congruence|]. split; [intros _; exact IHr | intros; lia].
  - repeat split; intros; first [reflexivity | lia].
Qed.

Lemma fwb_tail : forall ws s1 more, FWP ws s1 ->
  let s' := fst (if cs_avail_in (ds_strm s1) =? 0 then (s1, true)
                 else let '(s2, n) := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more in
                      (fw_insert (set_lookahead s2 (ds_lookahead s2 + n)), false)) in
  FWP ws s' /\ ds_lookahead s' + cs_avail_in (ds_strm s') = ds_lookahead s1 + cs_avail_in (ds_strm s1)
  /\ ds_strstart s' - ds_block_start s' = ds_strstart s1 - ds_block_start s1
  /\ (ds_lookahead s1 < MIN_MATCH \/ HR s1 -> ds_lookahead s' < MIN_MATCH \/ HR s')
  /\ (HR s1 -> HR s').
Proof.
  intros ws s1 more (W1 & W262 & I1 & M1) s'. subst s'.
  destruct (cs_avail_in (ds_strm s1) =? 0); cbn [fst].
  { split; [unfold FWP; tauto|]. split; [reflexivity|]. split; [reflexivity|]. split; intros H; exact H. }
  pose proof (read_buf_fields s1 (ds_strstart s1 + ds_lookahead s1) more) as RB.
  destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more) as [s2 n] eqn:ERB.
  try rewrite ERB in RB. cbn [fst]. cbv beta iota zeta in RB.
  destruct RB as (_ & Ea & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fz & Est & Ebs & _ & Elk & _ & Eih & Ein & _ & _ & _).
  set (s3 := set_lookahead s2 (ds_lookahead s2 + n)).
  assert (W3 : ds_w_size s3 = ws) by (subst s3; dsr; rewrite (fw_w_size _ _ Fz); exact W1).
  assert (M3 : ds_hash_mask s3 = ds_hash_mask s1) by (subst s3; dsr; exact (fw_hash_mask _ _ Fz)).
  assert (I3 : ds_insert s3 = ds_insert s1) by (subst s3; dsr; exact Ein).
  assert (L3 : ds_lookahead s3 = ds_lookahead s1 + n) by (subst s3; dsr; rewrite Elk; reflexivity).
  assert (A3 : cs_avail_in (ds_strm s3) = cs_avail_in (ds_strm s1) - n) by (subst s3; dsr; exact Ea).
  assert (S3 : ds_strstart s3 = ds_strstart s1) by (subst s3; dsr; exact Est).
  assert (B3 : ds_block_start s3 = ds_block_start s1) by (subst s3; dsr; exact Ebs).
  assert (H3 : ds_ins_h s3 = ds_ins_h s1) by (subst s3; dsr; exact Eih).
  destruct (fw_insert_props s3 ltac:(lia) ltac:(rewrite M3; exact M1))
    as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  split; [unfold FWP; split; [congruence|]; split; [exact W262|]; split; [exact P2 | rewrite P3, M3; exact M1]|].
  split; [rewrite P4, P7, L3, A3; lia|].
  split; [rewrite P5, P6, S3, B3; reflexivity|].
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s3 + ds_insert s3)) as [C|C].
  - split; [intros _; right; exact (P8 C) | intros _; exact (P8 C)].
  - rewrite (P9 C). unfold HR. rewrite H3. split; [intros _; left; lia | intros H; exact H].
Qed.

Lemma fwb_props : forall ws s, FWP ws s ->
  let s' := fst (fill_window_body s ws) in
  FWP ws s' /\ ds_lookahead s' + cs_avail_in (ds_strm s') = ds_lookahead s + cs_avail_in (ds_strm s)
  /\ ds_strstart s' - ds_block_start s' = ds_strstart s - ds_block_start s
  /\ (ds_lookahead s < MIN_MATCH \/ HR s -> ds_lookahead s' < MIN_MATCH \/ HR s')
  /\ (HR s -> HR s').
Proof.
  intros ws s HP s'. subst s'. rewrite fill_window_body_eq. pose proof HP as (W & W262 & I & M).
  destruct (Z.leb_spec (ws + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s)) as [Sl|Sl]; cbv beta iota.
  - set (s1 := fw_slide s ws (fw_more s)).
    destruct (fw_slide_fields s ws (fw_more s)) as (Est & Ebs & _ & Elk & _ & Eih & Ein & _ & _ & Estrm & Ews & _ & _).
    fold s1 in Est, Ebs, Elk, Eih, Ein, Estrm, Ews.
    assert (Ehm : ds_hash_mask s1 = ds_hash_mask s) by exact (fw_hash_mask _ _ (fwz_fw_slide s ws (fw_more s))).
    assert (HP1 : FWP ws s1).
    { unfold FWP. rewrite Ews, Ehm, Ein. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Sl.
      split; [exact W|]. split; [exact W262|]. split; [destruct (_ <? _); lia | exact M]. }
    destruct (fwb_tail ws s1 (wrap32 (fw_more s + ws)) HP1) as (T1 & T2 & T3 & T4 & T5).
    split; [exact T1|]. split; [rewrite T2, Elk, Estrm; reflexivity|]. split; [rewrite T3, Est, Ebs; lia|].
    unfold HR in *. rewrite Elk, Eih in *. split; [exact T4 | exact T5].
  - exact (fwb_tail ws s (fw_more s) HP).
Qed.

Lemma fwl_props : forall f ws s, FWP ws s ->
  let s' := fill_window_loop f s ws in
  FWP ws s' /\ ds_lookahead s' + cs_avail_in (ds_strm s') = ds_lookahead s + cs_avail_in (ds_strm s)
  /\ ds_strstart s' - ds_block_start s' = ds_strstart s - ds_block_start s
  /\ (ds_lookahead s < MIN_MATCH \/ HR s -> ds_lookahead s' < MIN_MATCH \/ HR s')
  /\ (HR s -> HR s').
Proof.
  induction f as [|f IH]; intros ws s HP s'; subst s'.
  { split; [exact HP|]. split; [reflexivity|]. split; [reflexivity|]. split; intros H; exact H. }
  cbn [fill_window_loop].
  pose proof (fwb_props ws s HP) as B.
  destruct (fill_window_body s ws) as [s1 brk]. cbn [fst] in B. destruct B as (B1 & B2 & B3 & B4 & B5).
  assert (DONE : FWP ws s1 /\ ds_lookahead s1 + cs_avail_in (ds_strm s1) = ds_lookahead s + cs_avail_in (ds_strm s)
                 /\ ds_strstart s1 - ds_block_start s1 = ds_strstart s - ds_block_start s
                 /\ (ds_lookahead s < MIN_MATCH \/ HR s -> ds_lookahead s1 < MIN_MATCH \/ HR s1) /\ (HR s -> HR s1))
    by (split; [exact B1|]; split; [exact B2|]; split; [exact B3|]; split; [exact B4 | exact B5]).
  destruct brk; [exact DONE|]. destruct (_ && _); [| exact DONE].
  destruct (IH ws s1 B1) as (C1 & C2 & C3 & C4 & C5).
  split; [exact C1|]. split; [lia|]. split; [lia|]. split; [intros H; exact (C4 (B4 H)) | intros H; exact (C5 (B5 H))].
Qed.

Lemma fwh_fields : forall s,
  ds_lookahead (fill_window_high s) = ds_lookahead s /\ ds_strstart (fill_window_high s) = ds_strstart s
  /\ ds_block_start (fill_window_high s) = ds_block_start s /\ ds_strm (fill_window_high s) = ds_strm s
  /\ ds_ins_h (fill_window_high s) = ds_ins_h s /\ ds_match_start (fill_window_high s) = ds_match_start s
  /\ ds_hash_shift (fill_window_high s) = ds_hash_shift s.
Proof.
  intros s. unfold fill_window_high. cbv zeta.
  destruct (_ <? _); [| repeat split; reflexivity]. destruct (_ <? _); [repeat split; reflexivity|].
  destruct (_ <? _); repeat split; reflexivity.
Qed.

(** fill_window: lookahead + avail_in and strstart - block_start stay; from lookahead < 3, lookahead < 3 or a 16-bit
    ins_h; a 16-bit ins_h stays one *)
Theorem fw_props : forall s,
  262 <= ds_w_size s -> 0 <= ds_insert s -> 0 <= ds_hash_mask s < 2 ^ 16 ->
  ds_lookahead (fill_window s) + cs_avail_in (ds_strm (fill_window s)) = ds_lookahead s + cs_avail_in (ds_strm s)
  /\ ds_strstart (fill_window s) - ds_block_start (fill_window s) = ds_strstart s - ds_block_start s
  /\ (ds_lookahead s < MIN_MATCH \/ HR s -> ds_lookahead (fill_window s) < MIN_MATCH \/ HR (fill_window s))
  /\ (HR s -> HR (fill_window s)).
Proof.
  intros s W I M. unfold fill_window.
  destruct (fwl_props 263 (ds_w_size s) s ltac:(unfold FWP; tauto)) as (_ & C2 & C3 & C4 & C5).
  destruct (fwh_fields (fill_window_loop 263 s (ds_w_size s))) as (E1 & E2 & E3 & E4 & E5 & _ & _).
  unfold HR in *. rewrite E1, E2, E3, E4, E5. split; [exact C2|]. split; [exact C3|]. split; [exact C4 | exact C5].
Qed.

(* ===================================================================== *)
(** ** (2) nm: ins_h and match_start changed by multiples of 2^32 *)

Definition nm (s : deflate_state) (a b : Z) : deflate_state := set_ins_h (set_match_start s b) a.
Definition C32 (a b : Z) : Prop := a mod 2 ^ 32 = b mod 2 ^ 32.

Lemma nm_id : forall s, nm s (ds_ins_h s) (ds_match_start s) = s.
Proof. intros []. reflexivity. Qed.

Lemma uh_cong : forall s a x, 0 <= ds_hash_shift s -> C32 a (ds_ins_h s) -> update_hash s a x = update_hash s (ds_ins_h s) x.
Proof.
  intros s a x Hsh Ha. unfold update_hash. rewrite !wrap32_mod, !Z.shiftl_mul_pow2 by exact Hsh.
  unfold C32 in Ha. rewrite <- (Z.mul_mod_idemp_l a), Ha, Z.mul_mod_idemp_l by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

Lemma w32_cong : forall b m ws, C32 b m -> wrap32 (b - ws) = wrap32 (m - ws).
Proof.
  intros b m ws H. rewrite !wrap32_mod. unfold C32 in H.
  rewrite <- (Zminus_mod_idemp_l b), H, Zminus_mod_idemp_l. reflexivity.
Qed.

Create HintDb nmp.
Section NMP.
Variables (a b : Z).
Lemma nm_window_size : forall s, ds_window_size (nm s a b) = ds_window_size s. Proof. reflexivity. Qed.
Lemma nm_lookahead : forall s, ds_lookahead (nm s a b) = ds_lookahead s. Proof. reflexivity. Qed.
Lemma nm_strstart : forall s, ds_strstart (nm s a b) = ds_strstart s. Proof. reflexivity. Qed.
Lemma nm_w_size : forall s, ds_w_size (nm s a b) = ds_w_size s. Proof. reflexivity. Qed.
Lemma nm_insert : forall s, ds_insert (nm s a b) = ds_insert s. Proof. reflexivity. Qed.
Lemma nm_high_water : forall s, ds_high_water (nm s a b) = ds_high_water s. Proof. reflexivity. Qed.
Lemma nm_avail_in : forall s, cs_avail_in (ds_strm (nm s a b)) = cs_avail_in (ds_strm s). Proof. reflexivity. Qed.
Lemma nm_set_lookahead : forall s v, set_lookahead (nm s a b) v = nm (set_lookahead s v) a b. Proof. reflexivity. Qed.
Lemma nm_set_strstart : forall s v, set_strstart (nm s a b) v = nm (set_strstart s v) a b. Proof. reflexivity. Qed.
End NMP.
Hint Rewrite nm_window_size nm_lookahead nm_strstart nm_w_size nm_insert nm_high_water nm_avail_in
  nm_set_lookahead nm_set_strstart : nmp.

Lemma nm_read_buf : forall s a b off size,
  read_buf (nm s a b) (RB_window off) size = (nm (fst (read_buf s (RB_window off) size)) a b, snd (read_buf s (RB_window off) size)).
Proof.
  intros s a b off size. destruct s. destruct ds_strm. unfold read_buf, nm. dsr.
  repeat (match goal with |- context [if ?c then _ else _] => destruct c end; dsr); reflexivity.
Qed.

Lemma nm_fw_slide : forall s a b ws more, C32 b (ds_match_start s) ->
  fw_slide (nm s a b) ws more = nm (fw_slide s ws more) a (ds_match_start (fw_slide s ws more)).
Proof.
  intros s a b ws more Hb. unfold fw_slide. cbv zeta.
  replace (wrap32 (ds_match_start (set_window (nm s a b) (arr_blit (ds_window (nm s a b)) 0 (ds_window (nm s a b)) ws (wrap32 (ws - more)))) - ws))
    with (wrap32 (ds_match_start s - ws)) by (symmetry; exact (w32_cong b (ds_match_start s) ws Hb)).
  unfold nm, slide_hash. dsr. destruct (_ <? _); dsr; reflexivity.
Qed.

Lemma nm_fwi_step : forall s a b str, 0 <= ds_hash_shift s -> C32 a (ds_ins_h s) ->
  fwi_step (nm s a b) str = set_match_start (fwi_step s str) b.
Proof.
  intros s a b str Hsh Ha. unfold fwi_step. cbv zeta.
  replace (update_hash (nm s a b) (ds_ins_h (nm s a b)) (arr_get (ds_window (nm s a b)) (str + (MIN_MATCH - 1))))
    with (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))
    by (symmetry; exact (uh_cong s a _ Hsh Ha)).
  reflexivity.
Qed.

Lemma ms_fwi_step : forall s b str, fwi_step (set_match_start s b) str = set_match_start (fwi_step s str) b.
Proof. intros s b str. reflexivity. Qed.

Lemma ms_fill_window_insert : forall f s b str,
  fill_window_insert f (set_match_start s b) str = set_match_start (fill_window_insert f s str) b.
Proof.
  induction f as [|f IH]; intros s b str; [reflexivity|].
  rewrite !fill_window_insert_step'. change (ds_insert (set_match_start s b)) with (ds_insert s).
  destruct (negb _); [| reflexivity]. cbv zeta. rewrite ms_fwi_step.
  change (ds_lookahead (set_match_start (fwi_step s str) b)) with (ds_lookahead (fwi_step s str)).
  change (ds_insert (set_match_start (fwi_step s str) b)) with (ds_insert (fwi_step s str)).
  destruct (_ <? _); [reflexivity | apply IH].
Qed.

Lemma fwi_ms : forall f s str, ds_match_start (fill_window_insert f s str) = ds_match_start s.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|].
  rewrite fill_window_insert_step'. destruct (negb _); [| reflexivity]. cbv zeta.
  destruct (_ <? _); [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma fw_insert_ms : forall s, ds_match_start (fw_insert s) = ds_match_start s.
Proof. intros s. unfold fw_insert. destruct (_ <=? _); [cbv zeta; rewrite fwi_ms|]; reflexivity. Qed.

Lemma fw_insert_hsh : forall s, ds_hash_shift (fw_insert s) = ds_hash_shift s.
Proof. intros s. exact (fw_hash_shift _ _ (fwz_fw_insert s)). Qed.

Lemma nm_fill_window_insert : forall f s a b str, 0 <= ds_hash_shift s -> C32 a (ds_ins_h s) ->
  exists a', fill_window_insert f (nm s a b) str = nm (fill_window_insert f s str) a' b
             /\ C32 a' (ds_ins_h (fill_window_insert f s str)).
Proof.
  intros [|f] s a b str Hsh Ha; [exists a; split; [reflexivity | exact Ha]|].
  rewrite !fill_window_insert_step'. change (ds_insert (nm s a b)) with (ds_insert s).
  destruct (negb _); [| exists a; split; [reflexivity | exact Ha]]. cbv zeta. rewrite (nm_fwi_step s a b str Hsh Ha).
  change (ds_lookahead (set_match_start (fwi_step s str) b)) with (ds_lookahead (fwi_step s str)).
  change (ds_insert (set_match_start (fwi_step s str) b)) with (ds_insert (fwi_step s str)).
  destruct (_ <? _).
  - exists (ds_ins_h (fwi_step s str)). split; [reflexivity | reflexivity].
  - rewrite ms_fill_window_insert. exists (ds_ins_h (fill_window_insert f (fwi_step s str) (str + 1))).
    split; [| reflexivity]. unfold nm. destruct (fill_window_insert f (fwi_step s str) (str + 1)). reflexivity.
Qed.

Lemma nm_fw_insert : forall s a b, 0 <= ds_hash_shift s -> C32 a (ds_ins_h s) ->
  exists a', fw_insert (nm s a b) = nm (fw_insert s) a' b /\ C32 a' (ds_ins_h (fw_insert s)).
Proof.
  intros s a b Hsh Ha.
  assert (E : fw_insert (nm s a b) = if MIN_MATCH <=? ds_lookahead s + ds_insert s
                                     then set_match_start (fw_insert s) b else nm s a b).
  { unfold fw_insert. rewrite nm_lookahead, nm_insert.
    destruct (MIN_MATCH <=? ds_lookahead s + ds_insert s); [| reflexivity].
    cbv zeta. rewrite <- ms_fill_window_insert. reflexivity. }
  rewrite E. destruct (MIN_MATCH <=? ds_lookahead s + ds_insert s) eqn:C.
  - exists (ds_ins_h (fw_insert s)). split; [unfold nm; destruct (fw_insert s); reflexivity | reflexivity].
  - exists a. split; [| unfold fw_insert; rewrite C; exact Ha].
    unfold fw_insert. rewrite C. reflexivity.
Qed.

Lemma nm_fill_window_body : forall s a b ws, 0 <= ds_hash_shift s -> C32 a (ds_ins_h s) -> C32 b (ds_match_start s) ->
  exists a' b', fill_window_body (nm s a b) ws = (nm (fst (fill_window_body s ws)) a' b', snd (fill_window_body s ws))
                /\ C32 a' (ds_ins_h (fst (fill_window_body s ws))) /\ C32 b' (ds_match_start (fst (fill_window_body s ws)))
                /\ ds_hash_shift (fst (fill_window_body s ws)) = ds_hash_shift s.
Proof.
  intros s a b ws Hsh Ha Hb. rewrite !fill_window_body_eq. unfold fw_more. autorewrite with nmp.
  (* the shared tail, from a state s1 and its nm twin *)
  assert (TAIL : forall s1 b1 more, 0 <= ds_hash_shift s1 -> C32 a (ds_ins_h s1) -> C32 b1 (ds_match_start s1) ->
    exists a' b',
      (if cs_avail_in (ds_strm (nm s1 a b1)) =? 0 then (nm s1 a b1, true)
       else let '(s2, n) := read_buf (nm s1 a b1) (RB_window (ds_strstart (nm s1 a b1) + ds_lookahead (nm s1 a b1))) more in
            (fw_insert (set_lookahead s2 (ds_lookahead s2 + n)), false))
      = (nm (fst (if cs_avail_in (ds_strm s1) =? 0 then (s1, true)
                  else let '(s2, n) := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more in
                       (fw_insert (set_lookahead s2 (ds_lookahead s2 + n)), false))) a' b',
         snd (if cs_avail_in (ds_strm s1) =? 0 then (s1, true)
              else let '(s2, n) := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more in
                   (fw_insert (set_lookahead s2 (ds_lookahead s2 + n)), false)))
      /\ C32 a' (ds_ins_h (fst (if cs_avail_in (ds_strm s1) =? 0 then (s1, true)
              else let '(s2, n) := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more in
                   (fw_insert (set_lookahead s2 (ds_lookahead s2 + n)), false))))
      /\ C32 b' (ds_match_start (fst (if cs_avail_in (ds_strm s1) =? 0 then (s1, true)
              else let '(s2, n) := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more in
                   (fw_insert (set_lookahead s2 (ds_lookahead s2 + n)), false))))
      /\ ds_hash_shift (fst (if cs_avail_in (ds_strm s1) =? 0 then (s1, true)
              else let '(s2, n) := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more in
                   (fw_insert (set_lookahead s2 (ds_lookahead s2 + n)), false))) = ds_hash_shift s1).
  { intros s1 b1 more Hsh1 Ha1 Hb1. autorewrite with nmp.
    destruct (cs_avail_in (ds_strm s1) =? 0); cbn [fst snd].
    { exists a, b1. split; [reflexivity|]. split; [exact Ha1|]. split; [exact Hb1 | reflexivity]. }
    rewrite nm_read_buf.
    pose proof (read_buf_fields s1 (ds_strstart s1 + ds_lookahead s1) more) as RB.
    destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more) as [s2 n] eqn:ERB.
    try rewrite ERB in RB. cbn [fst snd]. cbv beta iota zeta in RB |- *.
    destruct RB as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fz & _ & _ & Ems & _ & _ & Eih & _ & _ & _ & _).
    rewrite nm_lookahead, nm_set_lookahead.
    set (s3 := set_lookahead s2 (ds_lookahead s2 + n)).
    assert (Hsh3 : ds_hash_shift s3 = ds_hash_shift s1) by (subst s3; dsr; exact (fw_hash_shift _ _ Fz)).
    destruct (nm_fw_insert s3 a b1 ltac:(lia) ltac:(subst s3; dsr; rewrite Eih; exact Ha1)) as (a' & E3 & Ha').
    rewrite E3. exists a', b1. split; [reflexivity|]. split; [exact Ha'|].
    split.
    - rewrite fw_insert_ms. subst s3. dsr. rewrite Ems. exact Hb1.
    - rewrite fw_insert_hsh. exact Hsh3. }
  destruct (ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s); cbv beta iota.
  - rewrite (nm_fw_slide s a b ws _ Hb).
    set (M := wrap32 (ds_window_size s - ds_lookahead s - ds_strstart s)).
    destruct (fw_slide_fields s ws M) as (_ & _ & _ & _ & _ & Eih & _).
    pose proof (fw_hash_shift _ _ (fwz_fw_slide s ws M)) as Esh.
    destruct (TAIL (fw_slide s ws M) (ds_match_start (fw_slide s ws M)) (wrap32 (M + ws))
                ltac:(rewrite Esh; exact Hsh) ltac:(unfold C32; rewrite Eih; exact Ha) ltac:(reflexivity))
      as (a' & b' & E & H1 & H2 & H3).
    exists a', b'. split; [exact E|]. split; [exact H1|]. split; [exact H2|]. rewrite H3. exact Esh.
  - apply TAIL; assumption.
Qed.

Lemma nm_fill_window_loop : forall f s a b ws, 0 <= ds_hash_shift s -> C32 a (ds_ins_h s) -> C32 b (ds_match_start s) ->
  exists a' b', fill_window_loop f (nm s a b) ws = nm (fill_window_loop f s ws) a' b'
                /\ C32 a' (ds_ins_h (fill_window_loop f s ws)) /\ C32 b' (ds_match_start (fill_window_loop f s ws))
                /\ ds_hash_shift (fill_window_loop f s ws) = ds_hash_shift s.
Proof.
  induction f as [|f IH]; intros s a b ws Hsh Ha Hb.
  { exists a, b. split; [reflexivity|]. split; [exact Ha|]. split; [exact Hb | reflexivity]. }
  cbn [fill_window_loop].
  destruct (nm_fill_window_body s a b ws Hsh Ha Hb) as (a1 & b1 & E & Ha1 & Hb1 & Hs1).
  rewrite E. destruct (fill_window_body s ws) as [s1 brk] eqn:EB. cbn [fst snd] in *. cbv beta iota.
  destruct brk.
  { exists a1, b1. split; [reflexivity|]. split; [exact Ha1|]. split; [exact Hb1 | exact Hs1]. }
  rewrite nm_lookahead, nm_avail_in.
  destruct (_ && _).
  - destruct (IH s1 a1 b1 ws ltac:(lia) Ha1 Hb1) as (a2 & b2 & E2 & Ha2 & Hb2 & Hs2).
    exists a2, b2. split; [exact E2|]. split; [exact Ha2|]. split; [exact Hb2 | rewrite Hs2; exact Hs1].
  - exists a1, b1. split; [reflexivity|]. split; [exact Ha1|]. split; [exact Hb1 | exact Hs1].
Qed.

Lemma nm_fill_window_high : forall s a b, fill_window_high (nm s a b) = nm (fill_window_high s) a b.
Proof.
  intros s a b. unfold fill_window_high. cbv zeta.
  change (ds_high_water (nm s a b)) with (ds_high_water s). change (ds_window_size (nm s a b)) with (ds_window_size s).
  change (ds_strstart (nm s a b)) with (ds_strstart s). change (ds_lookahead (nm s a b)) with (ds_lookahead s).
  destruct (_ <? _); [| reflexivity]. destruct (_ <? _); [reflexivity|]. destruct (_ <? _); reflexivity.
Qed.

Theorem nm_fill_window : forall s a b, 0 <= ds_hash_shift s -> C32 a (ds_ins_h s) -> C32 b (ds_match_start s) ->
  exists a' b', fill_window (nm s a b) = nm (fill_window s) a' b'
                /\ C32 a' (ds_ins_h (fill_window s)) /\ C32 b' (ds_match_start (fill_window s))
                /\ ds_hash_shift (fill_window s) = ds_hash_shift s.
Proof.
  intros s a b Hsh Ha Hb. unfold fill_window. rewrite nm_w_size.
  destruct (nm_fill_window_loop 263 s a b (ds_w_size s) Hsh Ha Hb) as (a1 & b1 & E & Ha1 & Hb1 & Hs1).
  rewrite E, nm_fill_window_high.
  destruct (fwh_fields (fill_window_loop 263 s (ds_w_size s))) as (_ & _ & _ & _ & E5 & E6 & E7).
  exists a1, b1. rewrite E5, E6, E7. split; [reflexivity|]. split; [exact Ha1|]. split; [exact Hb1 | exact Hs1].
Qed.

Lemma nm_sd_step : forall s a b str, 0 <= ds_hash_shift s -> C32 a (ds_ins_h s) ->
  sd_step (nm s a b) str = set_match_start (sd_step s str) b.
Proof.
  intros s a b str Hsh Ha. unfold sd_step. cbv zeta.
  replace (update_hash (nm s a b) (ds_ins_h (nm s a b)) (arr_get (ds_window (nm s a b)) (str + (MIN_MATCH - 1))))
    with (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))
    by (symmetry; exact (uh_cong s a _ Hsh Ha)).
  reflexivity.
Qed.

Lemma ms_setdict_inner : forall k s b str n,
  setdict_inner k (set_match_start s b) str n = (set_match_start (fst (setdict_inner k s str n)) b, snd (setdict_inner k s str n)).
Proof.
  induction k as [|k IH]; intros s b str n; [reflexivity|].
  rewrite !setdict_inner_step.
  change (sd_step (set_match_start s b) str) with (set_match_start (sd_step s str) b).
  destruct (negb _); [apply IH | reflexivity].
Qed.

Theorem nm_setdict_outer : forall f s a b, 0 <= ds_hash_shift s -> C32 a (ds_ins_h s) -> C32 b (ds_match_start s) ->
  exists a' b', setdict_outer f (nm s a b) = nm (setdict_outer f s) a' b'
                /\ C32 a' (ds_ins_h (setdict_outer f s)) /\ C32 b' (ds_match_start (setdict_outer f s)).
Proof.
  induction f as [|f IH]; intros s a b Hsh Ha Hb.
  { exists a, b. split; [reflexivity|]. split; [exact Ha | exact Hb]. }
  (* after the insert loop: strstart, lookahead, fill_window, then the IH *)
  assert (K : forall t str1, 0 <= ds_hash_shift t -> C32 b (ds_match_start t) ->
    exists a' b',
      setdict_outer f (fill_window (set_lookahead (set_strstart (set_match_start t b) str1) (MIN_MATCH - 1)))
      = nm (setdict_outer f (fill_window (set_lookahead (set_strstart t str1) (MIN_MATCH - 1)))) a' b'
      /\ C32 a' (ds_ins_h (setdict_outer f (fill_window (set_lookahead (set_strstart t str1) (MIN_MATCH - 1)))))
      /\ C32 b' (ds_match_start (setdict_outer f (fill_window (set_lookahead (set_strstart t str1) (MIN_MATCH - 1)))))).
  { intros t str1 Ht Hbt.
    replace (set_lookahead (set_strstart (set_match_start t b) str1) (MIN_MATCH - 1))
      with (nm (set_lookahead (set_strstart t str1) (MIN_MATCH - 1)) (ds_ins_h t) b) by reflexivity.
    destruct (nm_fill_window (set_lookahead (set_strstart t str1) (MIN_MATCH - 1)) (ds_ins_h t) b Ht
                ltac:(reflexivity) Hbt) as (a1 & b1 & E1 & Ha1 & Hb1 & Hs1).
    rewrite E1. apply IH; [rewrite Hs1; exact Ht | exact Ha1 | exact Hb1]. }
  cbn [setdict_outer]. rewrite nm_lookahead.
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s)) as [L3|L3].
  2: { exists a, b. split; [reflexivity|]. split; [exact Ha | exact Hb]. }
  cbv zeta. rewrite ?nm_strstart, ?nm_lookahead.
  destruct (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) as [|k] eqn:Ek.
  { exfalso. unfold MIN_MATCH in *. lia. }
  rewrite !setdict_inner_step, (nm_sd_step s a b (ds_strstart s) Hsh Ha).
  destruct (negb _).
  - rewrite ms_setdict_inner.
    pose proof (z3_inner k (sd_step s (ds_strstart s)) (ds_strstart s + 1) (ds_lookahead s - (MIN_MATCH - 1) - 1)) as Z2.
    destruct (setdict_inner k (sd_step s (ds_strstart s)) (ds_strstart s + 1) (ds_lookahead s - (MIN_MATCH - 1) - 1))
      as [t str1] eqn:ET.
    try rewrite ET in Z2. cbn [fst snd] in *. cbv beta iota.
    destruct (z3_fields _ _ Z2) as (_ & _ & _ & _ & _ & _ & Hs2 & _ & _ & _ & Hm2 & _).
    apply K; [rewrite Hs2; exact Hsh | unfold C32; rewrite Hm2; exact Hb].
  - cbv beta iota. apply K; [exact Hsh | exact Hb].
Qed.

(* ===================================================================== *)
(** ** (3) the stream across setdict's body at wrap 0: only total_in, next_in and avail_in move *)

Definition SKEEP (s t : deflate_state) : Prop :=
  cs_adler (ds_strm t) = cs_adler (ds_strm s) /\ cs_total_out (ds_strm t) = cs_total_out (ds_strm s)
  /\ cs_data_type (ds_strm t) = cs_data_type (ds_strm s) /\ cs_msg (ds_strm t) = cs_msg (ds_strm s)
  /\ cs_input (ds_strm t) = cs_input (ds_strm s) /\ cs_out_rev (ds_strm t) = cs_out_rev (ds_strm s)
  /\ ds_wrap t = ds_wrap s.

Lemma SKEEP_refl : forall s, SKEEP s s.
Proof. intros s. repeat split; reflexivity. Qed.

Lemma SKEEP_trans : forall a b c, SKEEP a b -> SKEEP b c -> SKEEP a c.
Proof.
  intros a b c (A1 & A2 & A3 & A4 & A5 & A6 & A7) (B1 & B2 & B3 & B4 & B5 & B6 & B7).
  repeat split; congruence.
Qed.

Lemma SKEEP_fwz : forall s t, fwzap t = fwzap s -> cs_adler (ds_strm t) = cs_adler (ds_strm s) -> SKEEP s t.
Proof.
  intros s t E A. split; [exact A|].
  split; [exact (fw_cs_total_out _ _ E)|]. split; [exact (fw_cs_data_type _ _ E)|].
  split; [exact (f_equal (fun u => cs_msg (ds_strm u)) E)|].
  split; [exact (fw_cs_input _ _ E)|]. split; [exact (fw_cs_out_rev _ _ E) | exact (fw_wrap _ _ E)].
Qed.

Lemma fwi_strm : forall f s str, ds_strm (fill_window_insert f s str) = ds_strm s.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|].
  rewrite fill_window_insert_step'. destruct (negb _); [| reflexivity]. cbv zeta.
  destruct (_ <? _); [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma fw_insert_strm : forall s, ds_strm (fw_insert s) = ds_strm s.
Proof. intros s. unfold fw_insert. destruct (_ <=? _); [cbv zeta; rewrite fwi_strm|]; reflexivity. Qed.

Lemma fwb_skeep : forall s ws, ds_wrap s = 0 -> SKEEP s (fst (fill_window_body s ws)).
Proof.
  intros s ws W0. apply SKEEP_fwz; [apply fwz_fill_window_body|].
  rewrite fill_window_body_eq.
  assert (TAIL : forall s1 more, ds_wrap s1 = 0 ->
    cs_adler (ds_strm (fst (if cs_avail_in (ds_strm s1) =? 0 then (s1, true)
                         else let '(s2, n) := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more in
                              (fw_insert (set_lookahead s2 (ds_lookahead s2 + n)), false)))) = cs_adler (ds_strm s1)).
  { intros s1 more W1. destruct (cs_avail_in (ds_strm s1) =? 0); cbn [fst]; [reflexivity|].
    pose proof (read_buf_fields s1 (ds_strstart s1 + ds_lookahead s1) more) as RB.
    destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more) as [s2 n] eqn:ERB.
    try rewrite ERB in RB. cbn [fst]. cbv beta iota zeta in RB.
    destruct RB as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A0 & _).
    rewrite fw_insert_strm. cbn [ds_strm set_lookahead]. exact (A0 W1). }
  destruct (ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s); cbv beta iota.
  - destruct (fw_slide_fields s ws (fw_more s)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Estrm & _).
    rewrite TAIL; [exact (f_equal cs_adler Estrm)|].
    rewrite (fw_wrap _ _ (fwz_fw_slide s ws (fw_more s))). exact W0.
  - apply TAIL. exact W0.
Qed.

Lemma fwl_skeep : forall f s ws, ds_wrap s = 0 -> SKEEP s (fill_window_loop f s ws).
Proof.
  induction f as [|f IH]; intros s ws W0; [apply SKEEP_refl|]. cbn [fill_window_loop].
  pose proof (fwb_skeep s ws W0) as B.
  destruct (fill_window_body s ws) as [s1 brk]. cbn [fst] in B.
  destruct brk; [exact B|]. destruct (_ && _); [| exact B].
  eapply SKEEP_trans; [exact B|]. apply IH. destruct B as (_ & _ & _ & _ & _ & _ & B7). rewrite B7. exact W0.
Qed.

Theorem fw_skeep : forall s, ds_wrap s = 0 -> SKEEP s (fill_window s).
Proof.
  intros s W0. unfold fill_window.
  eapply SKEEP_trans; [exact (fwl_skeep 263 s (ds_w_size s) W0)|].
  destruct (fwh_fields (fill_window_loop 263 s (ds_w_size s))) as (_ & _ & _ & E4 & _).
  repeat split; try (rewrite E4; reflexivity).
  exact (fw_wrap _ _ (fwz_fill_window_high _)).
Qed.

Theorem sdo_skeep : forall f s, ds_wrap s = 0 -> SKEEP s (setdict_outer f s).
Proof.
  induction f as [|f IH]; intros s W0; [apply SKEEP_refl|]. cbn [setdict_outer].
  destruct (MIN_MATCH <=? ds_lookahead s); [| apply SKEEP_refl]. cbv zeta.
  pose proof (z3_inner (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) s (ds_strstart s) (ds_lookahead s - (MIN_MATCH - 1))) as Z3.
  destruct (setdict_inner _ s _ _) as [t str1]. cbn [fst] in Z3. cbv beta iota.
  destruct (z3_fields s t Z3) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E13 & E14 & _).
  set (u := set_lookahead (set_strstart t str1) (MIN_MATCH - 1)).
  assert (U : SKEEP s u) by (subst u; unfold SKEEP; cbn [ds_strm ds_wrap set_lookahead set_strstart]; rewrite E13, E14;
                             repeat split; reflexivity).
  assert (Uw : ds_wrap u = 0) by (destruct U as (_ & _ & _ & _ & _ & _ & U7); rewrite U7; exact W0).
  eapply SKEEP_trans; [exact U|]. eapply SKEEP_trans; [exact (fw_skeep u Uw)|].
  apply IH. destruct (fw_skeep u Uw) as (_ & _ & _ & _ & _ & _ & F7). rewrite F7. exact Uw.
Qed.

(* ===================================================================== *)
(** ** (4) kz: everything setdict's body (and its tail) leaves alone; and high_water stays below window_size *)

Definition kz (s : deflate_state) : deflate_state :=
  set_strm (set_wrap (set_match_available (set_match_length (set_prev_length (fwzap s) 0) 0) 0) 0)
           (mkCS (arr_of_list []) 0 0 [] 0 0 0 0 0 0).

Lemma kz_fill_window : forall s, kz (fill_window s) = kz s.
Proof. intros s. unfold kz. rewrite fwz_fill_window. reflexivity. Qed.

Lemma kz_inner : forall k s str n, kz (fst (setdict_inner k s str n)) = kz s.
Proof.
  ltac2:(KReplay.run1z (kr_t_SetDict6uN ()) [] "##0Pp%1p'2g0000S10g000OQ!s-$10S11g002PS12Q12g002nS13Q!s<$3HS14g004MS15Q11!sG%4jS16f3f2f1f0O4O3O1Q14f2O1O3i201npB1120i213str!s3$1i221s!s1$2S17i231kpB0123!s|%!t#%6CS18!s7$!st%2!sI$0!s+$1!s+$2Q10Q17!s[0]S19g007;!s<%O2S1:g007[S1;Q!s1$8;g008Yg0096S1<f0g009SS1=g00:1S1>O1O2S1?g00:VO2O1S1@Q16f4g00;4S1Af2f!sH$Bg00<>S1Cf1Q1=Q!s_'DQ1?O4g00<[S1E!tk'BQ1DO4n010!s#$20000Q1:Q!v{$Q14Q!vq'f0!va'3!va%41p!ud$4Q1@Q1;!s%$!s[3!s;$:f0Q16f6Q1Af4f3O2S1FQ1Cf3!tl/GQ1<f2!s8,O4Q!ts,FQ1G!ts3!t\'4O1O3f0Q19!tJ'Af3f!w#$HO1!s:$3Q11f0!sS+i251d!u1$5Q!x8+3!tU%I!u416f5Q1HQ1C!ti/S1JQ1<!v{1K!yx%f4!sU$JQ1KO3O6Q1Ii261bn01126!u0$100pB2126Q16g00=;f4O1!zc'g00=Zf4!zr+6!yq5i272IH!s2$7!zZ%f0O4!s0%o").
Qed.

Lemma kz_outer : forall f s, kz (setdict_outer f s) = kz s.
Proof.
  ltac2:(KReplay.run1z (kr_t_SetDict6uN ()) [] "##4]p%1p'2g0000S10g000OQ!s-$10S11g002nS12Q!s1$3HS13g00>oS14f1f0O2O1Q13f0O1O3i201spB1120S15i211fpB0121!sc%6CS16Q1!sV+2!sC$0Q10Q15!sI%@Hg00@eS17g00B?S18!sP%g007[S19Q19Q!tZ$Q13!s2$1f0g007;S1:!sh%2PS1;!s1%4jS1<g00C\S1=g0096S1>Q18f!u&$>Q!t3$9Sg00:1O1O2S1?O2S1@O1f2g00D<S1A!sR%@O4S1BQ14f6g00EXS1Cg00G1S1Dg00HOS1E!v'%Q1?O2O1S1FO2i221xi233strn200112200012!s%%3f2n010!s#$20000!vg%2O1O3!uK$IlQ1=!tv$8f1O1!t%$S1GO1S1Hf1Q1A!s<%GO4!v1+g004MS1I!s4$;Q1<Q!sQ3S1JO3!t8%1O1O3Q1BQ!vY$Q1;O2!s1+!w'-!ss&f0!s^'4!s^%!sG+!sY+1f1Q14f9Q1FO2!uh7!sf%5!yA%41K!yA$4f0!tB;g00<[!tM&1f0O4!tQ'7O1O3g006]S1K!s['CQ1DQ1Ef2f1!wO&S1LO1S1MO1S1N!sM$2!yH$Q13f9!tT%51d!zD$5S1OQ!sr,LO1Q1Og00K7!s9%!xv%1!tr-!t:$3f2!xc+f0O3!sr%Q!{M+2O!tZ$3f8!sF$6Q1Ng00KS!t0$O6!so$4f:Q1M!yM%Pf9Q1M!sA%!t8%P!sd&O3e!t'$4i264str1!s4$6i271t!s1$7!z@%i281pi291z!wH&8!wH$1125129f1O1pB2128!s+$4!x58Q1JQ14f5!x6B!yV$e!ub,!|R$i2:1bn0112:01020100!t8$:!t8-4g00=;f!vQ%!#3F-!uX%0i2;2IH!s2$;!#3F$f0O4!s0%o").
Qed.

Lemma kz_set_strm : forall s c, kz (set_strm s c) = kz s.
Proof. intros s c. reflexivity. Qed.

Lemma fwl_hw : forall f s ws, ds_high_water (fill_window_loop f s ws) = ds_high_water s.
Proof.
  (* fwzap zeroes high_water, so track it through the body *)
  induction f as [|f IH]; intros s ws; [reflexivity|]. cbn [fill_window_loop].
  assert (B : ds_high_water (fst (fill_window_body s ws)) = ds_high_water s).
  { rewrite fill_window_body_eq.
    assert (TAIL : forall s1 more,
      ds_high_water (fst (if cs_avail_in (ds_strm s1) =? 0 then (s1, true)
                   else let '(s2, n) := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more in
                        (fw_insert (set_lookahead s2 (ds_lookahead s2 + n)), false))) = ds_high_water s1).
    { intros s1 more. destruct (cs_avail_in (ds_strm s1) =? 0); cbn [fst]; [reflexivity|].
      pose proof (read_buf_fields s1 (ds_strstart s1 + ds_lookahead s1) more) as RB.
      destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more) as [s2 n] eqn:ERB.
      try rewrite ERB in RB. cbn [fst]. cbv beta iota zeta in RB.
      destruct RB as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ehw & _).
      unfold fw_insert. destruct (_ <=? _); cbv zeta.
      - assert (Hfi : forall k u str, ds_high_water (fill_window_insert k u str) = ds_high_water u).
        { induction k as [|k IHk]; intros u str; [reflexivity|]. rewrite fill_window_insert_step'.
          destruct (negb _); [| reflexivity]. cbv zeta. destruct (_ <? _); [reflexivity | rewrite IHk; reflexivity]. }
        rewrite Hfi. cbn [ds_high_water set_ins_h set_lookahead]. exact Ehw.
      - cbn [ds_high_water set_lookahead]. exact Ehw. }
    destruct (_ <=? _); cbv beta iota.
    - destruct (fw_slide_fields s ws (fw_more s)) as (_ & _ & _ & _ & Ehw & _). rewrite TAIL. exact Ehw.
    - apply TAIL. }
  destruct (fill_window_body s ws) as [s1 brk]. cbn [fst] in B.
  destruct brk; [exact B|]. destruct (_ && _); [| exact B]. rewrite IH. exact B.
Qed.

Lemma fwh_hw : forall s, 0 <= ds_strstart s -> 0 <= ds_lookahead s -> ds_strstart s + ds_lookahead s <= ds_window_size s ->
  ds_high_water s <= ds_window_size s -> 0 <= ds_high_water s ->
  0 <= ds_high_water (fill_window_high s) <= ds_window_size (fill_window_high s).
Proof.
  intros s H1 H2 H3 H4 H5. unfold fill_window_high, WIN_INIT, MAX_MATCH. cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_window_size s)) as [C1|C1]; [| cbn; lia].
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [C2|C2].
  - destruct (Z.ltb_spec 258 (ds_window_size s - (ds_strstart s + ds_lookahead s))); dsr; lia.
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)) as [C3|C3]; [| cbn; lia].
    destruct (Z.ltb_spec (ds_window_size s - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); dsr; lia.
Qed.

(** high_water stays at most window_size across fill_window (srep_at's dsk_inv holds it), given the result's fw_wf *)
Lemma hw_fw : forall ws hs s, fw_wf ws hs (fill_window s) -> 0 <= ds_high_water s <= ds_window_size s ->
  0 <= ds_high_water (fill_window s) <= ds_window_size (fill_window s).
Proof.
  intros ws hs s HW Hh. pose proof HW as HW'. unfold fill_window in HW' |- *.
  set (s1 := fill_window_loop 263 s (ds_w_size s)) in *.
  destruct (fwh_fields s1) as (E1 & E2 & _ & _ & _ & _ & _).
  pose proof (fw_window_size _ _ (fwz_fill_window_high s1)) as Ew1.
  pose proof (fw_window_size _ _ (fwz_fill_window_loop 263 s (ds_w_size s))) as Ew0. fold s1 in Ew0.
  pose proof (fwl_hw 263 s (ds_w_size s)) as Eh. fold s1 in Eh.
  pose proof (wf_ins _ _ _ HW') as Vins. pose proof (wf_look _ _ _ HW') as Vlook. pose proof (wf_sl _ _ _ HW') as Vsl.
  pose proof (wf_wsz _ _ _ HW') as Vwsz.
  rewrite E1 in Vlook, Vsl. rewrite E2 in Vins, Vsl. rewrite Ew1 in Vwsz.
  apply fwh_hw; lia.
Qed.
