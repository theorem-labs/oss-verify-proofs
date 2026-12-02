(** * Z.DeflateTaintLzG — the junk relation through the LZ helpers (insert_string, read_buf, slide_hash,
      fill_window, longest_match) at EVERY deflateInit2 geometry (              ,           , r0;           s2).

    Z/DeflateTaintLz with every 15 / 8 number taken from the state: w_size for 32768 (window slide, prev index),
    hash_size for the head index, window_size for 65536, w_mask for 32767.  Statements are Z/DeflateTaintLz's over
    INVG / RELG / cvG / chainG (Z/DeflateTaintRelG).  One new premise shape: a stored position is below the window
    (cvG r1), which insert_string gets from its str + 2 < window_size.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import GeoZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintRelG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** ** 0. The geometry an INVG state carries *)

Lemma INVG_geo s : INVG s ->
  512 <= ds_w_size s <= 32768 /\ 256 <= ds_hash_size s <= 65536 /\ ds_w_mask s = ds_w_size s - 1
  /\ ds_window_size s = 2 * ds_w_size s /\ ds_hash_mask s = ds_hash_size s - 1.
Proof.
  intros I. pose proof (geoZ_ranges _ (ig_geo _ I)) as (A & B & _).
  split; [exact A|]. split; [exact B|]. split; [exact (ig_wmask _ I)|]. split; [exact (ig_wsz _ I) | exact (ig_hmask _ I)].
Qed.

Lemma land_wmaskG s v : INVG s -> 0 <= Z.land v (ds_w_mask s) < ds_w_size s.
Proof. intros I. destruct (INVG_geo s I) as (A & _ & M & _). pose proof (land_mask_range v (ds_w_mask s) ltac:(lia)). lia. Qed.

Lemma update_hash_relG W C B bnd ms pm s1 s2 h c : RELG W C B bnd ms pm s1 s2 -> update_hash s2 h c = update_hash s1 h c.
Proof. intros R. unfold update_hash. relg_fields R. reflexivity. Qed.

Lemma update_hash_rangeG s h c : INVG s -> 0 <= update_hash s h c < ds_hash_size s.
Proof.
  intros I. destruct (INVG_geo s I) as (_ & Hh & _ & _ & Hm). unfold update_hash. rewrite Hm.
  pose proof (land_mask_range (Z.lxor (wrap32 (Z.shiftl h (ds_hash_shift s))) c) (ds_hash_size s - 1)). lia.
Qed.

Lemma cvG_mono (C C' : Z -> Prop) bnd bnd' wm v : cvG C bnd wm v -> (forall p, C p -> C' p) -> bnd <= bnd' -> cvG C' bnd' wm v.
Proof.
  intros [A Bq] HC Hb. split; [exact A|].
  destruct Bq as [Bq|[B1 [B2 B3]]]; [left; exact Bq|right; split; [lia|split; [exact B2|apply HC; exact B3]]].
Qed.

(** ** 1. insert_string *)

Lemma INVG_insert_string s str : INVG s -> INVG (fst (insert_string s str)).
Proof.
  intros I. unfold insert_string. cbn [fst].
  pose proof (update_hash_rangeG s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) I) as Hh.
  set (h := update_hash s _ _) in *. clearbody h.
  destruct I; constructor; dsrG; try assumption; try (rewrite ?arr_len_set; assumption).
Qed.

Lemma insert_string_relG W C B bnd ms pm s1 s2 str :
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> INVG s2 ->
  0 <= str <= bnd -> str < 65536 -> W (str + 2) -> str + 2 < ds_window_size s1 ->
  snd (insert_string s1 str) = snd (insert_string s2 str)
  /\ RELG W (fun p => C p \/ p = Z.land str (ds_w_mask s1)) B bnd ms pm (fst (insert_string s1 str)) (fst (insert_string s2 str))
  /\ cvG C bnd (ds_w_mask s1) (snd (insert_string s1 str)).
Proof.
  intros R I1 I2 Hs H16 Hw Hw2. destruct (INVG_geo s1 I1) as (Ws & Hs' & Em & Ewz & _).
  unfold insert_string. cbn [fst snd]. dsrG.
  assert (EW : arr_get (ds_window s2) (str + (MIN_MATCH - 1)) = arr_get (ds_window s1) (str + (MIN_MATCH - 1))).
  { symmetry. apply (aeq_get _ _ _ _ (rg_win _ _ _ _ _ _ _ _ R));
      [rewrite (ig_wl s1 I1); unfold MIN_MATCH; lia | unfold MIN_MATCH; replace (str + (3 - 1)) with (str + 2) by lia; exact Hw]. }
  rewrite EW. rewrite (update_hash_relG _ _ _ _ _ _ _ _ _ _ R). relg_fields R.
  set (h := update_hash s1 (ds_ins_h s1) _).
  assert (Hh : 0 <= h < ds_hash_size s1) by (unfold h; apply update_hash_rangeG; exact I1).
  dsrG.
  assert (EH : arr_get (ds_head s2) h = arr_get (ds_head s1) h).
  { symmetry. apply (aeq_get _ _ _ _ (rg_head _ _ _ _ _ _ _ _ R)); [rewrite (ig_hl s1 I1); lia | exact I]. }
  rewrite EH. set (mh := arr_get (ds_head s1) h).
  pose proof (land_wmaskG s1 str I1) as LW.
  split; [reflexivity|].
  pose proof (rg_chain _ _ _ _ _ _ _ _ R) as [CH CP].
  assert (CVmh : cvG C bnd (ds_w_mask s1) mh) by (unfold mh; apply CH; exact Hh).
  refine (conj _ CVmh).
  assert (CVW : forall v, cvG C bnd (ds_w_mask s1) v -> cvG (fun p => C p \/ p = Z.land str (ds_w_mask s1)) bnd (ds_w_mask s1) v)
    by (intros v Hv; eapply cvG_mono; [exact Hv|intros; left; assumption|lia]).
  eapply relg_set_head.
  - eapply relg_set_prev; [apply relg_set_ins_h; exact R | exact (aeq_set C _ _ (Z.land str (ds_w_mask s1)) mh (rg_prev _ _ _ _ _ _ _ _ R)) |].
    split; dsrG.
    + intros h' Hh'. apply CVW. apply CH. exact Hh'.
    + intros p [Cp| ->].
      * destruct (CP p Cp) as [Rp CVp]. split; [exact Rp|]. rewrite arr_get_set. unfold arr_inb. rewrite (ig_pl s1 I1).
        destruct ((Z.land str (ds_w_mask s1) =? p) && _); apply CVW; assumption.
      * split; [lia|]. rewrite arr_get_set_same by (rewrite (ig_pl s1 I1); lia). apply CVW. exact CVmh.
  - eapply aeq_mono; [apply aeq_set; exact (rg_head _ _ _ _ _ _ _ _ R)|]. intros; left; exact I.
  - dsrG. exact (aeq_set C _ _ (Z.land str (ds_w_mask s1)) mh (rg_prev _ _ _ _ _ _ _ _ R)).
  - split; dsrG.
    + intros h' Hh'. rewrite arr_get_set. unfold arr_inb. rewrite (ig_hl s1 I1).
      destruct ((h =? h') && _); [|apply CVW; apply CH; exact Hh'].
      unfold cvG. rewrite wrap16_id by lia. split; [lia|]. right. split; [lia|]. split; [lia|]. right. reflexivity.
    + intros p [Cp| ->].
      * destruct (CP p Cp) as [Rp CVp]. split; [exact Rp|]. rewrite arr_get_set. unfold arr_inb. rewrite (ig_pl s1 I1).
        destruct ((Z.land str (ds_w_mask s1) =? p) && _); apply CVW; assumption.
      * split; [lia|]. rewrite arr_get_set_same by (rewrite (ig_pl s1 I1); lia). apply CVW. exact CVmh.
Qed.

(** ** 2. read_buf (no geometry in it; Z/DeflateTaintLz's proofs over INVG / RELG) *)

Lemma INVG_read_buf s dst n : INVG s -> 0 <= n -> INVG (fst (read_buf s dst n)).
Proof.
  intros I Hn. pose proof (read_buf_len s dst n Hn (ig_ain s I)) as (L1 & L2 & L3).
  revert L1 L2 L3. unfold read_buf, cs_emit. cbv zeta.
  set (len := if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)).
  destruct (Z.eqb_spec len 0); [cbn [fst snd]; intros; exact I|].
  set (bytes := arr_slice _ _ len).
  destruct dst; dsr; destruct (ds_wrap s =? 1); [|destruct (ds_wrap s =? 2)| |destruct (ds_wrap s =? 2)]; dsr; intros L1 L2 L3;
  destruct I; constructor; dsrG; try assumption; try (rewrite ?arr_len_upd; assumption); try lia.
Qed.

Lemma read_buf_window_relG W C B bnd ms pm s1 s2 off n :
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> 0 <= n ->
  let r1 := read_buf s1 (RB_window off) n in let r2 := read_buf s2 (RB_window off) n in
  snd r1 = snd r2 /\ ds_strm (fst r1) = ds_strm (fst r2)
  /\ RELG (fun i => W i \/ off <= i < off + snd r1) C B bnd ms pm (fst r1) (fst r2).
Proof.
  intros R I1 Hn. pose proof (rg_clean _ _ _ _ _ _ _ _ R) as EC.
  unfold read_buf, cs_emit. cbv zeta. dsr. relg_fields R.
  set (len := if n <? cs_avail_in (ds_strm s1) then n else cs_avail_in (ds_strm s1)).
  destruct (Z.eqb_spec len 0) as [L0|L0].
  - cbn [fst snd]. split; [reflexivity|]. split; [relg_fields R; reflexivity|].
    eapply relg_weaken; [exact R| intros i [Hi|Hi]; [exact Hi|lia] | auto | lia].
  - cbn [fst snd]. dsr. set (bytes := arr_slice _ _ len).
    pose proof (ig_ain s1 I1) as AIN.
    assert (Hlen : 0 <= len <= n) by (unfold len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm s1))); lia).
    split; [reflexivity|]. split; [reflexivity|].
    assert (BL : zlength bytes = len) by (unfold bytes; rewrite arr_slice_length; lia).
    set (st' := cset_total_in _ _). clearbody st'.
    apply relg_set_strm. eapply relg_set_window; [exact R|].
    eapply aeq_mono; [apply aeq_upd; exact (rg_win _ _ _ _ _ _ _ _ R)|].
    intros i [Hi|Hi]; [left; exact Hi|right; rewrite BL; exact Hi].
Qed.

(** ** 3. slide_hash: positions move down by w_size *)

Lemma land_sub_wsizeG s v : INVG s -> ds_w_size s <= v < 2 * ds_w_size s ->
  Z.land (v - ds_w_size s) (ds_w_mask s) = Z.land v (ds_w_mask s).
Proof.
  intros I Hv. destruct (ig_geo _ I) as (Wb & Ew & _). rewrite (ig_wmask _ I). rewrite Ew in *.
  replace (2 ^ ds_w_bits s - 1) with (Z.ones (ds_w_bits s)) by (rewrite Z.ones_equiv; lia).
  rewrite !Z.land_ones by lia.
  replace v with ((v - 2 ^ ds_w_bits s) + 1 * 2 ^ ds_w_bits s) at 2 by lia.
  rewrite Z.mod_add by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

Lemma cvG_shm s C bnd v : INVG s -> cvG C bnd (ds_w_mask s) v ->
  cvG C (bnd - ds_w_size s) (ds_w_mask s) (shm (ds_w_size s) v).
Proof.
  intros I [A Bq]. destruct (INVG_geo s I) as (Ws & _ & Em & _ & _).
  rewrite shm_small by lia. destruct (Z.leb_spec (ds_w_size s) v).
  - split; [lia|]. destruct Bq as [->|[B1 [B2 B3]]]; [lia|]. right. split; [lia|]. split; [lia|].
    rewrite (land_sub_wsizeG s v I) by lia. exact B3.
  - split; [lia|]. left. reflexivity.
Qed.

Lemma slide_hash_get_headG s i : INVG s ->
  arr_get (ds_head (slide_hash s)) i
  = if (0 <=? i) && (i <? ds_hash_size s) then shm (ds_w_size s) (arr_get (ds_head s) i) else arr_get (ds_head s) i.
Proof.
  intros I. destruct (INVG_geo s I) as (_ & Hh & _). unfold slide_hash. dsr.
  apply slide_hash_loop_get; [rewrite Z2Nat.id by lia; reflexivity | rewrite (ig_hl s I); lia].
Qed.
Lemma slide_hash_get_prevG s i : INVG s ->
  arr_get (ds_prev (slide_hash s)) i
  = if (0 <=? i) && (i <? ds_w_size s) then shm (ds_w_size s) (arr_get (ds_prev s) i) else arr_get (ds_prev s) i.
Proof.
  intros I. destruct (INVG_geo s I) as (Ws & _). unfold slide_hash. dsr.
  apply slide_hash_loop_get; [rewrite Z2Nat.id by lia; reflexivity | rewrite (ig_pl s I); lia].
Qed.

Lemma INVG_slide_hash s : INVG s -> INVG (slide_hash s).
Proof.
  intros I. unfold slide_hash. dsr.
  pose proof (slide_hash_loop_len (Z.to_nat (ds_hash_size s)) (ds_head s) (ds_hash_size s) (ds_w_size s)) as LH.
  pose proof (slide_hash_loop_len (Z.to_nat (ds_w_size s)) (ds_prev s) (ds_w_size s) (ds_w_size s)) as LP.
  set (H' := slide_hash_loop (Z.to_nat (ds_hash_size s)) (ds_head s) (ds_hash_size s) (ds_w_size s)) in *. clearbody H'.
  set (P' := slide_hash_loop (Z.to_nat (ds_w_size s)) (ds_prev s) (ds_w_size s) (ds_w_size s)) in *. clearbody P'.
  destruct I; constructor; dsrG; try assumption; try (rewrite ?LH, ?LP; assumption).
Qed.

Lemma slide_hash_relG W C B bnd ms pm s1 s2 :
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> INVG s2 ->
  RELG W C B (bnd - ds_w_size s1) ms pm (slide_hash s1) (slide_hash s2).
Proof.
  intros R I1 I2. pose proof (fun i => slide_hash_get_headG s1 i I1) as GH1.
  pose proof (fun i => slide_hash_get_prevG s1 i I1) as GP1.
  destruct (INVG_geo s1 I1) as (Ws & Hs & _).
  unfold slide_hash in *. dsr. relg_fields R.
  pose proof (rg_chain _ _ _ _ _ _ _ _ R) as [CH CP].
  pose proof (aeq_slide _ _ _ (ds_hash_size s1) (ds_w_size s1) (rg_head _ _ _ _ _ _ _ _ R)
                ltac:(rewrite (ig_hl s1 I1); reflexivity) ltac:(lia)) as AH.
  pose proof (aeq_slide _ _ _ (ds_w_size s1) (ds_w_size s1) (rg_prev _ _ _ _ _ _ _ _ R)
                ltac:(rewrite (ig_pl s1 I1); reflexivity) ltac:(lia)) as AP.
  set (H1' := slide_hash_loop (Z.to_nat (ds_hash_size s1)) (ds_head s1) (ds_hash_size s1) (ds_w_size s1)) in *. clearbody H1'.
  set (H2' := slide_hash_loop (Z.to_nat (ds_hash_size s1)) (ds_head s2) (ds_hash_size s1) (ds_w_size s1)) in *. clearbody H2'.
  set (P1' := slide_hash_loop (Z.to_nat (ds_w_size s1)) (ds_prev s1) (ds_w_size s1) (ds_w_size s1)) in *. clearbody P1'.
  set (P2' := slide_hash_loop (Z.to_nat (ds_w_size s1)) (ds_prev s2) (ds_w_size s1) (ds_w_size s1)) in *. clearbody P2'.
  assert (CHh : forall h, 0 <= h < ds_hash_size s1 -> cvG C (bnd - ds_w_size s1) (ds_w_mask s1) (arr_get H1' h)).
  { intros h Hh. rewrite (GH1 h).
    replace ((0 <=? h) && (h <? ds_hash_size s1)) with true
      by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    apply cvG_shm; [exact I1|]. apply CH. exact Hh. }
  assert (CPp : forall p, C p -> 0 <= p < ds_w_size s1 /\ cvG C (bnd - ds_w_size s1) (ds_w_mask s1) (arr_get P1' p)).
  { intros p Cp. destruct (CP p Cp) as [Rp CVp]. split; [exact Rp|]. rewrite (GP1 p).
    replace ((0 <=? p) && (p <? ds_w_size s1)) with true
      by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    apply cvG_shm; [exact I1|exact CVp]. }
  eapply relg_set_prev; [eapply relg_set_head; [exact R | exact AH | dsr; exact (rg_prev _ _ _ _ _ _ _ _ R) | ] | exact AP | ].
  - split; dsr; [|exact CP]. intros h Hh. eapply cvG_mono; [apply CHh; exact Hh|auto|lia].
  - split; dsr; [exact CHh|exact CPp].
Qed.

(** ** 4. fill_window_insert *)

Lemma INVG_fill_window_insert : forall f s str, INVG s -> INVG (fill_window_insert f s str).
Proof.
  induction f as [|f IH]; intros s str I; [exact I|]. rewrite fill_window_insert_step.
  destruct (Z.eqb_spec (ds_insert s) 0) as [Z0|NZ]; cbn [negb]; [exact I|].
  pose proof (INVG_insert_string s str I) as I'. pose proof (ig_ins _ I') as II.
  assert (Ei : ds_insert (fst (insert_string s str)) = ds_insert s) by (unfold insert_string; dsr; reflexivity).
  set (s' := fst (insert_string s str)) in *. clearbody s'.
  pose proof (INVG_set_insert s' (ds_insert s' - 1) ltac:(rewrite Ei in *; lia) I') as I''.
  cbv zeta. destruct (_ <? _); [exact I''|apply IH; exact I''].
Qed.

(** the geometry fields fill_window reads: w_size and window_size, unchanged by every helper *)
Definition gw (s : deflate_state) : Z * Z * Z := (ds_w_size s, ds_window_size s, ds_w_mask s).

Lemma gw_wz s t : gw t = gw s -> ds_window_size t = ds_window_size s.
Proof. unfold gw. intros E. injection E as _ E2 _. exact E2. Qed.

Lemma fill_window_insert_gw : forall f s str, gw (fill_window_insert f s str) = gw s.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|]. rewrite fill_window_insert_step.
  destruct (negb _); [|reflexivity]. cbv zeta. destruct (_ <? _); [|rewrite IH]; unfold insert_string; reflexivity.
Qed.
Lemma read_buf_gw s dst k : gw (fst (read_buf s dst k)) = gw s.
Proof. unfold read_buf, gw. destruct (_ =? 0); [reflexivity|]. destruct dst; dsr; reflexivity. Qed.

Lemma fill_window_insert_relG : forall f W C B bnd ms pm s1 s2 str K,
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> INVG s2 -> str + ds_insert s1 = K -> 0 <= str -> K - 1 <= bnd ->
  K <= ds_strstart s1 ->
  (forall i, 0 <= i < K + ds_lookahead s1 -> W i) -> MIN_MATCH <= ds_lookahead s1 + ds_insert s1 ->
  exists C', (forall p, C p -> C' p)
    /\ RELG W C' B bnd ms pm (fill_window_insert f s1 str) (fill_window_insert f s2 str).
Proof.
  induction f as [|f IH]; intros W C B bnd ms pm s1 s2 str K R I1 I2 HK Hs Kb Kss HW HL.
  - exists C. split; [auto|]. exact R.
  - rewrite !fill_window_insert_step.
    relg_fields R. destruct (Z.eqb_spec (ds_insert s1) 0) as [Z0|NZ]; cbn [negb].
    + exists C. split; [auto|]. exact R.
    + pose proof (ig_ins s1 I1) as II. pose proof (ig_sl s1 I1) as SL. unfold MIN_MATCH in HL.
      destruct (INVG_geo s1 I1) as (Wsz1 & _ & _ & Ewz1 & _).
      destruct (insert_string_relG W C B bnd ms pm s1 s2 str R I1 I2 ltac:(lia) ltac:(lia) ltac:(apply HW; lia) ltac:(lia))
        as (_ & R1 & _).
      pose proof (INVG_insert_string s1 str I1) as I1'. pose proof (INVG_insert_string s2 str I2) as I2'.
      set (s1' := fst (insert_string s1 str)) in *. set (s2' := fst (insert_string s2 str)) in *.
      assert (E1 : ds_insert s1' = ds_insert s1 /\ ds_lookahead s1' = ds_lookahead s1 /\ ds_strstart s1' = ds_strstart s1
                   /\ ds_window_size s1' = ds_window_size s1 /\ ds_w_mask s1' = ds_w_mask s1)
        by (subst s1'; unfold insert_string; dsr; repeat split; reflexivity).
      assert (E2 : ds_insert s2' = ds_insert s1 /\ ds_strstart s2' = ds_strstart s1)
        by (subst s2'; unfold insert_string; dsr; relg_fields R; repeat split; reflexivity).
      clearbody s1' s2'. destruct E1 as (Ei & El & Es & Ew & Em). destruct E2 as (Ei2 & Es2).
      cbv zeta. dsr. relg_fields R1. rewrite Ei, El.
      pose proof (relg_set_insert _ _ _ _ _ _ s1' s2' (ds_insert s1 - 1) R1) as R2.
      pose proof (INVG_set_insert s1' (ds_insert s1 - 1) ltac:(lia) I1') as I1''.
      pose proof (INVG_set_insert s2' (ds_insert s1 - 1) ltac:(lia) I2') as I2''.
      destruct (Z.ltb_spec (ds_lookahead s1 + (ds_insert s1 - 1)) MIN_MATCH).
      * exists (fun p => C p \/ p = Z.land str (ds_w_mask s1)). split; [auto|]. exact R2.
      * destruct (IH W _ B bnd ms pm _ _ (str + 1) K R2 I1'' I2'') as (C' & HC' & R3);
          try (dsr; rewrite ?Ei, ?El, ?Es; unfold MIN_MATCH in *; lia).
        { intros i Hi. apply HW. dsr. rewrite El in Hi. lia. }
        exists C'. split; [intros p Cp; apply HC'; left; exact Cp|]. exact R3.
Qed.

(** ** 5. fill_window_high *)

Lemma INVG_fill_window_high s : INVG s -> INVG (fill_window_high s).
Proof.
  intros I. pose proof (ig_hw s I) as Hhw. pose proof (ig_sl s I) as Hsl. pose proof (ig_ss s I). pose proof (ig_look s I).
  destruct (INVG_geo s I) as (Ws & _ & _ & Ewz & _).
  unfold fill_window_high. cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_window_size s)) as [L1|L1]; [|exact I].
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [L2|L2].
  - set (init := if WIN_INIT <? ds_window_size s - (ds_strstart s + ds_lookahead s) then WIN_INIT
                 else ds_window_size s - (ds_strstart s + ds_lookahead s)).
    assert (Hi : 0 <= init <= ds_window_size s - (ds_strstart s + ds_lookahead s))
      by (unfold init, WIN_INIT, MAX_MATCH; destruct (Z.ltb_spec 258 (ds_window_size s - (ds_strstart s + ds_lookahead s))); lia).
    rewrite (wrap32_id init) by lia.
    pose proof (arr_len_fill (ds_window s) (ds_strstart s + ds_lookahead s) init 0) as L. rewrite (ig_wl s I) in L.
    set (a1 := arr_fill (ds_window s) _ init 0) in *. clearbody a1.
    apply INVG_set_high_water; [dsr; lia|]. destruct I; constructor; dsrG; assumption.
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + WIN_INIT)) as [L3|L3]; [|exact I].
    set (init := if ds_window_size s - ds_high_water s <? ds_strstart s + ds_lookahead s + WIN_INIT - ds_high_water s
                 then ds_window_size s - ds_high_water s else ds_strstart s + ds_lookahead s + WIN_INIT - ds_high_water s).
    assert (Hi : 0 <= init <= ds_window_size s - ds_high_water s)
      by (unfold init, WIN_INIT, MAX_MATCH in *;
          destruct (Z.ltb_spec (ds_window_size s - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia).
    rewrite (wrap32_id init) by lia.
    pose proof (arr_len_fill (ds_window s) (ds_high_water s) init 0) as L. rewrite (ig_wl s I) in L.
    set (a1 := arr_fill (ds_window s) _ init 0) in *. clearbody a1.
    apply INVG_set_high_water; [dsr; lia|]. destruct I; constructor; dsrG; assumption.
Qed.

Lemma fill_window_high_relG W C B bnd ms pm s1 s2 :
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> INVG s2 -> (forall i, i < WHI s1 -> W i) ->
  exists W', (forall i, i < WHI (fill_window_high s1) -> W' i)
    /\ RELG W' C B bnd ms pm (fill_window_high s1) (fill_window_high s2).
Proof.
  intros R I1 I2 HW.
  pose proof (ig_hw s1 I1) as Hhw. pose proof (ig_sl s1 I1) as Hsl. pose proof (ig_ss s1 I1). pose proof (ig_look s1 I1).
  destruct (INVG_geo s1 I1) as (Ws & _ & _ & Ewz & _).
  unfold fill_window_high. relg_fields R. cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s1) (ds_window_size s1)) as [L1|L1].
  2:{ exists W. split; [exact HW|exact R]. }
  destruct (Z.ltb_spec (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1)) as [L2|L2].
  - set (init := if WIN_INIT <? ds_window_size s1 - (ds_strstart s1 + ds_lookahead s1) then WIN_INIT
                 else ds_window_size s1 - (ds_strstart s1 + ds_lookahead s1)).
    assert (Hi : 0 <= init <= ds_window_size s1 - (ds_strstart s1 + ds_lookahead s1))
      by (unfold init, WIN_INIT, MAX_MATCH; destruct (Z.ltb_spec 258 (ds_window_size s1 - (ds_strstart s1 + ds_lookahead s1))); lia).
    rewrite (wrap32_id init) by lia.
    exists (fun i => W i \/ ds_strstart s1 + ds_lookahead s1 <= i < ds_strstart s1 + ds_lookahead s1 + init). split.
    + intros i Hiw. unfold WHI in *. dsr.
      destruct (Z_lt_le_dec i (ds_strstart s1 + ds_lookahead s1)); [left; apply HW; lia|right; lia].
    + apply relg_set_high_water.
      pose proof (aeq_fill W _ _ (ds_strstart s1 + ds_lookahead s1) init 0 (rg_win _ _ _ _ _ _ _ _ R)) as AW.
      set (a1 := arr_fill (ds_window s1) _ init 0) in *. clearbody a1.
      set (a2 := arr_fill (ds_window s2) _ init 0) in *. clearbody a2.
      eapply relg_set_window; [exact R|exact AW].
  - destruct (Z.ltb_spec (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1 + WIN_INIT)) as [L3|L3].
    2:{ exists W. split; [exact HW|exact R]. }
    set (init := if ds_window_size s1 - ds_high_water s1 <? ds_strstart s1 + ds_lookahead s1 + WIN_INIT - ds_high_water s1
                 then ds_window_size s1 - ds_high_water s1 else ds_strstart s1 + ds_lookahead s1 + WIN_INIT - ds_high_water s1).
    assert (Hi : 0 <= init <= ds_window_size s1 - ds_high_water s1)
      by (unfold init, WIN_INIT, MAX_MATCH in *;
          destruct (Z.ltb_spec (ds_window_size s1 - ds_high_water s1) (ds_strstart s1 + ds_lookahead s1 + 258 - ds_high_water s1)); lia).
    rewrite (wrap32_id init) by lia.
    exists (fun i => W i \/ ds_high_water s1 <= i < ds_high_water s1 + init). dsr. relg_fields R. split.
    + intros i Hiw. unfold WHI in *. dsr. destruct (Z_lt_le_dec i (ds_high_water s1)); [left; apply HW; lia|right; lia].
    + apply relg_set_high_water.
      pose proof (aeq_fill W _ _ (ds_high_water s1) init 0 (rg_win _ _ _ _ _ _ _ _ R)) as AW.
      set (a1 := arr_fill (ds_window s1) _ init 0) in *. clearbody a1.
      set (a2 := arr_fill (ds_window s2) _ init 0) in *. clearbody a2.
      eapply relg_set_window; [exact R|exact AW].
Qed.

(** ** 6. One fill_window step: the slide (fws) and the read (fwr), at wsize = w_size *)

Definition fws_s4G (s : deflate_state) (A : arr) (m : Z) : deflate_state :=
  set_block_start (set_strstart (set_match_start (set_window s A) m) (ds_strstart s - ds_w_size s))
    (ds_block_start s - ds_w_size s).
Definition fws_preG (s : deflate_state) (A : arr) (m : Z) : deflate_state :=
  if ds_strstart s - ds_w_size s <? ds_insert s then set_insert (fws_s4G s A m) (ds_strstart s - ds_w_size s)
  else fws_s4G s A m.

Lemma fws_preG_facts s A m : INVG s -> arr_len A = ds_window_size s -> ds_w_size s <= ds_strstart s ->
  let s5 := fws_preG s A m in
  INVG s5 /\ ds_strstart s5 = ds_strstart s - ds_w_size s /\ ds_lookahead s5 = ds_lookahead s
  /\ ds_high_water s5 = ds_high_water s
  /\ ds_level s5 = ds_level s /\ ds_strm s5 = ds_strm s /\ ds_block_start s5 = ds_block_start s - ds_w_size s
  /\ ds_window s5 = A /\ ds_match_start s5 = m /\ ds_prev s5 = ds_prev s /\ ds_head s5 = ds_head s
  /\ gw s5 = gw s.
Proof.
  intros I LA SS. pose proof (ig_ss s I). pose proof (ig_look s I). pose proof (ig_sl s I). pose proof (ig_ins s I).
  pose proof (ig_hw s I).
  unfold fws_preG, fws_s4G, gw. dsr. destruct (Z.ltb_spec (ds_strstart s - ds_w_size s) (ds_insert s)); dsr;
      (split; [destruct I; constructor; dsrG; first [assumption | lia] | repeat split; reflexivity]).
Qed.

Lemma fws_eqG s : INVG s -> fws s (ds_w_size s) =
  if ds_w_size s + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then
    (slide_hash (fws_preG s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s + ds_lookahead s - ds_w_size s))
                  (wrap32 (ds_match_start s - ds_w_size s))),
     3 * ds_w_size s - (ds_strstart s + ds_lookahead s))
  else (s, 2 * ds_w_size s - (ds_strstart s + ds_lookahead s)).
Proof.
  intros I. pose proof (ig_ss s I). pose proof (ig_look s I). pose proof (ig_sl s I).
  destruct (INVG_geo s I) as (Ws & _ & _ & Ewz & _).
  unfold fws. rewrite Ewz in *. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  rewrite (wrap32_id (2 * ds_w_size s - ds_lookahead s - ds_strstart s)) by lia.
  destruct (Z.leb_spec (ds_w_size s + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [SL|SL]; [|f_equal; lia].
  rewrite (wrap32_id (ds_w_size s - _)) by lia. rewrite (wrap32_id (_ + ds_w_size s)) by lia.
  unfold fws_preG, fws_s4G. dsr.
  replace (ds_w_size s - (2 * ds_w_size s - ds_lookahead s - ds_strstart s)) with (ds_strstart s + ds_lookahead s - ds_w_size s)
    by lia.
  f_equal. lia.
Qed.

Lemma slide_hash_gw s : gw (slide_hash s) = gw s.
Proof. unfold slide_hash, gw. dsr. reflexivity. Qed.

Lemma fws_factsG s : INVG s ->
  let s' := fst (fws s (ds_w_size s)) in let more := snd (fws s (ds_w_size s)) in
  INVG s' /\ more = ds_window_size s' - (ds_strstart s' + ds_lookahead s') /\ ds_lookahead s' = ds_lookahead s
  /\ ds_high_water s' = ds_high_water s /\ ds_level s' = ds_level s /\ ds_strm s' = ds_strm s
  /\ ds_block_start s' - ds_strstart s' = ds_block_start s - ds_strstart s
  /\ (ds_strstart s' = ds_strstart s
      \/ (ds_strstart s' = ds_strstart s - ds_w_size s /\ ds_w_size s + (ds_w_size s - MIN_LOOKAHEAD) <= ds_strstart s))
  /\ gw s' = gw s.
Proof.
  intros I. pose proof (ig_ss s I). pose proof (ig_look s I). pose proof (ig_sl s I).
  destruct (INVG_geo s I) as (Ws & _ & _ & Ewz & _).
  rewrite (fws_eqG s I). destruct (Z.leb_spec (ds_w_size s + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s)) as [SL|SL];
    cbv zeta; cbn [fst snd].
  2:{ split; [exact I|]. repeat split; try reflexivity; try lia. }
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in SL.
  set (A := arr_blit _ 0 _ (ds_w_size s) _).
  assert (LA : arr_len A = ds_window_size s) by (unfold A; rewrite arr_len_blit; apply (ig_wl s I)). clearbody A.
  set (m := wrap32 _). clearbody m.
  destruct (fws_preG_facts s A m I LA ltac:(lia)) as (I5 & E1 & E2 & E3 & E4 & E5 & E6 & _ & _ & _ & _ & G5).
  set (s5 := fws_preG s A m) in *. clearbody s5.
  pose proof (slide_hash_gw s5) as G6.
  split; [apply INVG_slide_hash; exact I5|].
  unfold gw in G5, G6 |- *. unfold slide_hash. dsr. injection G5 as G5a G5b G5c.
  rewrite E1, E2, E3, E4, E5, E6, G5a, G5b, G5c. rewrite Ewz. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH.
  repeat split; try reflexivity; try lia.
Qed.

Lemma fws_relG W C B bnd ms pm s1 s2 :
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> INVG s2 -> (forall i, i < WHI s1 -> W i) ->
  snd (fws s1 (ds_w_size s1)) = snd (fws s2 (ds_w_size s1))
  /\ RELG W C B (bnd - (ds_strstart s1 - ds_strstart (fst (fws s1 (ds_w_size s1))))) ms pm
         (fst (fws s1 (ds_w_size s1))) (fst (fws s2 (ds_w_size s1)))
  /\ WHI (fst (fws s1 (ds_w_size s1))) <= WHI s1.
Proof.
  intros R I1 I2 HW. pose proof (ig_ss s1 I1). pose proof (ig_look s1 I1). pose proof (ig_sl s1 I1). pose proof (ig_hw s1 I1).
  destruct (INVG_geo s1 I1) as (Ws & _ & _ & Ewz & _).
  assert (EW2 : ds_w_size s2 = ds_w_size s1) by (relg_fields R; reflexivity).
  pose proof (fws_eqG s2 I2) as F2. rewrite EW2 in F2.
  rewrite (fws_eqG s1 I1), F2. relg_fields R.
  destruct (Z.leb_spec (ds_w_size s1 + (ds_w_size s1 - MIN_LOOKAHEAD)) (ds_strstart s1)) as [SL|SL]; cbn [fst snd].
  2:{ split; [reflexivity|]. split; [|lia]. replace (bnd - (ds_strstart s1 - ds_strstart s1)) with bnd by lia. exact R. }
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in SL.
  split; [reflexivity|].
  pose proof (aeq_blit_self W (ds_window s1) (ds_window s2) 0 (ds_w_size s1) (ds_strstart s1 + ds_lookahead s1 - ds_w_size s1)
                (rg_win _ _ _ _ _ _ _ _ R) ltac:(lia) ltac:(lia) ltac:(rewrite (ig_wl s1 I1); lia)) as AW.
  specialize (AW ltac:(intros k Hk; apply HW; unfold WHI; lia)).
  set (A1 := arr_blit (ds_window s1) 0 _ (ds_w_size s1) _) in *.
  assert (LA1 : arr_len A1 = ds_window_size s1) by (unfold A1; rewrite arr_len_blit; apply (ig_wl s1 I1)). clearbody A1.
  set (A2 := arr_blit (ds_window s2) 0 _ (ds_w_size s1) _) in *.
  assert (LA2 : arr_len A2 = ds_window_size s1)
    by (unfold A2; rewrite arr_len_blit; rewrite (ig_wl s2 I2); relg_fields R; reflexivity). clearbody A2.
  assert (R5 : RELG W C B bnd ms pm (fws_preG s1 A1 (wrap32 (ds_match_start s1 - ds_w_size s1)))
                                   (fws_preG s2 A2 (wrap32 (ds_match_start s2 - ds_w_size s1)))).
  { unfold fws_preG, fws_s4G. relg_fields R. destruct (Z.ltb_spec (ds_strstart s1 - ds_w_size s1) (ds_insert s1)).
    all: try apply relg_set_insert; apply relg_set_block_start; apply relg_set_strstart.
    all: apply relg_set_match_start; [|intros Hms; rewrite (rg_ms _ _ _ _ _ _ _ _ R Hms); reflexivity].
    all: eapply relg_set_window; [exact R|]; eapply aeq_mono; [exact AW|]; intros i Wi; left; exact Wi. }
  destruct (fws_preG_facts s1 A1 (wrap32 (ds_match_start s1 - ds_w_size s1)) I1 LA1 ltac:(lia)) as (I51 & E1 & E2 & E3 & _ & _ & _ & _ & _ & _ & _ & G51).
  destruct (fws_preG_facts s2 A2 (wrap32 (ds_match_start s2 - ds_w_size s1)) I2
              ltac:(relg_fields R; exact LA2) ltac:(relg_fields R; lia)) as (I52 & _).
  set (s51 := fws_preG s1 A1 _) in *. clearbody s51. set (s52 := fws_preG s2 A2 _) in *. clearbody s52.
  pose proof (slide_hash_relG _ _ _ _ _ _ _ _ R5 I51 I52) as R6.
  assert (Ess : ds_strstart (slide_hash s51) = ds_strstart s1 - ds_w_size s1) by (unfold slide_hash; dsr; exact E1).
  assert (Ews : ds_w_size s51 = ds_w_size s1) by (unfold gw in G51; injection G51 as G; exact G).
  rewrite Ess. rewrite Ews in R6. replace (bnd - (ds_strstart s1 - (ds_strstart s1 - ds_w_size s1))) with (bnd - ds_w_size s1) by lia.
  split; [exact R6|]. unfold WHI, slide_hash. dsr. rewrite E1, E2, E3. lia.
Qed.

Lemma fwr_factsG s more : INVG s -> more = ds_window_size s - (ds_strstart s + ds_lookahead s) ->
  let s' := fst (fwr s more) in
  INVG s' /\ ds_strstart s' = ds_strstart s /\ ds_high_water s' = ds_high_water s /\ ds_level s' = ds_level s
  /\ ds_block_start s' = ds_block_start s
  /\ ds_lookahead s <= ds_lookahead s' /\ ds_strstart s' + ds_lookahead s' <= ds_window_size s
  /\ 0 <= cs_avail_in (ds_strm s') /\ ds_lookahead s' + cs_avail_in (ds_strm s') = ds_lookahead s + cs_avail_in (ds_strm s)
  /\ (snd (fwr s more) = true <-> cs_avail_in (ds_strm s) = 0)
  /\ gw s' = gw s.
Proof.
  intros I Hm. pose proof (ig_ss s I). pose proof (ig_look s I). pose proof (ig_sl s I). pose proof (ig_ain s I) as AIN.
  unfold fwr. destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0]; cbv zeta; cbn [fst snd].
  { split; [exact I|]. repeat split; try reflexivity; try lia. }
  pose proof (read_buf_len s (RB_window (ds_strstart s + ds_lookahead s)) more ltac:(lia) AIN) as (L1 & L2 & L3).
  pose proof (INVG_read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more I ltac:(lia)) as I'.
  pose proof (read_buf_gw s (RB_window (ds_strstart s + ds_lookahead s)) more) as Egw.
  assert (Er : lzk (fst (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more)) =
              (ds_strstart s, ds_lookahead s, ds_high_water s, ds_level s, ds_block_start s,
               ds_strm (fst (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more)))).
  { unfold read_buf, lzk. destruct (_ =? 0); [reflexivity|]. dsr. reflexivity. }
  destruct (read_buf s _ more) as [s' n]. cbn [fst snd] in *.
  unfold lzk in Er.
  pose proof (f_equal (fun p => snd (fst p)) Er) as Ebs. pose proof (f_equal (fun p => snd (fst (fst p))) Er) as Elv.
  pose proof (f_equal (fun p => snd (fst (fst (fst p)))) Er) as Ehw.
  pose proof (f_equal (fun p => snd (fst (fst (fst (fst p))))) Er) as Elk.
  pose proof (f_equal (fun p => fst (fst (fst (fst (fst p))))) Er) as Ess. cbn [fst snd] in Ebs, Elv, Ehw, Elk, Ess. clear Er.
  assert (Ewz : ds_window_size s' = ds_window_size s) by (unfold gw in Egw; injection Egw as _ G _; exact G).
  pose proof (INVG_set_lookahead s' (ds_lookahead s' + n) ltac:(lia) ltac:(lia) I') as I''.
  match goal with |- INVG ?x /\ _ => set (s'' := x) end.
  assert (F : INVG s'' /\ lzk s'' = lzk (set_lookahead s' (ds_lookahead s' + n)) /\ gw s'' = gw s').
  { subst s''. match goal with |- context [if ?c then _ else _] => destruct c end;
      [|split; [exact I''|split; reflexivity]].
    rewrite fill_window_insert_lzk, fill_window_insert_gw. split; [|split; reflexivity].
    apply INVG_fill_window_insert. apply INVG_set_ins_h, INVG_set_ins_h. exact I''. }
  clearbody s''. destruct F as [F1 [F2 F3]]. unfold lzk in F2.
  pose proof (f_equal (fun p => snd p) F2) as Est'. pose proof (f_equal (fun p => snd (fst p)) F2) as Ebs'.
  pose proof (f_equal (fun p => snd (fst (fst p))) F2) as Elv'. pose proof (f_equal (fun p => snd (fst (fst (fst p)))) F2) as Ehw'.
  pose proof (f_equal (fun p => snd (fst (fst (fst (fst p))))) F2) as Elk'.
  pose proof (f_equal (fun p => fst (fst (fst (fst (fst p))))) F2) as Ess'.
  cbn [fst snd] in Est', Ebs', Elv', Ehw', Elk', Ess'. clear F2.
  split; [exact F1|]. dsr. rewrite Est', Ebs', Elv', Ehw', Elk', Ess', Ebs, Elv, Ehw, Ess, Elk, L3.
  rewrite F3, <- Egw.
  repeat split; try reflexivity; try lia.
Qed.

Lemma relg_bnd_up W C B bnd bnd' ms pm s1 s2 : RELG W C B bnd ms pm s1 s2 -> bnd <= bnd' -> RELG W C B bnd' ms pm s1 s2.
Proof.
  intros R Hb. eapply relg_rebnd; [exact R|]. destruct (rg_chain _ _ _ _ _ _ _ _ R) as [CH CP]. split.
  - intros h Hh. eapply cvG_mono; [apply CH; exact Hh|auto|exact Hb].
  - intros p Cp. destruct (CP p Cp) as [A X]. split; [exact A|]. eapply cvG_mono; [exact X|auto|exact Hb].
Qed.

Lemma fwr_relG W C B bnd ms pm s1 s2 more :
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> INVG s2 -> (forall i, i < WHI s1 -> W i) ->
  more = ds_window_size s1 - (ds_strstart s1 + ds_lookahead s1) -> bnd <= ds_strstart s1 ->
  snd (fwr s1 more) = snd (fwr s2 more)
  /\ exists W' C', (forall p, C p -> C' p) /\ (forall i, i < WHI (fst (fwr s1 more)) -> W' i)
     /\ RELG W' C' B (Z.max bnd (ds_strstart s1 - 1)) ms pm (fst (fwr s1 more)) (fst (fwr s2 more)).
Proof.
  intros R I1 I2 HW Hm Hb. pose proof (ig_ss s1 I1). pose proof (ig_look s1 I1). pose proof (ig_sl s1 I1).
  pose proof (ig_ins s1 I1).
  pose proof (relg_bnd_up _ _ _ bnd (Z.max bnd (ds_strstart s1 - 1)) _ _ _ _ R ltac:(lia)) as R0.
  unfold fwr. relg_fields R.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A0|A0]; cbv zeta; cbn [fst snd].
  { split; [reflexivity|]. exists W, C. split; [auto|]. split; [exact HW|exact R0]. }
  destruct (read_buf_window_relG _ _ _ _ _ _ _ _ (ds_strstart s1 + ds_lookahead s1) more R0 I1 ltac:(lia)) as (En & Est & R1).
  pose proof (INVG_read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more I1 ltac:(lia)) as I1'.
  pose proof (INVG_read_buf s2 (RB_window (ds_strstart s1 + ds_lookahead s1)) more I2 ltac:(lia)) as I2'.
  pose proof (read_buf_len s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more ltac:(lia) (ig_ain s1 I1)) as (L1 & L2 & L3).
  pose proof (lz5_eq _ _ (read_buf_lz5 s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more)) as (Ess & Elk & Ehw & Elv & Ebs).
  pose proof (read_buf_insert s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more) as Eins.
  pose proof (read_buf_gw s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more) as Egw.
  destruct (read_buf s1 _ more) as [s1' n]. destruct (read_buf s2 _ more) as [s2' n2]. cbn [fst snd] in *. subst n2.
  assert (Ewz : ds_window_size s1' = ds_window_size s1) by (unfold gw in Egw; injection Egw as _ G _; exact G).
  split; [reflexivity|].
  set (W' := fun i => W i \/ ds_strstart s1 + ds_lookahead s1 <= i < ds_strstart s1 + ds_lookahead s1 + n) in R1.
  assert (HW' : forall i, i < Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1 + n) -> W' i).
  { intros i Hi. subst W'. cbv beta.
    destruct (Z_lt_le_dec i (Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1))); [left; apply HW; unfold WHI; lia|right; lia]. }
  pose proof (relg_set_lookahead _ _ _ _ _ _ _ _ (ds_lookahead s1' + n) R1) as R2.
  pose proof (INVG_set_lookahead s1' (ds_lookahead s1' + n) ltac:(lia) ltac:(lia) I1') as I1''.
  pose proof (INVG_set_lookahead s2' (ds_lookahead s1' + n) ltac:(lia) ltac:(relg_fields R1; lia) I2') as I2''.
  dsr. relg_fields R1. rewrite Elk, Ess, Eins in *.
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s1 + n + ds_insert s1)) as [G|G].
  2:{ exists W', C. split; [auto|].
      split; [unfold WHI; dsr; rewrite ?Ehw, ?Ess, ?Elk; intros i Hi; apply HW'; lia|exact R2]. }
  unfold MIN_MATCH in G.
  assert (EW0 : arr_get (ds_window s2') (ds_strstart s1 - ds_insert s1) = arr_get (ds_window s1') (ds_strstart s1 - ds_insert s1)).
  { symmetry. apply (aeq_get _ _ _ _ (rg_win _ _ _ _ _ _ _ _ R1)); [rewrite (ig_wl _ I1'); lia|]. apply HW'. lia. }
  assert (EW1 : arr_get (ds_window s2') (ds_strstart s1 - ds_insert s1 + 1)
                = arr_get (ds_window s1') (ds_strstart s1 - ds_insert s1 + 1)).
  { symmetry. apply (aeq_get _ _ _ _ (rg_win _ _ _ _ _ _ _ _ R1)); [rewrite (ig_wl _ I1'); lia|]. apply HW'. lia. }
  rewrite EW0, EW1.
  match goal with |- context [fill_window_insert _ (set_ins_h (set_ins_h ?a ?x) _) _] =>
    pose proof (relg_set_ins_h _ _ _ _ _ _ _ _ x R2) as R3;
    pose proof (INVG_set_ins_h _ x I1'') as I13; pose proof (INVG_set_ins_h _ x I2'') as I23 end.
  rewrite (update_hash_relG _ _ _ _ _ _ _ _ _ _ R3).
  match goal with |- context [fill_window_insert _ (set_ins_h (set_ins_h (set_lookahead s1' ?l) ?x) ?y) _] =>
    pose proof (relg_set_ins_h _ _ _ _ _ _ _ _ y R3) as R4;
    pose proof (INVG_set_ins_h _ y I13) as I14; pose proof (INVG_set_ins_h _ y I23) as I24 end.
  match goal with |- context [fill_window_insert ?f ?a (ds_strstart s1 - ds_insert s1)] =>
    destruct (fill_window_insert_relG f W' C B (Z.max bnd (ds_strstart s1 - 1)) ms pm _ _ (ds_strstart s1 - ds_insert s1)
                (ds_strstart s1) R4 I14 I24)
      as (C' & HC' & R5); try (dsr; unfold MIN_MATCH in *; lia);
    [dsr; intros i Hi; apply HW'; lia|];
    pose proof (lz5_eq _ _ (fill_window_insert_lz5 f a (ds_strstart s1 - ds_insert s1))) as (Fss & Flk & Fhw & Flv & Fbs)
  end.
  exists W', C'. split; [exact HC'|]. split; [|exact R5].
  unfold WHI. rewrite Fss, Flk, Fhw. dsr. rewrite ?Ehw. intros i Hi; apply HW'; lia.
Qed.

(** ** 7. fill_window: the body, the loop, the whole *)

Lemma fill_window_body_factsG s : INVG s ->
  let s' := fst (fill_window_body s (ds_w_size s)) in
  INVG s' /\ ds_high_water s' = ds_high_water s /\ ds_level s' = ds_level s
  /\ ds_block_start s' - ds_strstart s' = ds_block_start s - ds_strstart s
  /\ ds_strstart s' + ds_lookahead s' <= ds_window_size s /\ gw s' = gw s.
Proof.
  intros I. rewrite fill_window_body_eq.
  pose proof (fws_factsG s I) as (I1 & Em & Elk & Ehw & Elv & Est & Ebs & Ess & G1).
  destruct (fws s (ds_w_size s)) as [s1 more]. cbn [fst snd] in *.
  pose proof (fwr_factsG s1 more I1 Em) as (I2 & Ess2 & Ehw2 & Elv2 & Ebs2 & _ & SL & _ & _ & _ & G2).
  assert (Ewz : ds_window_size s1 = ds_window_size s) by (unfold gw in G1; injection G1 as _ G _; exact G).
  cbv zeta. set (s2 := fst (fwr s1 more)) in *. clearbody s2.
  split; [exact I2|]. rewrite Ehw2, Elv2, Ebs2, Ess2, Ehw, Elv, G2, G1. rewrite Ewz in SL.
  repeat split; try reflexivity; lia.
Qed.

Lemma fill_window_body_relG W C B bnd ms pm s1 s2 :
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> INVG s2 -> (forall i, i < WHI s1 -> W i) -> bnd <= ds_strstart s1 ->
  snd (fill_window_body s1 (ds_w_size s1)) = snd (fill_window_body s2 (ds_w_size s1))
  /\ exists W' C' bnd', (forall p, C p -> C' p) /\ (forall i, i < WHI (fst (fill_window_body s1 (ds_w_size s1))) -> W' i)
     /\ bnd' <= ds_strstart (fst (fill_window_body s1 (ds_w_size s1)))
     /\ RELG W' C' B bnd' ms pm (fst (fill_window_body s1 (ds_w_size s1))) (fst (fill_window_body s2 (ds_w_size s1))).
Proof.
  intros R I1 I2 HW Hb. rewrite !fill_window_body_eq.
  pose proof (fws_factsG s1 I1) as (I1' & Em & Elk & Ehw & Elv & Est & Ebs & Ess & G1).
  assert (EW2 : ds_w_size s2 = ds_w_size s1) by (relg_fields R; reflexivity).
  pose proof (fws_factsG s2 I2) as (I2' & _). rewrite EW2 in I2'.
  pose proof (fws_relG _ _ _ _ _ _ _ _ R I1 I2 HW) as (Emore & R1 & WH1).
  destruct (fws s1 (ds_w_size s1)) as [s1' more]. destruct (fws s2 (ds_w_size s1)) as [s2' more2]. cbn [fst snd] in *.
  subst more2.
  assert (HW1 : forall i, i < WHI s1' -> W i) by (intros i Hi; apply HW; lia).
  assert (Hb1 : bnd - (ds_strstart s1 - ds_strstart s1') <= ds_strstart s1') by lia.
  pose proof (fwr_relG _ _ _ _ _ _ _ _ more R1 I1' I2' HW1 Em Hb1) as (Ebrk & W' & C' & HC' & HW' & R2).
  pose proof (fwr_factsG s1' more I1' Em) as (_ & Ess2 & _).
  cbv zeta. split; [exact Ebrk|]. exists W', C', (Z.max (bnd - (ds_strstart s1 - ds_strstart s1')) (ds_strstart s1' - 1)).
  split; [exact HC'|]. split; [exact HW'|]. split; [rewrite Ess2; lia|exact R2].
Qed.

Lemma fill_window_loop_factsG f : forall s wsize, INVG s -> wsize = ds_w_size s ->
  let s' := fill_window_loop f s wsize in
  INVG s' /\ ds_high_water s' = ds_high_water s /\ ds_level s' = ds_level s
  /\ ds_block_start s' - ds_strstart s' = ds_block_start s - ds_strstart s /\ gw s' = gw s.
Proof.
  induction f as [|f IH]; intros s wsize I Ew; cbn [fill_window_loop].
  - split; [exact I|]. repeat split; reflexivity.
  - subst wsize. pose proof (fill_window_body_factsG s I) as (I1 & Ehw & Elv & Ebs & _ & G1).
    destruct (fill_window_body s (ds_w_size s)) as [s1 brk]. cbn [fst] in *.
    destruct brk; [split; [exact I1|repeat split; assumption]|].
    destruct (_ && _); [|split; [exact I1|repeat split; assumption]].
    assert (Ew1 : ds_w_size s = ds_w_size s1) by (unfold gw in G1; injection G1 as G _ _; symmetry; exact G).
    destruct (IH s1 (ds_w_size s) I1 Ew1) as (I2 & Ehw2 & Elv2 & Ebs2 & G2). cbv zeta.
    rewrite Ehw2, Elv2, Ebs2, G2. split; [exact I2|repeat split; assumption].
Qed.

Lemma fill_window_loop_relG f : forall W C B bnd ms pm s1 s2 wsize,
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> INVG s2 -> (forall i, i < WHI s1 -> W i) -> bnd <= ds_strstart s1 ->
  wsize = ds_w_size s1 ->
  exists W' C' bnd', (forall p, C p -> C' p) /\ (forall i, i < WHI (fill_window_loop f s1 wsize) -> W' i)
     /\ bnd' <= ds_strstart (fill_window_loop f s1 wsize)
     /\ RELG W' C' B bnd' ms pm (fill_window_loop f s1 wsize) (fill_window_loop f s2 wsize).
Proof.
  induction f as [|f IH]; intros W C B bnd ms pm s1 s2 wsize R I1 I2 HW Hb Ew; cbn [fill_window_loop].
  - exists W, C, bnd. split; [auto|]. split; [exact HW|]. split; [exact Hb|exact R].
  - subst wsize.
    pose proof (fill_window_body_relG _ _ _ _ _ _ _ _ R I1 I2 HW Hb) as (Ebrk & W' & C' & bnd' & HC' & HW' & Hb' & R1).
    pose proof (fill_window_body_factsG s1 I1) as (I1' & _ & _ & _ & _ & G1).
    assert (EW2 : ds_w_size s2 = ds_w_size s1) by (relg_fields R; reflexivity).
    pose proof (fill_window_body_factsG s2 I2) as (I2' & _). rewrite EW2 in I2'.
    destruct (fill_window_body s1 (ds_w_size s1)) as [s1' brk]. destruct (fill_window_body s2 (ds_w_size s1)) as [s2' brk2].
    cbn [fst snd] in *. subst brk2.
    destruct brk; [exists W', C', bnd'; split; [exact HC'|]; split; [exact HW'|]; split; [exact Hb'|exact R1]|].
    relg_fields R1.
    destruct (_ && _); [|exists W', C', bnd'; split; [exact HC'|]; split; [exact HW'|]; split; [exact Hb'|exact R1]].
    assert (Ew1 : ds_w_size s1 = ds_w_size s1') by (unfold gw in G1; injection G1 as G _ _; symmetry; exact G).
    destruct (IH _ _ _ _ _ _ _ _ _ R1 I1' I2' HW' Hb' Ew1) as (W'' & C'' & bnd'' & HC'' & HW'' & Hb'' & R2).
    exists W'', C'', bnd''. split; [intros p Cp; apply HC'', HC', Cp|]. split; [exact HW''|]. split; [exact Hb''|exact R2].
Qed.

Lemma fill_window_high_factsG s : INVG s ->
  let s' := fill_window_high s in
  INVG s' /\ lz5 s' = (ds_strstart s, ds_lookahead s, ds_high_water s', ds_level s, ds_block_start s)
  /\ ds_high_water s <= ds_high_water s' /\ Z.min (ds_strstart s + ds_lookahead s + 258) (ds_window_size s) <= ds_high_water s'
  /\ gw s' = gw s.
Proof.
  intros I. split; [apply INVG_fill_window_high; exact I|].
  pose proof (ig_hw s I) as Hhw. pose proof (ig_sl s I) as Hsl. pose proof (ig_ss s I). pose proof (ig_look s I).
  unfold fill_window_high, lz5, gw. unfold WIN_INIT, MAX_MATCH.
  destruct (Z.ltb_spec (ds_high_water s) (ds_window_size s)) as [L1|L1]; [|dsr; repeat split; try reflexivity; lia].
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [L2|L2]; dsr.
  - destruct (Z.ltb_spec 258 (ds_window_size s - (ds_strstart s + ds_lookahead s))); repeat split; try reflexivity; lia.
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)) as [L3|L3]; dsr;
      [|repeat split; try reflexivity; lia].
    destruct (Z.ltb_spec (ds_window_size s - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s));
      repeat split; try reflexivity; lia.
Qed.

Lemma fill_window_factsG s : INVG s ->
  let s' := fill_window s in
  INVG s' /\ ds_level s' = ds_level s /\ ds_block_start s' - ds_strstart s' = ds_block_start s - ds_strstart s
  /\ ds_high_water s <= ds_high_water s'
  /\ Z.min (ds_strstart s' + ds_lookahead s' + 258) (ds_window_size s) <= ds_high_water s'
  /\ gw s' = gw s.
Proof.
  intros I. unfold fill_window.
  pose proof (fill_window_loop_factsG 263 s (ds_w_size s) I eq_refl) as (I1 & Ehw & Elv & Ebs & G1).
  set (s1 := fill_window_loop 263 s (ds_w_size s)) in *. clearbody s1.
  pose proof (fill_window_high_factsG s1 I1) as (I2 & E5 & Hhw & Hmin & G2).
  apply lz5_eqt in E5. destruct E5 as (Ess2 & Elk2 & _ & Elv2 & Ebs2).
  assert (Ewz : ds_window_size s1 = ds_window_size s) by (unfold gw in G1; injection G1 as _ G _; exact G).
  cbv zeta.
  split; [exact I2|]. rewrite Elv2, Ebs2, Ess2, Elk2, Elv, Ebs, G2, G1. rewrite Ewz in Hmin. repeat split; try reflexivity; lia.
Qed.

Lemma fill_window_relG W C B bnd ms pm s1 s2 :
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> INVG s2 -> (forall i, i < WHI s1 -> W i) -> bnd <= ds_strstart s1 ->
  exists W' C' bnd', (forall p, C p -> C' p) /\ (forall i, i < WHI (fill_window s1) -> W' i)
     /\ bnd' <= ds_strstart (fill_window s1)
     /\ RELG W' C' B bnd' ms pm (fill_window s1) (fill_window s2).
Proof.
  intros R I1 I2 HW Hb. unfold fill_window. relg_fields R.
  pose proof (fill_window_loop_relG 263 _ _ _ _ _ _ _ _ (ds_w_size s1) R I1 I2 HW Hb eq_refl) as (W' & C' & bnd' & HC' & HW' & Hb' & R1).
  pose proof (fill_window_loop_factsG 263 s1 (ds_w_size s1) I1 eq_refl) as (I1' & _).
  assert (EW2 : ds_w_size s2 = ds_w_size s1) by (relg_fields R; reflexivity).
  pose proof (fill_window_loop_factsG 263 s2 (ds_w_size s1) I2 (eq_sym EW2)) as (I2' & _).
  set (s1' := fill_window_loop 263 s1 (ds_w_size s1)) in *. clearbody s1'.
  set (s2' := fill_window_loop 263 s2 (ds_w_size s1)) in *. clearbody s2'.
  pose proof (fill_window_high_relG _ _ _ _ _ _ _ _ R1 I1' I2' HW') as (W'' & HW'' & R2).
  pose proof (fill_window_high_factsG s1' I1') as (_ & E5 & _). apply lz5_eqt in E5. destruct E5 as (Ess & _).
  exists W'', C', bnd'. split; [exact HC'|]. split; [exact HW''|]. split; [rewrite Ess; exact Hb'|exact R2].
Qed.

(** ** 8. longest_match (lm_cmpk_rel / lm_cmp_loop_rel / lmb_out / lmb_st are geometry-free, from Z/DeflateTaintLz) *)

Lemma window_eq_uptoG W C B bnd ms pm s1 s2 lim :
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> (forall i, 0 <= i <= lim -> W i) -> lim < ds_window_size s1 ->
  forall i, 0 <= i <= lim -> arr_get (ds_window s2) i = arr_get (ds_window s1) i.
Proof.
  intros R I1 HW Hl i Hi. symmetry.
  apply (aeq_get _ _ _ _ (rg_win _ _ _ _ _ _ _ _ R)); [rewrite (ig_wl s1 I1); lia|apply HW; lia].
Qed.

Lemma longest_match_body_relG W C B bnd ms pm s1 s2 cur chain best nice limit se1 se :
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> INVG s2 ->
  (forall i, 0 <= i <= ds_strstart s1 + 258 -> W i) -> ds_strstart s1 + 258 < ds_window_size s1 ->
  bnd <= ds_strstart s1 -> 0 <= limit -> cvG C bnd (ds_w_mask s1) cur -> cur <> 0 -> 0 <= best <= 258 ->
  (MIN_MATCH <= best -> ms = true) ->
  let r1 := longest_match_body s1 cur chain best nice limit se1 se in
  let r2 := longest_match_body s2 cur chain best nice limit se1 se in
  lmb_out r1 = lmb_out r2
  /\ exists ms', (ms = true -> ms' = true)
     /\ RELG W C B bnd ms' pm (lmb_st r1) (lmb_st r2)
     /\ ((lmb_st r1 = s1 /\ lmb_st r2 = s2) \/ (lmb_st r1 = set_match_start s1 cur /\ lmb_st r2 = set_match_start s2 cur))
     /\ (let '(best', e1', e', cur', ch', cont) := lmb_out r1 in
         0 <= best' <= 258 /\ (MIN_MATCH <= best' -> ms' = true)
         /\ (cont = true -> cvG C bnd (ds_w_mask s1) cur' /\ cur' <> 0)).
Proof.
  intros R I1 I2 HW Hss Hb Hlim Hcv Hc0 Hbest Hg.
  pose proof (ig_ss s1 I1) as SS0. destruct Hcv as [Rg [->|[Cle [Cwin Cc]]]]; [exfalso; exact (Hc0 eq_refl)|].
  pose proof (window_eq_uptoG _ _ _ _ _ _ _ _ (ds_strstart s1 + 258) R I1 HW Hss) as WE.
  pose proof (land_wmaskG s1 cur I1) as LW.
  assert (EP : arr_get (ds_prev s2) (Z.land cur (ds_w_mask s1)) = arr_get (ds_prev s1) (Z.land cur (ds_w_mask s1))).
  { symmetry. apply (aeq_get _ _ _ _ (rg_prev _ _ _ _ _ _ _ _ R)); [rewrite (ig_pl s1 I1); lia|exact Cc]. }
  pose proof (rg_chain _ _ _ _ _ _ _ _ R) as [CH CP]. destruct (CP _ Cc) as [_ CVn].
  unfold longest_match_body. relg_fields R. unfold MAX_MATCH.
  assert (M2 : ds_w_mask s2 = ds_w_mask s1) by (relg_fields R; reflexivity).
  rewrite !(WE (cur + best)), !(WE (cur + best - 1)), !(WE cur), !(WE (cur + 1)), !(WE (ds_strstart s1)),
    !(WE (ds_strstart s1 + 1)) by lia.
  destruct (lm_cmp_loop_rel (ds_window s1) (ds_window s2) (ds_strstart s1 + 258) WE 33 (ds_strstart s1 + 2) (cur + 2)
              (ds_strstart s1 + 258)
              ltac:(lia) ltac:(lia) ltac:(replace (ds_strstart s1 + 258 - (ds_strstart s1 + 2)) with 256 by lia; reflexivity)
              ltac:(lia) ltac:(lia)) as [EL BL].
  rewrite !EL. set (scan' := lm_cmp_loop 33 (ds_window s1) (ds_strstart s1 + 2) (cur + 2) (ds_strstart s1 + 258)) in *.
  clearbody scan'.
  assert (TAIL : forall ms1 t1 t2 b e1 e,
    RELG W C B bnd ms1 pm t1 t2 -> (ms = true -> ms1 = true) -> ds_prev t1 = ds_prev s1 -> ds_prev t2 = ds_prev s2 ->
    ds_w_mask t1 = ds_w_mask s1 -> ds_w_mask t2 = ds_w_mask s2 ->
    ((t1 = s1 /\ t2 = s2) \/ (t1 = set_match_start s1 cur /\ t2 = set_match_start s2 cur)) ->
    0 <= b <= 258 -> (MIN_MATCH <= b -> ms1 = true) ->
    let r1 := (let cur_match := arr_get (ds_prev t1) (Z.land cur (ds_w_mask t1)) in
               if limit <? cur_match then let chain_length := wrap32 (chain - 1) in
                 if negb (chain_length =? 0) then (t1, b, e1, e, cur_match, chain_length, true)
                 else (t1, b, e1, e, cur_match, chain_length, false)
               else (t1, b, e1, e, cur_match, chain, false)) in
    let r2 := (let cur_match := arr_get (ds_prev t2) (Z.land cur (ds_w_mask t2)) in
               if limit <? cur_match then let chain_length := wrap32 (chain - 1) in
                 if negb (chain_length =? 0) then (t2, b, e1, e, cur_match, chain_length, true)
                 else (t2, b, e1, e, cur_match, chain_length, false)
               else (t2, b, e1, e, cur_match, chain, false)) in
    lmb_out r1 = lmb_out r2 /\ exists ms', (ms = true -> ms' = true) /\ RELG W C B bnd ms' pm (lmb_st r1) (lmb_st r2)
      /\ ((lmb_st r1 = s1 /\ lmb_st r2 = s2) \/ (lmb_st r1 = set_match_start s1 cur /\ lmb_st r2 = set_match_start s2 cur))
      /\ (let '(best', e1', e', cur', ch', cont) := lmb_out r1 in
          0 <= best' <= 258 /\ (MIN_MATCH <= best' -> ms' = true)
          /\ (cont = true -> cvG C bnd (ds_w_mask s1) cur' /\ cur' <> 0))).
  { intros ms1 t1 t2 b e1 e RT Hms P1 P2 W1 W2 HT Hb' Hg'. cbv zeta. rewrite P1, P2, W1, W2, M2, EP.
    set (nx := arr_get (ds_prev s1) (Z.land cur (ds_w_mask s1))) in *.
    destruct (Z.ltb_spec limit nx); [destruct (negb _)|]; cbn [lmb_out lmb_st];
      (split; [reflexivity|]); exists ms1; (split; [exact Hms|]); (split; [exact RT|]); (split; [exact HT|]);
      (split; [exact Hb'|]); (split; [exact Hg'|]); intros X; try discriminate X; split; [exact CVn|lia]. }
  match goal with |- context [if ?c then (s1, best, se1, se, false) else _] => destruct c eqn:Ec end.
  - cbv iota beta. apply (TAIL ms); auto; left; split; reflexivity.
  - destruct (Z.ltb_spec best (258 - (ds_strstart s1 + 258 - scan'))) as [LT|LT].
    + rewrite !(WE (ds_strstart s1 + (258 - (ds_strstart s1 + 258 - scan')) - 1)),
        !(WE (ds_strstart s1 + (258 - (ds_strstart s1 + 258 - scan')))) by lia.
      assert (R' : RELG W C B bnd true pm (set_match_start s1 cur) (set_match_start s2 cur)).
      { eapply relg_flags; [apply relg_set_match_start; [exact R|reflexivity] | dsr; reflexivity
                            | dsr; exact (rg_pm _ _ _ _ _ _ _ _ R) | reflexivity | dsr; exact (rg_g2 _ _ _ _ _ _ _ _ R)
                            | reflexivity]. }
      destruct (Z.leb_spec nice (258 - (ds_strstart s1 + 258 - scan'))); cbv iota beta.
      * cbn [lmb_out lmb_st]. split; [reflexivity|]. exists true. split; [auto|]. split; [exact R'|].
        split; [right; split; reflexivity|].
        split; [lia|]. split; [reflexivity|]. intros X; discriminate X.
      * apply (TAIL true); auto; try reflexivity; try lia.
    + cbv iota beta. apply (TAIL ms); auto; left; split; reflexivity.
Qed.

Lemma longest_match_loop_relG f : forall W C B bnd ms pm s1 s2 cur chain best nice limit se1 se,
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> INVG s2 ->
  (forall i, 0 <= i <= ds_strstart s1 + 258 -> W i) -> ds_strstart s1 + 258 < ds_window_size s1 ->
  bnd <= ds_strstart s1 -> 0 <= limit -> cvG C bnd (ds_w_mask s1) cur -> cur <> 0 -> 0 <= best <= 258 ->
  (MIN_MATCH <= best -> ms = true) ->
  let r1 := longest_match_loop f s1 cur chain best nice limit se1 se in
  let r2 := longest_match_loop f s2 cur chain best nice limit se1 se in
  snd r1 = snd r2
  /\ exists ms', (ms = true -> ms' = true) /\ RELG W C B bnd ms' pm (fst r1) (fst r2)
     /\ INVG (fst r1) /\ INVG (fst r2) /\ lz5 (fst r1) = lz5 s1 /\ clean (fst r1) = clean s1
     /\ 0 <= snd r1 <= 258 /\ (MIN_MATCH <= snd r1 -> ms' = true).
Proof.
  induction f as [|f IH]; intros W C B bnd ms pm s1 s2 cur chain best nice limit se1 se R I1 I2 HW Hss Hb Hlim Hcv Hc0 Hbest Hg;
    cbn [longest_match_loop].
  - cbn [fst snd]. split; [reflexivity|]. exists ms. split; [auto|]. split; [exact R|]. split; [exact I1|]. split; [exact I2|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Hbest|exact Hg].
  - pose proof (longest_match_body_relG _ _ _ _ _ _ _ _ cur chain best nice limit se1 se R I1 I2 HW Hss Hb Hlim Hcv Hc0 Hbest Hg)
      as BR.
    cbv zeta in BR. destruct BR as (Eo & ms' & Hms' & R' & ST & INVS).
    destruct (longest_match_body s1 cur chain best nice limit se1 se) as [[[[[[t1 b1] e11] e1'] c1] ch1] k1].
    destruct (longest_match_body s2 cur chain best nice limit se1 se) as [[[[[[t2 b2] e12] e2'] c2] ch2] k2].
    cbn [lmb_out lmb_st] in *. injection Eo; intros <- <- <- <- <- <-. destruct INVS as (Hb1 & Hg1 & Hk).
    assert (TF : INVG t1 /\ INVG t2 /\ lz5 t1 = lz5 s1 /\ clean t1 = clean s1 /\ ds_strstart t1 = ds_strstart s1
                 /\ ds_window_size t1 = ds_window_size s1 /\ ds_w_mask t1 = ds_w_mask s1).
    { destruct ST as [[-> ->]|[-> ->]]; [split; [exact I1|]; split; [exact I2|]; repeat split; reflexivity|].
      split; [apply INVG_set_match_start; exact I1|]. split; [apply INVG_set_match_start; exact I2|].
      repeat split; reflexivity. }
    destruct TF as (J1 & J2 & L5 & CL & Ess & Ewz & Ewm).
    destruct k1.
    + destruct (Hk eq_refl) as [Hcv' Hc0'].
      destruct (IH W C B bnd ms' pm t1 t2 c1 ch1 b1 nice limit e11 e1' R' J1 J2 ltac:(rewrite Ess; exact HW)
                  ltac:(rewrite Ess, Ewz; exact Hss) ltac:(rewrite Ess; exact Hb) Hlim ltac:(rewrite Ewm; exact Hcv') Hc0' Hb1 Hg1)
        as (Eo2 & ms'' & Hms'' & R'' & K1 & K2 & L5' & CL' & Hb2 & Hg2).
      split; [exact Eo2|]. exists ms''. split; [auto|]. split; [exact R''|]. split; [exact K1|]. split; [exact K2|].
      split; [rewrite L5'; exact L5|]. split; [rewrite CL'; exact CL|]. split; [exact Hb2|exact Hg2].
    + cbn [fst snd]. split; [reflexivity|]. exists ms'. split; [exact Hms'|]. split; [exact R'|]. split; [exact J1|].
      split; [exact J2|]. split; [exact L5|]. split; [exact CL|]. split; [exact Hb1|exact Hg1].
Qed.

Lemma longest_match_relG W C B bnd ms pm s1 s2 cur :
  RELG W C B bnd ms pm s1 s2 -> INVG s1 -> INVG s2 ->
  (forall i, 0 <= i <= ds_strstart s1 + 258 -> W i) -> ds_strstart s1 + 258 < ds_window_size s1 ->
  bnd <= ds_strstart s1 -> cvG C bnd (ds_w_mask s1) cur -> cur <> 0 -> 0 <= ds_prev_length s1 ->
  let r1 := longest_match s1 cur in let r2 := longest_match s2 cur in
  snd r1 = snd r2
  /\ exists ms', (ms = true -> ms' = true) /\ RELG W C B bnd ms' pm (fst r1) (fst r2)
     /\ INVG (fst r1) /\ INVG (fst r2) /\ lz5 (fst r1) = lz5 s1 /\ clean (fst r1) = clean s1
     /\ 0 <= snd r1 <= 258 /\ (MIN_MATCH <= snd r1 -> ms' = true) /\ snd r1 <= ds_lookahead s1.
Proof.
  intros R I1 I2 HW Hss Hb Hcv Hc0 Hpl1.
  pose proof (ig_pvl s1 I1) as PL. pose proof (ig_ss s1 I1). pose proof (ig_look s1 I1).
  assert (Hss1 : 1 <= ds_strstart s1) by (destruct Hcv as [Rg [E|[Cle _]]]; [exfalso; exact (Hc0 E) | lia]).
  pose proof (window_eq_uptoG _ _ _ _ _ _ _ _ (ds_strstart s1 + 258) R I1 HW Hss) as WE.
  unfold longest_match. relg_fields R. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL.
  rewrite !(WE (ds_strstart s1 + ds_prev_length s1 - 1)), !(WE (ds_strstart s1 + ds_prev_length s1)) by lia.
  set (limit := if ds_w_size s1 - (258 + 3 + 1) <? ds_strstart s1 then ds_strstart s1 - (ds_w_size s1 - (258 + 3 + 1)) else 0).
  assert (Hlim : 0 <= limit) by (subst limit; destruct (Z.ltb_spec (ds_w_size s1 - (258 + 3 + 1)) (ds_strstart s1)); lia).
  clearbody limit.
  set (chain := if ds_good_match s1 <=? ds_prev_length s1 then Z.shiftr (ds_max_chain_length s1) 2 else ds_max_chain_length s1).
  clearbody chain.
  set (nice := if ds_lookahead s1 <? ds_nice_match s1 then ds_lookahead s1 else ds_nice_match s1). clearbody nice.
  pose proof (longest_match_loop_relG (Z.to_nat chain) _ _ _ _ _ _ _ _ cur chain (ds_prev_length s1) nice limit
                (arr_get (ds_window s1) (ds_strstart s1 + ds_prev_length s1 - 1))
                (arr_get (ds_window s1) (ds_strstart s1 + ds_prev_length s1))
                R I1 I2 HW Hss Hb Hlim Hcv Hc0 ltac:(lia)
                ltac:(intros Hp; exact (rg_g3 _ _ _ _ _ _ _ _ R (rg_g2 _ _ _ _ _ _ _ _ R Hp)))) as LR.
  cbv zeta in LR. destruct LR as (Eo & ms' & Hms' & R' & J1 & J2 & L5 & CL & Hb' & Hg').
  destruct (longest_match_loop _ s1 _ _ _ _ _ _ _) as [t1 b1]. destruct (longest_match_loop _ s2 _ _ _ _ _ _ _) as [t2 b2].
  cbn [fst snd] in *. subst b2.
  pose proof (lz5_eq _ _ L5) as (_ & Elk & _). relg_fields R'. rewrite Elk.
  destruct (Z.leb_spec b1 (ds_lookahead s1)); cbn [fst snd].
  - split; [reflexivity|]. exists ms'. repeat (split; [assumption|]). lia.
  - split; [reflexivity|]. exists ms'. repeat (split; [assumption|]). split; [lia|].
    split; [intros Hl; apply Hg'; unfold MIN_MATCH; lia|lia].
Qed.
