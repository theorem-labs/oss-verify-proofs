(*         (Part D unit E, cell E17,           ): DEQ_deflateSetDictionary, part 4 of 5: deflateSetDictionary_m cut
   into named pieces (sd_pre: the adler and wrap stores; sd_cut: a dictionary of w_size or more, the clear when wrap is
   0; sd_load: the dictionary as input; sd_fin1 / sd_fin2: the last setters), the equations (sdm_eq, sd_mainp_eq, both
   by conversion), and each piece over the twin relation. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqBits
  DeflateDeqLz2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqDictU1 ZdDeqDictU2 ZdDeqDictU3.
Import ListNotations.
Local Open Scope Z_scope.

(*                (    speed fix): dcoreq through one scalar setter, on destructed records (the injected equations are
   between variables, so subst closes them; in place of congruence over the 45 components of dcoreq) *)
Lemma dx4_dcoreq_set_prev_length : forall s1 s2 v, dcoreq s2 = dcoreq s1 -> dcoreq (set_prev_length s2 v) = dcoreq (set_prev_length s1 v).
Proof.
  intros [] [] v C. unfold dcoreq, set_prev_length in *. dproj_cbn. dproj_cbn_in C.
  injection C; intros.
  subst.
  reflexivity.
Qed.
Lemma dx4_dcoreq_set_match_length : forall s1 s2 v, dcoreq s2 = dcoreq s1 -> dcoreq (set_match_length s2 v) = dcoreq (set_match_length s1 v).
Proof.
  intros [] [] v C. unfold dcoreq, set_match_length in *. dproj_cbn. dproj_cbn_in C.
  injection C; intros.
  subst.
  reflexivity.
Qed.

(** ** DRELx through the remaining setters *)
Lemma DRELx_set_prev_length_small : forall s1 s2 v, DRELx s1 s2 -> v < MIN_MATCH ->
  DRELx (set_prev_length s1 v) (set_prev_length s2 v).
Proof.
  intros s1 s2 v (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB) Hv.
  unfold DRELx. split; [exact (dx4_dcoreq_set_prev_length s1 s2 v C) |].
  cbv beta delta [set_prev_length]. dproj_cbn.
  refine (conj _ (conj _ (conj L (conj HD (conj W (conj PB (conj SB (conj FL (conj FD FB))))))))).
  - intros [A | A]; [apply MS; left; exact A | lia].
  - intros A. lia.
Qed.

Lemma DRELx_set_match_length_small : forall s1 s2 v, DRELx s1 s2 -> v < MIN_MATCH ->
  DRELx (set_match_length s1 v) (set_match_length s2 v).
Proof.
  intros s1 s2 v (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB) Hv.
  unfold DRELx. split; [exact (dx4_dcoreq_set_match_length s1 s2 v C) |].
  cbv beta delta [set_match_length]. dproj_cbn.
  refine (conj _ (conj PM (conj L (conj HD (conj W (conj PB (conj SB (conj FL (conj FD FB))))))))).
  intros [A | A]; [lia | apply MS; right; exact A].
Qed.

(*                           (               ,            speed fix; statements unchanged): the 15 Nov proof of
   DRELx_clear_hash unfolded clear_hash's let and three nested 67-field setters at once (cbv zeta delta), which cost 106 s
   at Qed and 12.9 GiB. Now: clear_hash as one head store and the slid store (dx4_clear_hash_eq, by conversion), DRELx through
   set_slid (ZdDeqDictU2.DRELx_frame) and through a head store that keeps the length and agrees below hash_size. *)
Lemma dx4_clear_hash_eq : forall s, clear_hash s =
  set_slid (set_head s (arr_fill (arr_set (ds_head s) (ds_hash_size s - 1) NIL) 0 (ds_hash_size s - 1) 0)) 0.
Proof. intros s. reflexivity. Qed.

Lemma dx4_DRELx_set_slid : forall s1 s2 v, DRELx s1 s2 -> DRELx (set_slid s1 v) (set_slid s2 v).
Proof.
  intros s1 s2 v DX. apply (DRELx_frame s1 s2); [exact DX| exact (proj1 DX)| reflexivity| reflexivity| reflexivity].
Qed.

Lemma dx4_DRELx_set_head_agree : forall s1 s2 h1 h2, DRELx s1 s2 -> arr_len h2 = arr_len h1 -> agree 0 (ds_hash_size s1) h1 h2 ->
  DRELx (set_head s1 h1) (set_head s2 h2).
Proof.
  intros s1 s2 h1 h2 (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB) Lh A.
  destruct L as (Lw & Lp & Lhh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp).
  exact (conj C (conj MS (conj PM (conj (conj Lw (conj Lp (conj Lh (conj Lb (conj Llf (conj Lld (conj Ldf (conj Ldd (conj Lbf
    (conj Lbd (conj Lbc (conj Lhp Ldp)))))))))))) (conj A (conj W (conj PB (conj SB (conj FL (conj FD FB)))))))))).
Qed.

Lemma DRELx_clear_hash : forall s1 s2, DRELx s1 s2 -> arr_len (ds_head s1) = ds_hash_size s1 ->
  DRELx (clear_hash s1) (clear_hash s2) /\ (forall h, 0 <= h < ds_hash_size s1 -> arr_get (ds_head (clear_hash s1)) h = 0).
Proof.
  intros s1 s2 DX Lh.
  pose proof (proj1 DX) as C0. unfold dcoreq in C0.
  assert (Hs : ds_hash_size s2 = ds_hash_size s1) by (injection C0; intros; congruence). clear C0.
  assert (Lh2 : arr_len (ds_head s2) = ds_hash_size s1)
    by (destruct DX as (_ & _ & _ & (_ & _ & L & _) & _); lia).
  pose proof DX as (_ & _ & _ & (_ & _ & Lhh & _) & _).
  rewrite !dx4_clear_hash_eq. rewrite Hs.
  assert (Z1 : forall h, 0 <= h < ds_hash_size s1 ->
                 arr_get (arr_fill (arr_set (ds_head s1) (ds_hash_size s1 - 1) NIL) 0 (ds_hash_size s1 - 1) 0) h = 0)
    by (intros h Hh; apply clear_cells; assumption).
  split; [| exact Z1].
  apply dx4_DRELx_set_slid. apply dx4_DRELx_set_head_agree; [exact DX| |].
  - rewrite !arr_len_fill2, !arr_len_set2. exact Lhh.
  - intros i Hi. rewrite (clear_cells _ _ i Lh2 Hi), (clear_cells _ _ i Lh Hi). reflexivity.
Qed.

(** ** the dictionary's bytes *)
Lemma arr_of_list_cells : forall l, (forall x, In x l -> 0 <= x < 256) ->
  forall i, 0 <= i < arr_len (arr_of_list l) -> 0 <= arr_get (arr_of_list l) i < 256.
Proof.
  intros l B i Hi. rewrite arr_len_of_list in Hi. unfold arr_of_list, parr_of_list.
  rewrite (arr_get_upd _ _ _ _ 0).
  destruct ((0 <=? i) && (i <? 0 + zlength l) && arr_inb (arr_make (zlength l) 0) i).
  - apply B. apply nth_In. unfold zlength in Hi. lia.
  - rewrite arr_get_make. lia.
Qed.

Lemma In_zskipn : forall (l : list Z) k x, In x (zskipn k l) -> In x l.
Proof.
  intros l k x H. unfold zskipn in H. revert l H. induction (Z.to_nat k) as [| n IH]; intros l H; [exact H|].
  destruct l as [| a l]; [exact H|]. cbn in H. right. exact (IH l H).
Qed.

(** ** the static single-state facts (SDI without the stream) *)
Record SDS (ws hs : Z) (s : deflate_state) : Prop := MkSDS {
  ss_hcf : HCF ws hs s;
  ss_ws : 512 <= ws <= 32768;
  ss_wsz : ds_window_size s = 2 * ws;
  ss_wl : arr_len (ds_window s) = 2 * ws;
  ss_ss : 0 <= ds_strstart s;
  ss_la : 0 <= ds_lookahead s;
  ss_sl : ds_strstart s + ds_lookahead s <= 2 * ws;
  ss_ins : 0 <= ds_insert s <= ds_strstart s;
  ss_hw : 0 <= ds_high_water s <= 2 * ws;
  ss_dc : dcells s }.

Definition sdkS (s : deflate_state) :=
  (ds_w_size s, ds_w_mask s, ds_prev s, ds_hash_size s, ds_hash_mask s, ds_head s, ds_window_size s, ds_window s,
   ds_strstart s, ds_lookahead s, ds_insert s, ds_high_water s).

Lemma SDS_by : forall ws hs s t, SDS ws hs s -> sdkS t = sdkS s -> SDS ws hs t.
Proof.
  intros ws hs s t [[A1 A2 A3 A4 A5 A6 A7 A8] B1 B2 B3 B4 B5 B6 B7 B8 B9] E.
  unfold sdkS in E. injection E as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12.
  unfold dcells in B9. constructor; [constructor| ..]; unfold dcells;
    rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12; assumption.
Qed.

Lemma SDS_of_SDI : forall ws hs s, SDI ws hs s -> SDS ws hs s.
Proof. intros ws hs s [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13]. constructor; assumption. Qed.

(** ** deflateSetDictionary_m, cut into named pieces *)
Definition sd_cut (s : deflate_state) (wrap : Z) (dictionary : list Z) : deflate_state * list Z :=
  if Z.leb (ds_w_size s) (zlength dictionary) then
    let s := if Z.eqb wrap 0 then
               let s := clear_hash s in
               let s := set_strstart s 0 in
               let s := set_block_start s 0 in
               set_insert s 0
             else s in
    (s, zskipn (zlength dictionary - ds_w_size s) dictionary)
  else (s, dictionary).

Definition sd_load (s : deflate_state) (dict : list Z) : deflate_state :=
  set_strm s (cset_avail_in (cset_next_in (cset_input (ds_strm s) (arr_of_list dict)) 0) (zlength dict)).

Definition sd_fin1 (s : deflate_state) : deflate_state :=
  let s := set_strstart s (ds_strstart s + ds_lookahead s) in
  let s := set_block_start s (ds_strstart s) in
  let s := set_insert s (ds_lookahead s) in
  let s := set_lookahead s 0 in
  let s := set_prev_length s (MIN_MATCH - 1) in
  let s := set_match_length s (MIN_MATCH - 1) in
  set_match_available s 0.

Definition sd_fin2 (s : deflate_state) (saved : cstrm) (wrap : Z) : deflate_state :=
  let st := ds_strm s in
  let st := cset_input (cset_next_in (cset_avail_in st (cs_avail_in saved)) (cs_next_in saved)) (cs_input saved) in
  set_wrap (set_strm s st) wrap.

Definition sd_pre (s : deflate_state) (wrap : Z) (dictionary : list Z) : deflate_state :=
  let s := if Z.eqb wrap 1 then set_strm s (cset_adler (ds_strm s) (adler32_upd (cs_adler (ds_strm s)) dictionary)) else s in
  set_wrap s 0.

Definition sd_mainp (s : deflate_state) (wrap : Z) (dictionary : list Z) : deflate_state * ZRet :=
  let '(s, dict) := sd_cut (sd_pre s wrap dictionary) wrap dictionary in
  let saved := ds_strm s in
  let s := sd_fin2 (sd_fin1 (setdict_outer (Z.to_nat (zlength dict + 2)) (fill_window (sd_load s dict)))) saved wrap in
  (s, zret_of_cs (ds_strm s) Z_OK).

Lemma sdm_eq : forall s zc dictionary, deflateSetDictionary_m s zc dictionary =
  let cs := cstrm_of_call zc in
  let s := set_strm s cs in
  if deflateStateCheck s then (s, zret_of_cs cs Z_STREAM_ERROR)
  else
    let wrap := ds_wrap s in
    if (wrap =? 2) || ((wrap =? 1) && negb (ds_status s =? INIT_STATE)) || negb (ds_lookahead s =? 0)
    then (s, zret_of_cs cs Z_STREAM_ERROR)
    else sd_mainp s wrap dictionary.
Proof.
  (*                (    speed fix): unfold the pieces first, so the final check is syntactic *)
  intros s zc dictionary. unfold deflateSetDictionary_m, sd_mainp, sd_cut, sd_pre, sd_fin1, sd_fin2, sd_load. reflexivity.
Qed.

(** the main part's result through the cut *)
Lemma sd_mainp_eq : forall s wrap dictionary,
  sd_mainp s wrap dictionary =
  (sd_fin2 (sd_fin1 (setdict_outer (Z.to_nat (zlength (snd (sd_cut (sd_pre s wrap dictionary) wrap dictionary)) + 2))
            (fill_window (sd_load (fst (sd_cut (sd_pre s wrap dictionary) wrap dictionary))
                                  (snd (sd_cut (sd_pre s wrap dictionary) wrap dictionary))))))
           (ds_strm (fst (sd_cut (sd_pre s wrap dictionary) wrap dictionary))) wrap,
   zret_of_cs (ds_strm (sd_fin2 (sd_fin1 (setdict_outer (Z.to_nat (zlength (snd (sd_cut (sd_pre s wrap dictionary) wrap dictionary)) + 2))
            (fill_window (sd_load (fst (sd_cut (sd_pre s wrap dictionary) wrap dictionary))
                                  (snd (sd_cut (sd_pre s wrap dictionary) wrap dictionary))))))
           (ds_strm (fst (sd_cut (sd_pre s wrap dictionary) wrap dictionary))) wrap)) Z_OK).
Proof. intros s wrap dictionary. unfold sd_mainp. destruct (sd_cut _ _ _). reflexivity. Qed.

(** the frame the row's last facts read *)
Definition sdg (s : deflate_state) := (ds_level s, ds_matches s, ds_w_size s, ds_hash_size s, ds_pending s, ds_pending_out s).

Lemma sdg_of_sdf : forall s t, sdf t = sdf s -> sdg t = sdg s.
Proof. intros s t E. unfold sdf in E. injection E; intros. unfold sdg. congruence. Qed.

Lemma DRELx_eqs2 : forall s1 s2, DRELx s1 s2 ->
  ds_wrap s2 = ds_wrap s1 /\ ds_status s2 = ds_status s1 /\ ds_level s2 = ds_level s1 /\ ds_matches s2 = ds_matches s1.
Proof. intros s1 s2 DX. pose proof (proj1 DX) as C. unfold dcoreq in C. injection C; intros. repeat split; congruence. Qed.

(** ** the pieces on twins *)
Lemma sd_pre_rel : forall (Q : Prop) B ws hs s1 s2 wrap d,
  DRELx s1 s2 -> (Q -> HCB B s1 s2) -> SDS ws hs s1 ->
  let p1 := sd_pre s1 wrap d in let p2 := sd_pre s2 wrap d in
  DRELx p1 p2 /\ (Q -> HCB B p1 p2) /\ SDS ws hs p1 /\ sdg p1 = sdg s1
  /\ ds_lookahead p1 = ds_lookahead s1 /\ ds_strstart p1 = ds_strstart s1 /\ ds_high_water p1 = ds_high_water s1.
Proof.
  intros Q B ws hs s1 s2 wrap d DX HC SD p1 p2. subst p1 p2. unfold sd_pre. cbv zeta.
  destruct (DRELx_eqs _ _ DX) as (_ & _ & _ & _ & Q5 & _). rewrite Q5.
  destruct (wrap =? 1).
  - refine (conj _ (conj HC (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
    + apply DRELx_set_wrap, DRELx_set_strm. exact DX.
    + apply (SDS_by ws hs s1); [exact SD | reflexivity].
  - refine (conj _ (conj HC (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
    + apply DRELx_set_wrap. exact DX.
    + apply (SDS_by ws hs s1); [exact SD | reflexivity].
Qed.

Lemma sd_cut_rel : forall (Q : Prop) B ws hs s1 s2 wrap d,
  DRELx s1 s2 -> (Q -> HCB B s1 s2) -> SDS ws hs s1 -> ds_lookahead s1 = 0 -> ds_strstart s1 <= ds_high_water s1 ->
  let c1 := sd_cut s1 wrap d in let c2 := sd_cut s2 wrap d in
  snd c2 = snd c1 /\ DRELx (fst c1) (fst c2) /\ (Q -> HCB B (fst c1) (fst c2)) /\ SDS ws hs (fst c1)
  /\ sdg (fst c1) = sdg s1 /\ ds_lookahead (fst c1) = 0 /\ ds_strstart (fst c1) <= ds_high_water (fst c1)
  /\ (forall x, In x (snd c1) -> In x d).
Proof.
  intros Q B ws hs s1 s2 wrap d DX HC SD L0 SH c1 c2. subst c1 c2. unfold sd_cut.
  destruct (DRELx_eqs _ _ DX) as (_ & _ & _ & Q4 & _). rewrite Q4.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9]. pose proof HF as [Hws Hpow Hwm Hpl Hhs Hhsr Hhm Hhl].
  destruct (ds_w_size s1 <=? zlength d); cbn [fst snd].
  - destruct (wrap =? 0); cbv zeta.
    + destruct (DRELx_clear_hash s1 s2 DX ltac:(lia)) as (DXc & Zc).
      cbv beta zeta delta [clear_hash]. pj. rewrite Q4.
      cbv beta zeta delta [clear_hash] in DXc, Zc. pj_in DXc. pj_in Zc.
      refine (conj eq_refl (conj _ (conj _ (conj _ (conj eq_refl (conj L0 (conj _ (In_zskipn _ _)))))))).
      * apply DRELx_set_insert, DRELx_set_block_start, DRELx_set_strstart. exact DXc.
      * intros _. exists (fun _ => False). pj. split; [| intros p []].
        apply hc_inv_empty. intros h Hh. exact (Zc h Hh).
      * constructor; pj; try lia.
        -- apply (HCF_by ws hs s1); [exact HF | ..]; pj; rewrite ?arr_len_fill2, ?arr_len_set2; reflexivity.
        -- destruct B9 as (DW & DP & DH). unfold dcells. pj. split; [exact DW | split; [exact DP |]].
           intros i Hi. rewrite (Zc i Hi). lia.
      * pj. lia.
    + rewrite Q4. refine (conj eq_refl (conj DX (conj HC (conj SD (conj eq_refl (conj L0 (conj SH (In_zskipn _ _)))))))).
  - exact (conj eq_refl (conj DX (conj HC (conj SD (conj eq_refl (conj L0 (conj SH (fun x H => H)))))))).
Qed.

Lemma sd_load_rel : forall (Q : Prop) B ws hs s1 s2 d,
  DRELx s1 s2 -> (Q -> HCB B s1 s2) -> SDS ws hs s1 -> ds_lookahead s1 = 0 -> ds_strstart s1 <= ds_high_water s1 ->
  (forall x, In x d -> 0 <= x < 256) ->
  DRELx (sd_load s1 d) (sd_load s2 d) /\ (Q -> HCB B (sd_load s1 d) (sd_load s2 d)) /\ WAG (sd_load s1 d) (sd_load s2 d)
  /\ SDI ws hs (sd_load s1 d) /\ sdg (sd_load s1 d) = sdg s1.
Proof.
  intros Q B ws hs s1 s2 d DX HC SD L0 SH DB.
  destruct (DRELx_eqs _ _ DX) as (_ & _ & _ & _ & Q5 & _). unfold sd_load. rewrite Q5.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9].
  refine (conj _ (conj HC (conj _ (conj _ eq_refl)))).
  - apply DRELx_set_strm. exact DX.
  - unfold WAG. pj. rewrite L0. replace (Z.max (ds_high_water s1) (ds_strstart s1 + 0)) with (ds_high_water s1) by lia.
    destruct DX as (_ & _ & _ & _ & _ & W & _). exact W.
  - constructor; pj; cbn [cs_input cs_next_in cs_avail_in cset_input cset_next_in cset_avail_in]; try assumption; try lia;
      try (rewrite arr_len_of_list; unfold zlength; lia); try exact (arr_of_list_cells d DB); try exact B9;
      try (unfold zlength; lia).
    apply (HCF_by ws hs s1); [exact HF | ..]; reflexivity.
Qed.

Lemma sd_fin1_rel : forall (Q : Prop) B ws hs t1 t2,
  DRELx t1 t2 -> (Q -> HCB B t1 t2) -> SDI ws hs t1 -> ds_strstart t1 + ds_lookahead t1 <= ds_high_water t1 -> 0 <= B ->
  let u1 := sd_fin1 t1 in let u2 := sd_fin1 t2 in
  DRELx u1 u2 /\ (Q -> HCB B u1 u2) /\ ds_strstart u1 <= ds_high_water u1 /\ ds_block_start u1 <= ds_strstart u1
  /\ ds_lookahead u1 = 0 /\ dcells u1 /\ sdg u1 = sdg t1.
Proof.
  intros Q B ws hs t1 t2 DX HC SD SH B0 u1 u2. subst u1 u2. unfold sd_fin1. cbv zeta. pj.
  destruct (DRELx_eqs _ _ DX) as (_ & Q2 & Q3 & _). rewrite Q2, Q3.
  pose proof (sd_la _ _ _ SD) as LA.
  refine (conj _ (conj _ (conj _ (conj _ (conj eq_refl (conj (sd_dc _ _ _ SD) eq_refl)))))); [| | lia | lia].
  - apply DRELx_set_matchav. apply DRELx_set_match_length_small; [| unfold MIN_MATCH; lia].
    apply DRELx_set_prev_length_small; [| unfold MIN_MATCH; lia].
    apply DRELx_set_lookahead, DRELx_set_insert, DRELx_set_block_start, DRELx_set_strstart. exact DX.
  - intros q. destruct (HC q) as (Ins & HCi & PA). exists Ins. pj. split.
    + apply (hc_inv_str_le _ _ _ _ _ _ _ HCi). lia.
    + apply (prev_agree_mono _ _ _ _ _ _ PA). lia.
Qed.
