(*         (S6.4 part 2, pieces (a) and (b),           ,          ): DEQ_DEFLATE on the compressor path, for a stream
   with no header record (gzhead = 0, no mid-header state), with efl's HWL (so an lz strategy at a level <> 0).
   -             's deflate_core_g_null: there deflate_gm is deflate_m (efl's model);
   - efl's deflate_m_rel (DeflateDeqApi; DREL /\ HWL in, DREL /\ HWL out) relates the two calls;
   - DEQs' other conjuncts on the first twin come from efl's exit invariant (DeflInvMain.deflate_DI) and HWL's HWI;
   - HZ: (a) level <> 0: vacuous, deflate keeps the level (ZdLvKeepU); (b) level 0: DREL relates no hash chains there,
     so HZ is carried by HZK: the call keeps prev and head (or clears head under FULL_FLUSH), and the position HZ reads,
     strstart + matches * w_size, never moves back while matches < 2 (deflate_stored's slides count themselves in
     matches; its copies move strstart up, by at most the input count, which stays >= 0).
   Holds under every closing option (17b, 17x + D2, 17x + 17c: HWL is back under all three); the premise DOK carries
   dinvR, whose coverage conjunct is discharged where the RDI is cut. The HUFFMAN_ONLY / RLE strategies (no efl twin)
   are piece (c) (                             ).
   r16 rider (          , on             's env28 text): DEQs' GZE conjunct from efl's di_live (deq_gze_live). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateGz DeflateInvKeep DeflateInv
  RefDeflateRel DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqApi DeflInvMain DeflateDeqHarness.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeflGzU ZdLvKeepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHzKeepU ZdHzFrontU ZdDeqEarlyU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateHdr5.
Local Open Scope Z_scope.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.

(** the projection lemmas piece (b) needs (DeflateSetters' full dsf database is 4,225 rules) *)
Create HintDb hzdb discriminated.
#[local] Hint Rewrite prev_set_strstart head_set_strstart w_size_set_strstart hash_size_set_strstart level_set_strstart strstart_set_strstart : hzdb.
#[local] Hint Rewrite matches_set_strstart strm_set_strstart prev_set_window head_set_window w_size_set_window hash_size_set_window : hzdb.
#[local] Hint Rewrite level_set_window strstart_set_window matches_set_window strm_set_window prev_set_matches head_set_matches : hzdb.
#[local] Hint Rewrite w_size_set_matches hash_size_set_matches level_set_matches strstart_set_matches matches_set_matches strm_set_matches : hzdb.
#[local] Hint Rewrite prev_set_insert head_set_insert w_size_set_insert hash_size_set_insert level_set_insert strstart_set_insert : hzdb.
#[local] Hint Rewrite matches_set_insert strm_set_insert prev_set_block_start head_set_block_start w_size_set_block_start hash_size_set_block_start : hzdb.
#[local] Hint Rewrite level_set_block_start strstart_set_block_start matches_set_block_start strm_set_block_start prev_set_high_water head_set_high_water : hzdb.
#[local] Hint Rewrite w_size_set_high_water hash_size_set_high_water level_set_high_water strstart_set_high_water matches_set_high_water strm_set_high_water : hzdb.
#[local] Hint Rewrite prev_set_strm head_set_strm w_size_set_strm hash_size_set_strm level_set_strm strstart_set_strm : hzdb.
#[local] Hint Rewrite matches_set_strm strm_set_strm prev_set_pending_buf head_set_pending_buf w_size_set_pending_buf hash_size_set_pending_buf : hzdb.
#[local] Hint Rewrite level_set_pending_buf strstart_set_pending_buf matches_set_pending_buf strm_set_pending_buf prev_set_pending head_set_pending : hzdb.
#[local] Hint Rewrite w_size_set_pending hash_size_set_pending level_set_pending strstart_set_pending matches_set_pending strm_set_pending : hzdb.
#[local] Hint Rewrite prev_set_head head_set_head w_size_set_head hash_size_set_head level_set_head strstart_set_head : hzdb.
#[local] Hint Rewrite matches_set_head strm_set_head : hzdb.
(*                   (zlib 1.4, the slid landing): clear_hash ends `set_slid .. 0`; DeflateSetters has no rules for
   the new setter, so the eight projections this piece reads are stated here *)
Lemma prev_set_slid : forall s v, ds_prev (set_slid s v) = ds_prev s. Proof. reflexivity. Qed.
Lemma head_set_slid : forall s v, ds_head (set_slid s v) = ds_head s. Proof. reflexivity. Qed.
Lemma w_size_set_slid : forall s v, ds_w_size (set_slid s v) = ds_w_size s. Proof. reflexivity. Qed.
Lemma hash_size_set_slid : forall s v, ds_hash_size (set_slid s v) = ds_hash_size s. Proof. reflexivity. Qed.
Lemma level_set_slid : forall s v, ds_level (set_slid s v) = ds_level s. Proof. reflexivity. Qed.
Lemma strstart_set_slid : forall s v, ds_strstart (set_slid s v) = ds_strstart s. Proof. reflexivity. Qed.
Lemma matches_set_slid : forall s v, ds_matches (set_slid s v) = ds_matches s. Proof. reflexivity. Qed.
Lemma strm_set_slid : forall s v, ds_strm (set_slid s v) = ds_strm s. Proof. reflexivity. Qed.
#[local] Hint Rewrite prev_set_slid head_set_slid w_size_set_slid hash_size_set_slid level_set_slid strstart_set_slid
  matches_set_slid strm_set_slid : hzdb.

Lemma strm_proj : forall s st, ds_gzhead (set_strm s st) = ds_gzhead s /\ ds_status (set_strm s st) = ds_status s
  /\ ds_level (set_strm s st) = ds_level s.
Proof. intros [] st; repeat split; reflexivity. Qed.

Lemma zin_proj : forall s,
  ds_pending (zin s) = ds_pending s /\ ds_pending_out (zin s) = ds_pending_out s /\ ds_block_start (zin s) = ds_block_start s
  /\ ds_strstart (zin s) = ds_strstart s /\ ds_lookahead (zin s) = ds_lookahead s /\ ds_window (zin s) = ds_window s
  /\ ds_prev (zin s) = ds_prev s /\ ds_head (zin s) = ds_head s /\ ds_w_size (zin s) = ds_w_size s
  /\ ds_hash_size (zin s) = ds_hash_size s.
Proof. intros []; repeat split; reflexivity. Qed.

(** with no header record and no mid-header state, the driver's deflate() is efl's *)
Lemma deflate_gm_m : forall gzh s zc f, ds_gzhead s = 0 ->
  ds_status s <> EXTRA_STATE -> ds_status s <> NAME_STATE -> ds_status s <> COMMENT_STATE -> ds_status s <> HCRC_STATE ->
  deflate_gm gzh s zc f = deflate_m s zc f.
Proof.
  intros gzh s zc f G N1 N2 N3 N4. unfold deflate_gm, deflate_m.
  pose proof (strm_proj s (cstrm_of_call zc)) as (Pg & Ps & _).
  rewrite (deflate_core_g_null gzh (set_strm s (cstrm_of_call zc)) f) by (rewrite ?Pg, ?Ps; assumption).
  reflexivity.
Qed.

Lemma deflate_m_fst : forall s zc f, fst (deflate_m s zc f) = fst (deflate_core (set_strm s (cstrm_of_call zc)) f).
Proof. intros s zc f. unfold deflate_m. destruct (deflate_core _ f); reflexivity. Qed.

(** r16 rider (GZE in DEQs): efl's dinv keeps a state off the header statuses (di_live), so DEQs' GZE conjunct is
    vacuous for the result of efl's deflate (no header record here) *)
Lemma deq_gze_live : forall rm hb fz t1 t2, dinvR rm hb fz (zin t1) -> deq_gze t1 t2.
Proof.
  intros rm hb fz t1 t2 I. pose proof (di_live _ _ _ _ I) as (Q1 & Q2 & Q3 & _).
  assert (Es : ds_status (zin t1) = ds_status t1) by (destruct t1; reflexivity).
  rewrite Es in Q1, Q2, Q3. unfold deq_gze, EXTRA_STATE, NAME_STATE, COMMENT_STATE. intros [X | [X | X]]; contradiction.
Qed.

(** S6.4 part 2, piece (a): zlib 1.4 (                 , the HZ restatement): `deq_deflate_null` (a level <> 0) and
    `deq_deflate_null0` (level 0, below) proved DEQs of the results; DEQs' second conjunct is the pair
    ZdHzNewU.HZ14 now, which is kept by ZdPhDeflU's row, and ZdPhDeflU stands on this text. Both theorems live in
    DU/Zd/ZdDeqDeflate3U (same names, same statements). What is left here is what they stood on, and the 1.3.1
    level-0 argument for the OLD pair (HZK, HZ_step), which ZdHzDefl0U / ZdHzDefl0bU read. *)

(* ===================================================================== *)
(** ** Piece (b): level 0. DREL relates no hash chains there, so HZ needs its own argument: a call at level 0 keeps
    prev / head (or clears head), and the position HZ reads, strstart + matches * w_size, does not move back while the
    slide count is below 2 *)
(* ===================================================================== *)

Definition hzpos (s : deflate_state) : Z := ds_strstart s + ds_matches s * ds_w_size s.

Definition HZK (s t : deflate_state) : Prop :=
  ds_prev t = ds_prev s /\ ds_w_size t = ds_w_size s /\ ds_hash_size t = ds_hash_size s /\ ds_level t = ds_level s
  /\ arr_len (ds_head t) = arr_len (ds_head s)
  /\ ((ds_head t = ds_head s /\ ds_matches s <= ds_matches t /\ hzpos s <= hzpos t)
      \/ (forall h, 0 <= h < ds_hash_size t -> arr_get (ds_head t) h = 0)
      \/ 2 <= ds_matches t).

Lemma HZK_refl : forall s, HZK s s.
Proof. intros s. unfold HZK. repeat split; try reflexivity. left. repeat split; lia. Qed.

Lemma HZK_trans : forall s t u, HZK s t -> HZK t u -> HZK s u.
Proof.
  intros s t u (P1 & W1 & H1 & L1 & N1 & K1) (P2 & W2 & H2 & L2 & N2 & K2). unfold HZK.
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  destruct K2 as [(Hd2 & M2 & Q2) | [C2 | M2]]; [| right; left; exact C2 | right; right; exact M2].
  destruct K1 as [(Hd1 & M1 & Q1) | [C1 | M1]].
  - left. split; [congruence|]. split; [lia|]. unfold hzpos in *. rewrite W2 in Q2. lia.
  - right; left. intros h Hh. rewrite Hd2. apply C1. lia.
  - right; right. lia.
Qed.

Lemma HZK_bk : forall s t, ZdHzKeepU.hzk t = ZdHzKeepU.hzk s -> HZK s t.
Proof.
  intros s t E. unfold ZdHzKeepU.hzk in E. injection E as Ep Eh Ew Ehs El Es Em.
  unfold HZK, hzpos. rewrite Ep, Ew, Ehs, El, Eh, Es, Em. repeat split; try reflexivity. left. repeat split; lia.
Qed.

(** deflate_stored's window bookkeeping: a slide lowers strstart by w_size and counts itself in matches (below 2);
    a whole-window copy saturates matches; a copy moves strstart up *)
(*           (G09 speed,     ): the closing chain of HZK_slide_step / HZK_slide, one sentence per goal (2.11 s u as one
   `;` sentence over the four goals at load 114) *)
Local Ltac hzk_fin := unfold HZK, hzpos; autorewrite with hzdb; repeat split; try reflexivity;
  first [ left; repeat split; lia | right; right; lia ].
(*           (G09 speed,     ): HZK reads no window, so the slide's arr_blit value (which copies the state four more
   times in each copy) is generalized before autorewrite walks the zeta-copied chain (1.88 s u at load 131) *)
Local Ltac win_gen :=
  repeat match goal with |- context [set_window _ ?v] =>
    lazymatch v with ?f _ _ _ => generalize v; let w := fresh "w" in intros w end end.

Lemma HZK_slide_step : forall s, HZK s
  (let s := set_strstart s (ds_strstart s - ds_w_size s) in
   let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)) in
   let s := if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s in
   if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s).
Proof.
  intros s. cbv zeta. win_gen. autorewrite with hzdb.
  destruct (Z.ltb_spec (ds_matches s) 2) as [M | M].
  - match goal with |- context [if ?c then _ else _] => destruct c end.
    + hzk_fin.
    + hzk_fin.
  - match goal with |- context [if ?c then _ else _] => destruct c end.
    + hzk_fin.
    + hzk_fin.
Qed.

(*           (G09 speed,     ): deflate_stored_used's last two steps (the high-water update, the block start) keep
   HZK; HZK_used takes them off by these two lemmas before any zeta, where `cbv zeta` first copied the whole chain
   4 x 2 times (destruct 2.26 s u at load 114) *)
Lemma HZK_hw_step : forall s x, HZK s x ->
  HZK s (if ds_high_water x <? ds_strstart x then set_high_water x (ds_strstart x) else x).
Proof.
  intros s x K. destruct (ds_high_water x <? ds_strstart x); [| exact K].
  apply (HZK_trans _ _ _ K). unfold HZK, hzpos. autorewrite with hzdb.
  repeat split; try reflexivity. left. repeat split; lia.
Qed.

Lemma HZK_bs_step : forall s x v, HZK s x -> HZK s (set_block_start x v).
Proof.
  intros s x v K. apply (HZK_trans _ _ _ K). unfold HZK, hzpos. autorewrite with hzdb.
  repeat split; try reflexivity. left. repeat split; lia.
Qed.

Lemma HZK_used : forall s used, HZK s (deflate_stored_used s used).
Proof.
  intros s used. unfold deflate_stored_used.
  refine (HZK_hw_step s _ _).
  pose proof (wrap32_range (used - cs_avail_in (ds_strm s))) as WR.
  set (u := wrap32 (used - cs_avail_in (ds_strm s))) in *. clearbody u.
  destruct (u =? 0); cbv beta iota delta [negb]; [apply HZK_refl | refine (HZK_bs_step s _ _ _)].
  cbv zeta. destruct (ds_w_size s <=? u).
  - (* the whole window from the input: matches saturates *)
    (*           (G09 speed,     ): hzdb's eight projections through its setters by reduction (6.8 s u as autorewrite
       over the zeta-copied chain); every occurrence is under a projection after `unfold HZK` *)
    unfold HZK. cbn [ds_prev ds_head ds_w_size ds_hash_size ds_level ds_strstart ds_matches ds_strm
                     set_strstart set_window set_matches set_insert set_block_start set_high_water set_strm
                     set_pending_buf set_pending set_head set_slid].
    autorewrite with hzdb; repeat split; try reflexivity; right; right; lia.
  - set (s1 := if ds_window_size s - ds_strstart s <=? u then _ else s).
    assert (K1 : HZK s s1).
    { subst s1. destruct (ds_window_size s - ds_strstart s <=? u); [apply HZK_slide_step | apply HZK_refl]. }
    clearbody s1. apply (HZK_trans _ _ _ K1).
    unfold HZK, hzpos.
    (*           (G09 speed,     ): the projections by reduction, as above (3.1 s u as autorewrite) *)
    cbn [ds_prev ds_head ds_w_size ds_hash_size ds_level ds_strstart ds_matches ds_strm
         set_strstart set_window set_matches set_insert set_block_start set_high_water set_strm
         set_pending_buf set_pending set_head set_slid];
      repeat split; try reflexivity; left; repeat split; lia.
Qed.

Lemma HZK_slide : forall s have, HZK s (fst (deflate_stored_slide s have)).
Proof.
  intros s have. unfold deflate_stored_slide. cbv zeta. cbn [fst]. win_gen. autorewrite with hzdb.
  destruct (Z.ltb_spec (ds_matches s) 2) as [M | M].
  - match goal with |- context [if ?c then _ else _] => destruct c end.
    + hzk_fin.
    + hzk_fin.
  - match goal with |- context [if ?c then _ else _] => destruct c end.
    + hzk_fin.
    + hzk_fin.
Qed.

(** the input count stays nonnegative: read_buf reads at most what is there; the other strm writes are the output's *)
Definition ain (s : deflate_state) : Z := cs_avail_in (ds_strm s).

Local Ltac ifs :=
  repeat match goal with
  | |- context [if ?b then _ else _] => lazymatch b with true => fail | false => fail | _ => destruct b end
  end.

Lemma ain_read_buf : forall s dst size, 0 <= ain s -> 0 <= ain (fst (read_buf s dst size)).
Proof.
  intros s dst size A. unfold ain in *. unfold read_buf. cbv zeta.
  destruct (Z.ltb_spec size (cs_avail_in (ds_strm s))) as [E | E]; ifs; cbn [fst]; try exact A;
    destruct dst; cbn; ifs; cbn; lia.
Qed.

Lemma ain_flush_pending : forall s, ain (flush_pending s) = ain s.
Proof.
  intros s. unfold ain. rewrite <- (kp_strm _ _ (kp_bi_flush s)).
  unfold flush_pending, tr_flush_bits. cbv zeta. ifs; reflexivity.
Qed.

(** one step on a goal [0 <= ain X] (DeflInvBk's bkgoD1 style: a let-bound value is generalized, never copied) *)
Local Ltac aingo1 :=
  lazymatch goal with
  | |- 0 <= ain (let x := ?t in @?E x) =>
      first [ is_var t; change (0 <= ain (E t)); cbv beta
            | lazymatch type of t with
              | cstrm => change (0 <= ain (E t)); cbv beta
              | deflate_state => let H := fresh "Ha" in assert (H : 0 <= ain t);
                                   [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- 0 <= ain (fst (fst (let x := ?t in @?E x))) =>
      first [ is_var t; change (0 <= ain (fst (fst (E t)))); cbv beta
            | lazymatch type of t with
              | cstrm => change (0 <= ain (fst (fst (E t)))); cbv beta
              | deflate_state => let H := fresh "Ha" in assert (H : 0 <= ain t);
                                   [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- 0 <= ain (fst (fst (?a, ?b, ?c))) => change (0 <= ain a)
  | |- 0 <= ain (fst (fst (if ?c then _ else _))) => destruct c
  | |- 0 <= ain (if ?c then _ else _) => destruct c
  | |- 0 <= ain (fst (fst (match (if ?c then _ else _) with pair _ _ => _ end))) => destruct c
  | |- 0 <= ain (fst (fst (match (let _ := _ in _) with pair _ _ => _ end))) => cbv zeta
  | |- 0 <= ain (fst (fst (match (?a, ?b) with pair _ _ => _ end))) => cbv beta iota
  | |- 0 <= ain (match read_buf ?a ?d ?n with pair _ _ => _ end) =>
      let H := fresh "Ha" in let Hr := fresh "Hr" in let y := fresh "y" in let m := fresh "m" in
      assert (H : 0 <= ain a);
      [ | pose proof (ain_read_buf a d n H) as Hr; destruct (read_buf a d n) as [y m]; cbn [fst] in Hr; cbv beta iota ]
  | |- 0 <= ain (fst (read_buf ?a ?d ?n)) => apply ain_read_buf
  | |- 0 <= ain (flush_pending ?a) => rewrite ain_flush_pending
  | |- 0 <= ain (tr_stored_block ?a ?b ?c ?d) => unfold ain; rewrite (kp_strm _ _ (kp_tr_stored_block a b c d)); fold (ain a)
  | |- 0 <= ain (set_strm ?a _) => change (0 <= ain a)
  | |- 0 <= ain (set_pending_buf ?a _) => change (0 <= ain a)
  | |- 0 <= ain (set_block_start ?a _) => change (0 <= ain a)
  | |- 0 <= ain ?y => is_var y; assumption
  end.

Lemma ain_body : forall s flush mb, 0 <= ain s -> 0 <= ain (fst (fst (deflate_stored_body s flush mb))).
Proof. intros s flush mb A. cbv beta delta [deflate_stored_body]. repeat aingo1. Qed.

Lemma ain_loop : forall fuel s flush mb, 0 <= ain s -> 0 <= ain (fst (deflate_stored_loop fuel s flush mb)).
Proof.
  induction fuel as [|fuel IH]; intros s flush mb A; [exact A|]. cbn [deflate_stored_loop].
  pose proof (ain_body s flush mb A) as X. destruct (deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in X.
  destruct broke; [exact X|]. destruct (last =? 0); [apply IH|]; exact X.
Qed.

Lemma ain_used : forall s used, ain (deflate_stored_used s used) = ain s.
Proof.
  (*           (G09 speed,     ): each leaf is `cs_avail_in (ds_strm <setter chain>) = cs_avail_in (ds_strm s)`; the
     setters are mkDS records, so conversion reaches ds_strm s lazily, never touching the zeta-copied values that
     autorewrite walked (27.7 s u) *)
  intros s used. unfold ain, deflate_stored_used. cbv zeta.
  (* the window values never reach ds_strm: abstract them, so the case split below works on small terms *)
  repeat match goal with |- context [set_window _ ?v] =>
    lazymatch v with ?f _ _ _ => generalize v; let w := fresh "w" in intros w end end.
  ifs; reflexivity.
Qed.

(** deflate_stored_mid: an optional slide, a copy of the input into the window (strstart moves up), then the fin *)
Lemma HZK_mid : forall s flush, 0 <= ain s -> HZK s (fst (deflate_stored_mid s flush)).
Proof.
  intros s flush A. unfold deflate_stored_mid. cbv zeta.
  pose proof (wrap32_range (ds_window_size s - ds_strstart s)) as WR.
  set (h0 := wrap32 (ds_window_size s - ds_strstart s)) in *. clearbody h0.
  match goal with |- context [match ?p with pair _ _ => _ end] => destruct p as [s1 h1] eqn:E1 end.
  assert (K1 : HZK s s1 /\ ain s1 = ain s /\ 0 <= h1).
  { revert E1. destruct (_ && _); intros E1.
    - pose proof (HZK_slide s h0) as K. unfold deflate_stored_slide in E1. cbv zeta in E1.
      revert K. unfold deflate_stored_slide. cbv zeta. rewrite E1. cbn [fst]. intros K. injection E1 as <- <-.
      split; [exact K|]. split; [unfold ain; autorewrite with hzdb; ifs; autorewrite with hzdb; reflexivity|].
      apply (proj1 (wrap32_range _)).
    - injection E1 as <- <-. split; [apply HZK_refl | split; [reflexivity | exact (proj1 WR)]]. }
  destruct K1 as (K1 & A1 & H1).
  set (h2 := if cs_avail_in (ds_strm s1) <? h1 then cs_avail_in (ds_strm s1) else h1).
  assert (H2 : 0 <= h2) by (unfold h2, ain in *; destruct (Z.ltb_spec (cs_avail_in (ds_strm s1)) h1); lia).
  clearbody h2.
  set (s2 := if negb (h2 =? 0) then _ else s1).
  assert (K2 : HZK s1 s2).
  { unfold s2. destruct (negb (h2 =? 0)); [| apply HZK_refl].
    pose proof (ZdHzKeepU.hzk_read_buf s1 (RB_window (ds_strstart s1)) h2) as B.
    destruct (read_buf s1 (RB_window (ds_strstart s1)) h2) as [r n]. cbn [fst] in B.
    apply (HZK_trans _ r); [apply HZK_bk; exact B|].
    unfold HZK, hzpos. autorewrite with hzdb. repeat split; try reflexivity. left. repeat split; lia. }
  clearbody s2. apply (HZK_trans _ _ _ K1). apply (HZK_trans _ _ _ K2).
  apply HZK_bk. exact (ZdHzKeepU.hzk_deflate_stored_fin s2 flush).
Qed.

Lemma HZK_stored : forall s flush, 0 <= ain s -> HZK s (fst (deflate_stored s flush)).
Proof.
  intros s flush A. unfold deflate_stored. cbv zeta.
  match goal with |- context [deflate_stored_loop ?n s flush ?mb] =>
    pose proof (ZdHzKeepU.hzk_deflate_stored_loop n s flush mb) as B; pose proof (ain_loop n s flush mb A) as AL;
    destruct (deflate_stored_loop n s flush mb) as [s1 last] end.
  cbn [fst] in B, AL.
  pose proof (HZK_trans _ _ _ (HZK_bk _ _ B) (HZK_used s1 (cs_avail_in (ds_strm s)))) as K.
  pose proof (ain_used s1 (cs_avail_in (ds_strm s))) as AU.
  set (s2 := deflate_stored_used s1 (cs_avail_in (ds_strm s))) in *. clearbody s2.
  ifs; cbn [fst]; try exact K.
  apply (HZK_trans _ _ _ K). apply HZK_mid. rewrite AU. exact AL.
Qed.

(** a step that keeps every field HZ reads (the front and the tail: ZdHzFrontU) *)
Lemma HZK_hp : forall s t, ZdHzFrontU.hproj t = ZdHzFrontU.hproj s -> HZK s t.
Proof.
  intros s t E. unfold ZdHzFrontU.hproj in E. injection E as Ep Eh Ew Ehs El Es Em Ea.
  unfold HZK, hzpos. rewrite Ep, Ew, Ehs, El, Eh, Es, Em. repeat split; try reflexivity. left. repeat split; lia.
Qed.

(** FULL_FLUSH's CLEAR_HASH: the head is all zero below hash_size afterwards, whatever strstart then does *)
Lemma HZK_cleared : forall s t, arr_len (ds_head s) = ds_hash_size s -> ZdHzKeepU.hzk t = ZdHzKeepU.hzk s ->
  forall u, ZdHzKeepU.hzk u = ZdHzKeepU.hzk (clear_hash t) \/
            (exists v, ZdHzKeepU.hzk u = ZdHzKeepU.hzk v /\
                       v = set_insert (set_block_start (set_strstart (clear_hash t) 0) 0) 0) ->
  HZK s u.
Proof.
  intros s t HL Bt u Hu.
  unfold ZdHzKeepU.hzk in Bt. injection Bt as Tp Th Tw Ths Tl Ts Tm.
  assert (Fu : ds_prev u = ds_prev t /\ ds_head u = ds_head (clear_hash t) /\ ds_w_size u = ds_w_size t
               /\ ds_hash_size u = ds_hash_size t /\ ds_level u = ds_level t).
  { unfold clear_hash in Hu |- *. cbv zeta in Hu |- *.
    destruct Hu as [B | (v & B & ->)]; unfold ZdHzKeepU.hzk in B; injection B as Bp Bh Bw Bhs Bl Bs Bm;
      autorewrite with hzdb in *; repeat split; assumption. }
  destruct Fu as (Up & Uh & Uw & Uhs & Ul).
  unfold HZK. rewrite Up, Uw, Uhs, Ul, Tp, Tw, Ths, Tl. repeat split; try reflexivity.
  - rewrite Uh. unfold clear_hash. cbv zeta. autorewrite with hzdb. rewrite arr_len_fill, arr_len_set, Th. reflexivity.
  - right; left. intros h Hh. rewrite Uh. unfold clear_hash. cbv zeta. autorewrite with hzdb.
    apply clear_cells; [rewrite Th, Ths; exact HL | lia].
Qed.

(** a syntactic reflexivity: never a conversion over the big model functions *)
Local Ltac synrefl := match goal with |- ?x = ?x => reflexivity end.

Lemma hzk_slf : forall s v, ZdHzKeepU.hzk (set_last_flush s v) = ZdHzKeepU.hzk s. Proof. reflexivity. Qed.
Lemma hzk_sst : forall s v, ZdHzKeepU.hzk (set_status s v) = ZdHzKeepU.hzk s. Proof. reflexivity. Qed.

(** blocks_body at level 0: deflate_stored, then the block-done bookkeeping *)
Lemma HZK_blocks0 : forall s f, ds_level s = 0 -> 0 <= ain s -> arr_len (ds_head s) = ds_hash_size s ->
  HZK s (fst (RefDeflateHdr5.blocks_body s f)).
Proof.
  intros s f L0 A HL. unfold RefDeflateHdr5.blocks_body, run_compress_func.
  rewrite (proj2 (Z.eqb_eq (ds_level s) 0) L0). cbv beta iota.
  pose proof (HZK_stored s f A) as K.
  destruct (deflate_stored s f) as [s1 bs]. cbn [fst] in K.
  assert (HL1 : arr_len (ds_head s1) = ds_hash_size s1)
    by (destruct K as (_ & _ & Hhs & _ & Hlen & _); rewrite Hlen, Hhs; exact HL).
  apply (HZK_trans _ _ _ K). clear K. cbv zeta.
  destruct bs; cbn [block_state_eqb orb]; ifs; cbn [fst];
    first [ match goal with |- HZK ?a ?a => apply HZK_refl end
          | apply (HZK_cleared s1 (tr_stored_block s1 None 0 0) HL1 (ZdHzKeepU.hzk_tr_stored_block s1 None 0 0));
            first [ left; rewrite ?hzk_slf, ?hzk_sst, ZdHzKeepU.hzk_flush_pending; synrefl
                  | right;
                    exists (set_insert (set_block_start (set_strstart (clear_hash (tr_stored_block s1 None 0 0)) 0) 0) 0);
                    split; [rewrite ?hzk_slf, ?hzk_sst, ZdHzKeepU.hzk_flush_pending; synrefl | synrefl] ]
          | apply HZK_bk; rewrite ?hzk_slf, ?hzk_sst, ?ZdHzKeepU.hzk_flush_pending, ?ZdHzKeepU.hzk_tr_align,
              ?ZdHzKeepU.hzk_tr_stored_block; synrefl ].
Qed.

(** the whole call at level 0: front (kept), blocks_body, tail (kept) *)
Lemma HZK_core0 : forall gzh s f, ds_level s = 0 -> 0 <= ain s -> arr_len (ds_head s) = ds_hash_size s ->
  HZK s (fst (deflate_core_g gzh s f)).
Proof.
  intros gzh s f L0 A HL. rewrite ZdDeqEarlyU.deflate_core_g_front.
  pose proof (ZdHzFrontU.hzf_front gzh s f) as F.
  destruct (ZdDeqEarlyU.front_spec_g gzh s f) as [a rc | a | a]; cbn [ZdHzFrontU.hz_fo_st] in F.
  - cbn [fst]. apply HZK_hp. exact F.
  - assert (Fa : ds_level a = 0 /\ 0 <= ain a /\ arr_len (ds_head a) = ds_hash_size a).
    { unfold ZdHzFrontU.hproj in F. injection F as Fp Fh Fw Fhs Fl Fs Fm Fa.
      unfold ain. rewrite Fl, Fa, Fh, Fhs. split; [exact L0 | split; [exact A | exact HL]]. }
    destruct Fa as (La & Aa & Ha).
    apply (HZK_trans _ a); [apply HZK_hp; exact F|].
    pose proof (HZK_blocks0 a f La Aa Ha) as KB.
    destruct (RefDeflateHdr5.blocks_body a f) as [s2 [rc|]]; cbn [fst] in KB |- *; [exact KB|].
    apply (HZK_trans _ _ _ KB). apply HZK_hp. exact (ZdHzFrontU.hzf_tail s2 f).
  - apply (HZK_trans _ a); [apply HZK_hp; exact F|]. apply HZK_hp. exact (ZdHzFrontU.hzf_tail a f).
Qed.

(** HZ after a level-0 call, from HZ before it: the chains kept (or the head cleared) and the position not moved back *)
Lemma HZ_step : forall s1 s2 t1 t2, HZ s1 s2 -> 0 <= ds_matches s1 -> HZK s1 t1 -> ds_prev t2 = ds_prev s2 -> HZ t1 t2.
Proof.
  intros s1 s2 t1 t2 HZ0 M0 (P1 & W1 & Hs1 & L1 & N1 & K1) P2. unfold HZ in *. intros Lt Mt.
  destruct K1 as [(Hd & Mm & Q) | [C | M2]]; [| | lia].
  - destruct (HZ0 ltac:(congruence) ltac:(lia)) as [Ins [HC PA]]. exists Ins. unfold hzpos in Q.
    rewrite W1 in Q. rewrite P1, W1, Hs1, Hd, P2. split.
    + apply (hc_inv_str_le Ins _ _ _ _ _ _ HC). exact Q.
    + apply (ZdDeqBaseU.prev_agree_mono Ins _ _ _ _ _ PA). exact Q.
  - exists (fun _ => False). split.
    + apply hc_inv_empty. exact C.
    + intros p F. contradiction.
Qed.

(** S6.4 part 2, piece (b), level 0: `deq_deflate_null0` lives in DU/Zd/ZdDeqDeflate3U (the note at piece (a)) *)
