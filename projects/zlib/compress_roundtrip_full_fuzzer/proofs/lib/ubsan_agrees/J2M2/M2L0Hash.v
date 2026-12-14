(** * J2M2.M2L0Hash — the level-0 hash invariant on the window state ([HVl]), through level 0's window moves
      (pc-inflate,           , J2-M2 level 0)

    [HVl g m l]: some inserted set [Ins] has its chain clause at the view (block_start := strstart, the parked
    slides [m] undone by [unpark], insert := 0) and lies below the parked inserts.  At level 0 it is what
    [DsInv]'s chain clause and [pend_ok] say at [l0_view] ([HV_of_HVl]).  It survives:
    - [HVl_same]: a move of fields the chain does not read (block_start, high_water);
    - [HVl_append]: an append above strstart with a strstart advance, insert growing no faster than strstart;
    - [HVl_slide0]: the first parked slide ([matches] 0 -> 1, repaired by [slide_hash]);
    - [HVl_clear]: any state whose repair clears the hash ([matches] >= 2: a second slide or a supplant).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib
  Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.CresChain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwTally plain_halts.SwChain plain_halts.SwInv plain_halts.SwPend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M3.M3Gen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2M2 Require Import M2L0Session M2L0View.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Definition pend_l (Ins : Z -> Prop) (l : LSt) : Prop :=
  0 <= ls_insert l <= ls_strstart l /\ forall p, Ins p -> p < ls_strstart l - ls_insert l.

Definition l0v_l (g : DeflGeom) (m : Z) (l : LSt) : LSt :=
  setL_insert 0 (unpark g m (setL_blockstart (ls_strstart l) l)).

Definition HVl (g : DeflGeom) (m : Z) (l : LSt) : Prop :=
  exists Ins, ChainCl g Ins (l0v_l g m l) /\ pend_l Ins l.

Lemma HV_of_HVl : forall t, dg_level (d_cfg t) = 0 -> HVl (d_cfg t) (ts_matches (d_ts t)) (d_ls t) ->
  exists Ins, ChainCl (d_cfg t) Ins (d_ls (l0_view t)) /\ pend_ok Ins t.
Proof.
  intros t L0 (Ins & Hc & Hp). exists Ins. rewrite (l0v_ls t L0). split; [exact Hc | exact Hp].
Qed.

Lemma HVl_of_HV : forall t Ins, dg_level (d_cfg t) = 0 ->
  ChainCl (d_cfg t) Ins (d_ls (l0_view t)) -> pend_ok Ins t -> HVl (d_cfg t) (ts_matches (d_ts t)) (d_ls t).
Proof.
  intros t Ins L0 Hc Hp. exists Ins. rewrite (l0v_ls t L0) in Hc. split; [exact Hc | exact Hp].
Qed.

(** ** 1. unpark's head and prev depend only on head and prev *)

Lemma unpark_ph : forall g k l l', ls_prev l' = ls_prev l -> ls_head l' = ls_head l ->
  ls_prev (unpark g k l') = ls_prev (unpark g k l) /\ ls_head (unpark g k l') = ls_head (unpark g k l).
Proof.
  intros g k l l' Ep Eh. unfold unpark, slide_hash, clear_hash. cbv zeta.
  destruct (Z.eqb k 0); [split; assumption|].
  destruct (Z.eqb k 1); cbn [ls_prev ls_head setL_prev setL_head]; rewrite ?Ep, ?Eh; split; reflexivity.
Qed.

Lemma unpark_insh : forall g k l, ls_insh (unpark g k l) = ls_insh l.
Proof.
  intros g k l. unfold unpark, slide_hash, clear_hash. cbv zeta.
  destruct (Z.eqb k 0); [reflexivity|]. destruct (Z.eqb k 1); reflexivity.
Qed.

(** ** 2. Frames *)

Lemma chaincl_same : forall g Ins l l',
  ls_window l' = ls_window l -> ls_prev l' = ls_prev l -> ls_head l' = ls_head l ->
  ls_strstart l' = ls_strstart l -> ls_lookahead l' = ls_lookahead l -> ls_insert l' = ls_insert l ->
  ls_insh l' = ls_insh l -> ChainCl g Ins l -> ChainCl g Ins l'.
Proof.
  intros g Ins l l' E1 E2 E3 E4 E5 E6 E7 [Ci Chi Cins Cs]. constructor.
  - rewrite E1, E2, E3, E4, E5. exact Ci.
  - rewrite E4. exact Chi.
  - rewrite E6. exact Cins.
  - unfold SyncOK in *. rewrite E1, E4, E5, E6, E7. exact Cs.
Qed.

Lemma HVl_same : forall g m l l',
  ls_window l' = ls_window l -> ls_prev l' = ls_prev l -> ls_head l' = ls_head l ->
  ls_strstart l' = ls_strstart l -> ls_lookahead l' = ls_lookahead l -> ls_insert l' = ls_insert l ->
  ls_insh l' = ls_insh l -> HVl g m l -> HVl g m l'.
Proof.
  intros g m l l' E1 E2 E3 E4 E5 E6 E7 (Ins & Hc & Hp1 & Hp2). exists Ins. split.
  - apply (chaincl_same g Ins (l0v_l g m l)); unfold l0v_l.
    + cbn [ls_window setL_insert]. rewrite !unpark_window. cbn [ls_window setL_blockstart]. exact E1.
    + cbn [ls_prev setL_insert].
      exact (proj1 (unpark_ph g m (setL_blockstart (ls_strstart l) l) (setL_blockstart (ls_strstart l') l') E2 E3)).
    + cbn [ls_head setL_insert].
      exact (proj2 (unpark_ph g m (setL_blockstart (ls_strstart l) l) (setL_blockstart (ls_strstart l') l') E2 E3)).
    + cbn [ls_strstart setL_insert]. rewrite !unpark_strstart. cbn [ls_strstart setL_blockstart]. exact E4.
    + cbn [ls_lookahead setL_insert]. rewrite !unpark_lookahead. cbn [ls_lookahead setL_blockstart]. exact E5.
    + reflexivity.
    + cbn [ls_insh setL_insert]. rewrite !unpark_insh. cbn [ls_insh setL_blockstart]. exact E7.
    + exact Hc.
  - split; rewrite ?E4, ?E6; [exact Hp1|]. intros p Hq. specialize (Hp2 p Hq). lia.
Qed.

(** ** 3. An append above strstart *)

Lemma HVl_append : forall g wbits hbits m l l', GeomOk2 g wbits hbits ->
  ls_prev l' = ls_prev l -> ls_head l' = ls_head l -> ls_lookahead l = 0 -> ls_lookahead l' = 0 ->
  ls_strstart l <= ls_strstart l' -> arr_eq_on (ls_window l) (ls_window l') 0 (ls_strstart l) ->
  ls_strstart l - ls_insert l <= ls_strstart l' - ls_insert l' -> 0 <= ls_insert l' <= ls_strstart l' ->
  HVl g m l -> HVl g m l'.
Proof.
  intros g wbits hbits m l l' Hg Ep Eh La La' Hss Hext Hin Hin' (Ins & Hc & Hp1 & Hp2). exists Ins. split.
  - destruct (unpark_ph g m (setL_blockstart (ls_strstart l) l) (setL_blockstart (ls_strstart l') l') Ep Eh)
      as (Ep' & Eh').
    apply (chain_view_ext g wbits hbits Ins (l0v_l g m l) (l0v_l g m l') Hg Hc); unfold l0v_l.
    + cbn [ls_lookahead setL_insert]. rewrite unpark_lookahead. exact La.
    + cbn [ls_lookahead setL_insert]. rewrite unpark_lookahead. exact La'.
    + cbn [ls_prev setL_insert]. exact Ep'.
    + cbn [ls_head setL_insert]. exact Eh'.
    + reflexivity.
    + cbn [ls_strstart setL_insert]. rewrite !unpark_strstart. exact Hss.
    + cbn [ls_window ls_strstart setL_insert]. rewrite !unpark_window, !unpark_strstart. exact Hext.
  - split; [exact Hin'|]. intros p Hq. specialize (Hp2 p Hq). lia.
Qed.

(** ** 4. The first parked slide *)

Lemma slide_hash_set_insert : forall g v l, slide_hash g (setL_insert v l) = setL_insert v (slide_hash g l).
Proof. intros g v l. unfold slide_hash. cbv zeta. destruct l. reflexivity. Qed.

Lemma HVl_slide0 : forall g wbits hbits l l', GeomOk2 g wbits hbits ->
  ls_lookahead l = 0 -> dg_w_size g <= ls_strstart l <= 2 * dg_w_size g ->
  ls_window l' = win_move 0 (dg_w_size g) (ls_strstart l - dg_w_size g) (ls_window l) ->
  ls_prev l' = ls_prev l -> ls_head l' = ls_head l ->
  ls_strstart l' = ls_strstart l - dg_w_size g -> ls_lookahead l' = 0 ->
  ls_insert l' <= ls_insert l -> 0 <= ls_insert l' <= ls_strstart l' ->
  HVl g 0 l -> HVl g 1 l'.
Proof.
  intros g wbits hbits l l' Hg La Hss Hw Ep Eh Es La' Hi Hi' (Ins & Hc & Hp1 & Hp2).
  exists (fun p => 0 <= p /\ Ins (p + dg_w_size g)). split.
  - unfold l0v_l in *. rewrite unpark_0 in Hc. rewrite unpark_1, <- slide_hash_set_insert.
    apply (chain_view_slide0 g wbits hbits Ins (setL_insert 0 (setL_blockstart (ls_strstart l) l))
             (setL_insert 0 (setL_blockstart (ls_strstart l') l')) Hg Hc); cbn [ls_lookahead ls_strstart ls_window
             ls_prev ls_head ls_insert setL_insert setL_blockstart]; first [assumption | reflexivity].
  - split; [exact Hi'|]. intros p (Hp0 & Hq). specialize (Hp2 _ Hq). lia.
Qed.

(** ** 5. A cleared hash *)

Lemma HVl_clear : forall g m l, m <> 0 -> m <> 1 -> ls_lookahead l = 0 -> 0 <= ls_insert l <= ls_strstart l ->
  HVl g m l.
Proof.
  intros g m l H0 H1 La Hi. exists (fun _ => False). split.
  - unfold l0v_l. rewrite unpark_ge2 by assumption. apply chaincl_empty.
    + intros h Hh. cbn [ls_head setL_insert]. exact (clear_head_nil g _ h Hh).
    + reflexivity.
    + cbn [ls_lookahead setL_insert]. unfold clear_hash. cbn [ls_lookahead setL_head setL_blockstart].
      rewrite La. unfold MIN_MATCH. lia.
  - split; [exact Hi | intros p F; destruct F].
Qed.

(** A head already empty (Z_FULL_FLUSH's CLEAR_HASH), at any parked count. *)
Lemma HVl_nil : forall g m l, 0 < dg_w_size g ->
  (forall h, 0 <= h < dg_hash_size g -> ls_head l h = NIL) -> ls_lookahead l = 0 -> 0 <= ls_insert l <= ls_strstart l ->
  HVl g m l.
Proof.
  intros g m l Hw Hn La Hi. exists (fun _ => False). split.
  - unfold l0v_l. apply chaincl_empty.
    + intros h Hh. cbn [ls_head setL_insert]. apply (head_nil_unpark g m _ Hw); [|exact Hh].
      intros h' Hh'. cbn [ls_head setL_blockstart]. exact (Hn h' Hh').
    + reflexivity.
    + cbn [ls_lookahead setL_insert]. rewrite unpark_lookahead. cbn [ls_lookahead setL_blockstart].
      rewrite La. unfold MIN_MATCH. lia.
  - split; [exact Hi | intros p F; destruct F].
Qed.
