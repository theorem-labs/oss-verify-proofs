(*              (RDI r3, the LZ0s frame, part c,           ): the loops, and the slow strategy. The huff / rle / fast
   loops keep pm and keep match_length among 0, its value on entry (and, for fast, prev_length). The slow body keeps
   [SI]: match_length and prev_length never 1, a prev_length of a match below the match_length that superseded it, a
   pending match past block_start, block_start <= strstart, the strategy and the level. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateInvKeep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdRdiLz0bU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdCpPrimU ZdCpSlowU.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac ifs := repeat (cbv beta match; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).
Local Ltac setters := cbn [fst snd ds_strstart ds_block_start ds_lookahead ds_strm ds_match_length ds_prev_length
  ds_match_available ds_strategy ds_level set_lookahead set_strstart set_block_start set_match_length set_match_start
  set_ins_h set_match_available set_prev_length set_prev_match set_insert set_sym_next set_matches set_window
  set_high_water set_head set_prev] in *.
Local Ltac pzinj := unfold pz, pm in *;
  repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end.

(** * A loop of bodies that each keep I keeps I *)
Lemma loop_inv : forall (I : deflate_state -> Prop) (body : deflate_state -> Z -> deflate_state * loop_out),
  (forall s f, I s -> I (fst (body s f))) ->
  forall n s f, I s ->
  I (fst ((fix L (fuel : nat) (s : deflate_state) (flush : Z) {struct fuel} : deflate_state * option block_state :=
             match fuel with
             | O => (s, None)
             | S k => let '(s, o) := body s flush in
                      match o with LCont => L k s flush | LBreak => (s, None) | LRet bs => (s, Some bs) end
             end) n s f)).
Proof.
  intros I body B. induction n as [|n IH]; intros s f S0; [exact S0 |].
  pose proof (B s f S0) as B1. destruct (body s f) as [s1 o]. cbn [fst] in B1.
  destruct o as [| | b]; cbv beta match; [exact (IH s1 f B1) | exact B1 | exact B1].
Qed.

(** * huff / rle / fast *)
Definition IB (PM : Z * Z * Z * Z) (ML : Z) (s : deflate_state) : Prop :=
  pm s = PM /\ (ds_match_length s = 0 \/ ds_match_length s = ML).
Definition IF (PM : Z * Z * Z * Z) (ML PL : Z) (s : deflate_state) : Prop :=
  pm s = PM /\ (ds_match_length s = 0 \/ ds_match_length s = ML \/ ds_match_length s = PL).

Lemma IB_body : forall PM ML (body : deflate_state -> Z -> deflate_state * loop_out), (forall s f, JBp s (body s f)) ->
  forall s f, IB PM ML s -> IB PM ML (fst (body s f)).
Proof.
  intros PM ML body B s f (P & M). pose proof (B s f) as H. unfold JBp, JB in H. destruct H as (H1 & H2).
  split; [congruence |]. destruct H2 as [E|E]; [left; exact E | rewrite E; exact M].
Qed.

Lemma IF_body : forall PM ML PL s f, IF PM ML PL s -> ds_prev_length s = PL -> IF PM ML PL (fst (deflate_fast_body s f)).
Proof.
  intros PM ML PL s f (P & M) EPL. pose proof (fast_body_J s f) as H. unfold JFp, JF in H. destruct H as (H1 & H2).
  split; [congruence |]. destruct H2 as [E|[E|E]]; [left; exact E | rewrite E; exact M | right; right; congruence].
Qed.

(** the tail after a loop that ran out: set_insert then deflate_tail, pz kept *)
Lemma pz_end : forall s1 v f, pz (fst (deflate_tail (set_insert s1 v) f)) = pz s1.
Proof. intros s1 v f. rewrite pz_deflate_tail. reflexivity. Qed.

Theorem huff_res : forall s f, IB (pm s) (ds_match_length s) (fst (deflate_huff s f)).
Proof.
  intros s f. unfold deflate_huff.
  pose proof (loop_inv (IB (pm s) (ds_match_length s)) deflate_huff_body (IB_body _ _ _ huff_body_J)
                (lz_fuel s) s f (conj eq_refl (or_intror eq_refl))) as L.
  change (IB (pm s) (ds_match_length s) (fst (deflate_huff_loop (lz_fuel s) s f))) in L.
  destruct (deflate_huff_loop (lz_fuel s) s f) as [s1 r]. cbn [fst] in L.
  destruct r as [b|]; cbv beta match zeta; [exact L |].
  pose proof (pz_end s1 0 f) as E. destruct L as (L1 & L2). unfold IB. pzinj.
  split; [congruence | destruct L2 as [L2|L2]; [left | right]; congruence].
Qed.

Theorem rle_res : forall s f, IB (pm s) (ds_match_length s) (fst (deflate_rle s f)).
Proof.
  intros s f. unfold deflate_rle.
  pose proof (loop_inv (IB (pm s) (ds_match_length s)) deflate_rle_body (IB_body _ _ _ rle_body_J)
                (lz_fuel s) s f (conj eq_refl (or_intror eq_refl))) as L.
  change (IB (pm s) (ds_match_length s) (fst (deflate_rle_loop (lz_fuel s) s f))) in L.
  destruct (deflate_rle_loop (lz_fuel s) s f) as [s1 r]. cbn [fst] in L.
  destruct r as [b|]; cbv beta match zeta; [exact L |].
  pose proof (pz_end s1 0 f) as E. destruct L as (L1 & L2). unfold IB. pzinj.
  split; [congruence | destruct L2 as [L2|L2]; [left | right]; congruence].
Qed.

Theorem fast_res : forall s f,
  IF (pm s) (ds_match_length s) (ds_prev_length s) (fst (deflate_fast s f)).
Proof.
  intros s f. unfold deflate_fast.
  assert (B : forall t g, IF (pm s) (ds_match_length s) (ds_prev_length s) t ->
                IF (pm s) (ds_match_length s) (ds_prev_length s) (fst (deflate_fast_body t g))).
  { intros t g H. apply IF_body; [exact H |]. destruct H as (H & _). unfold pm in H. injection H as _ E _ _. exact E. }
  pose proof (loop_inv (IF (pm s) (ds_match_length s) (ds_prev_length s)) deflate_fast_body B
                (lz_fuel s) s f (conj eq_refl (or_intror (or_introl eq_refl)))) as L.
  change (IF (pm s) (ds_match_length s) (ds_prev_length s) (fst (deflate_fast_loop (lz_fuel s) s f))) in L.
  destruct (deflate_fast_loop (lz_fuel s) s f) as [s1 r]. cbn [fst] in L.
  destruct r as [b|]; cbv beta match zeta; [exact L |].
  pose proof (pz_end s1 (if ds_strstart s1 <? MIN_MATCH - 1 then ds_strstart s1 else MIN_MATCH - 1) f) as E.
  destruct L as (L1 & L2). unfold IF. pzinj.
  split; [congruence | destruct L2 as [L2|[L2|L2]]; [left | right; left | right; right]; congruence].
Qed.
