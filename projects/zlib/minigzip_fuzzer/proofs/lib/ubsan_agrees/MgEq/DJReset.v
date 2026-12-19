(*        , 2026-11-03 (S6): a copy of gzio's GzEq file of the same name (            's wt/port/gzio/overlay/GzEq,
   Oct 26); below this comment the text is unchanged, except a GzEq import line re-pointed at MgEq where noted. *)
(** * GzEq.DJReset — the kit's taint relation through deflateReset (E0's DEFL_JUNK, part J4; learnings-courier,
    2026-10-21)

    deflateReset keeps the window and the pending buffer as they are (junk stays junk, related where it was related),
    clears the hash heads, re-initialises the trees' counts and resets the scalar fields from the scalar fields.  So
    the taint relation holds again with the same window and buffer relations, no prev positions and bound 0
    ([reset_REL]), and INV holds again ([INV_reset]). *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeI4.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Br_pat Br_qzd Br_qz Br_dpq E_Inst.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintCore.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintInit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* deflateReset                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma aeq_fill (P : Z -> Prop) a b ofs n v : aeq P a b -> aeq P (arr_fill a ofs n v) (arr_fill b ofs n v).
Proof.
  intros [L H]. split; [rewrite !arr_len_fill; exact L|].
  intros i Hi Pi. rewrite arr_len_fill in Hi. rewrite !arr_get_fill. unfold arr_inb. rewrite <- L.
  destruct ((ofs <=? i) && (i <? ofs + Z.max 0 n) && ((0 <=? i) && (i <? arr_len a))); [reflexivity|]. apply H; assumption.
Qed.

Lemma aeq_fill_set (P : Z -> Prop) a b ofs n v k w : aeq P a b -> P k ->
  aeq P (arr_set (arr_fill a ofs n v) k w) (arr_set (arr_fill b ofs n v) k w).
Proof.
  intros A Pk. eapply aeq_mono; [apply aeq_set, aeq_fill, A|]. intros j Hj. left. exact Hj.
Qed.

Lemma aeq_set_fill (P : Z -> Prop) a b ofs n v k w : aeq P a b -> P k ->
  aeq P (arr_fill (arr_set a k w) ofs n v) (arr_fill (arr_set b k w) ofs n v).
Proof.
  intros A Pk. apply aeq_fill. eapply aeq_mono; [apply aeq_set, A|]. intros j Hj. left. exact Hj.
Qed.

(** deflateReset's state, from a state that passes deflateStateCheck *)
Local Ltac reset_open Hc :=
  unfold deflateReset, deflateResetKeep; rewrite Hc; cbv beta iota zeta;
  replace (Z.eqb Z_OK Z_OK) with true by reflexivity; cbv beta iota; cbn [fst];
  unfold lm_init, tr_init, init_block, set_Freq, clear_hash; cbv zeta.

(** lm_init reads the level through its setters; name it so both states' tuples are the same term *)
Local Ltac lvl_norm x :=
  repeat match goal with |- context [configuration_table (ds_level ?t)] =>
    lazymatch t with x => fail | _ => replace (ds_level t) with (ds_level x) by reflexivity end end.

Local Ltac cfg_destruct :=
  match goal with |- context [match ?e with pair _ _ => _ end] => destruct e as [[[g l] n] c] end.

Lemma INV_reset x : INV x -> deflateStateCheck x = false -> INV (fst (deflateReset x)).
Proof.
  intros I Hc. reset_open Hc. lvl_norm x. cfg_destruct. dsr.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end; dsr).
  all: destruct I; constructor; dsr; repeat first [rewrite arr_len_fill | rewrite arr_len_set]; try assumption; unfold MIN_MATCH; try lia.
Qed.

Lemma reset_REL W C B bnd ms pm x1 x2 :
  REL W C B bnd ms pm x1 x2 -> INV x1 -> deflateStateCheck x1 = false ->
  REL W (fun _ => False) B 0 ms pm (fst (deflateReset x1)) (fst (deflateReset x2)).
Proof.
  intros R I1 Hc. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC.
  assert (Hc2 : deflateStateCheck x2 = false)
    by (rewrite <- (clean_eq_fieldT deflateStateCheck _ _ EC ltac:(intros; reflexivity)); exact Hc).
  pose proof (iv_hsize x1 I1) as HS. pose proof (iv_hl x1 I1) as HL.
  destruct R as [RC RW RH RP RCH RB RL RD RBL RMS RPM RG1 RG2 RG3].
  pose proof RP as [LP _].
  unfold deflateReset, deflateResetKeep. rewrite Hc, Hc2. cbv beta iota zeta.
  replace (Z.eqb Z_OK Z_OK) with true by reflexivity. cbv beta iota. cbn [fst].
  unfold lm_init, tr_init, init_block, set_Freq, clear_hash. cbv zeta.
  (* the wrap tests first: with them gone, both level reads reduce to the level field *)
  dsr. eqc_goal EC.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end; dsr; eqc_goal EC).
  all: match goal with |- context [match ?e with pair _ _ => _ end] => destruct e as [[[g l] n] c] eqn:E1 end.
  all: cbv beta iota.
  all: try match goal with |- context [match ?e with pair _ _ => _ end] => destruct e as [[[g' l'] n'] c'] eqn:E2 end.
  all: cbv beta iota.
  all: try (assert (Eq : (g, l, n, c) = (g', l', n', c'))
              by (rewrite <- E1, <- E2; first [reflexivity | f_equal; apply (clean_eq_fieldT ds_level _ _ EC); intros; reflexivity
                                             | f_equal; apply (clean_eq_fieldT ds_level _ _ (eq_sym EC)); intros; reflexivity]);
            injection Eq as <- <- <- <-).
  all: dsr; eqc_goal EC.
  all: constructor; dsr;
    [ unfold clean; dsr; eqc_goal EC; reflexivity
    | exact RW
    | apply aeq_set_fill; [exact RH|exact I]
    | split; [exact LP | intros i _ []]
    | unfold chain; split; [|intros p []]; intros h Hh; dsr;
      rewrite (cleared_get (ds_head x1) (ds_hash_size x1) h) by lia; unfold cv; split; [lia|left; reflexivity]
    | exact RB
    | apply aeq_fill_set; [exact RL|unfold END_BLOCK, L_CODES; lia]
    | apply aeq_fill; exact RD
    | apply aeq_fill; exact RBL
    | exact RMS
    | exact RPM
    | unfold MIN_MATCH; intros; lia
    | unfold MIN_MATCH; intros; lia
    | exact RG3 ].
Qed.
