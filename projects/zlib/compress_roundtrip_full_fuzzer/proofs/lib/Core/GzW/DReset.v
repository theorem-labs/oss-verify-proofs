(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 f71927096b159afc730c4fbd7bfaa1af *)
                                                  
(** * GzW.DReset: deflateResetKeep and deflateReset at any wrap on gzio_fuzzer's image
(* reloc_lits: moved to the unpatched link (inv3) *)

    Submission 5's [P.Z_dreset.deflateResetKeep_spec] and [P.Zg_dresetG.deflateResetG_spec] (compress_fuzzer's
    link) take [0 <= ds_wrap s <= 1].  The code is the same on gzio's link (port/reloc/gzio: RELOC, +0x24f0), and
    these are their proofs with the other wraps added:
    - a negative wrap (deflate(Z_FINISH) leaves -wrap) is negated first ([rk_wrap]);
    - at wrap 2 the status is GZIP_STATE (57) and strm->adler = crc32(0, Z_NULL, 0) ([GzW.Crc32Null]).
    [deflateReset_eq_any] is the model's deflateReset at any wrap.  The two files they need beyond the gzio kit
    (submission 5's P/Z_dinit_kit, P/Zg_cfgtab) sit on the compress harness layer; the few lemmas used are
    restated here, the configuration table at gzio's address. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  Core.P.Z_dview Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_adler32 Core.P.F_memset Core.P.Z_tr_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzW.Crc32Null.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

(* ------------------------------------------------------------------------- *)
(* The model at any wrap                                                     *)
(* ------------------------------------------------------------------------- *)

(** deflateResetKeep's first move on the wrap: a negative one (left by deflate(Z_FINISH)) is negated *)
Definition rk_wrap (s : deflate_state) : deflate_state := if ds_wrap s <? 0 then set_wrap s (- ds_wrap s) else s.

Lemma rk_wrap_range : forall s, - 2 <= ds_wrap s <= 2 -> 0 <= ds_wrap (rk_wrap s) <= 2.
Proof. intros s H. unfold rk_wrap. destruct (Z.ltb_spec (ds_wrap s) 0); dsred; lia. Qed.

Lemma deflateReset_eq_any : forall s, deflateStateCheck s = false ->
  deflateReset s = (LM (tr_init (RK0 (rk_wrap s))), Z_OK).
Proof.
  intros s Hc. unfold rk_wrap. cbv beta zeta delta [deflateReset deflateResetKeep RK0]. rewrite Hc.
  destruct (Z.ltb_spec (ds_wrap s) 0) as [Hw|Hw].
  - replace (ds_wrap (set_pending_out (set_pending (set_strm s (cset_data_type (cset_msg (cset_total_out (cset_total_in (ds_strm s) 0) 0) MSG_NULL) Z_UNKNOWN)) 0) 0) <? 0)
      with true by (symmetry; apply Z.ltb_lt; destruct s; cbn; exact Hw).
    cbv beta iota. change (Z_OK =? 0) with true. cbv beta iota. rewrite lm_init_LM. destruct s. reflexivity.
  - replace (ds_wrap (set_pending_out (set_pending (set_strm s (cset_data_type (cset_msg (cset_total_out (cset_total_in (ds_strm s) 0) 0) MSG_NULL) Z_UNKNOWN)) 0) 0) <? 0)
      with false by (symmetry; apply Z.ltb_ge; destruct s; cbn; exact Hw).
    cbv beta iota. change (Z_OK =? 0) with true. cbv beta iota. rewrite lm_init_LM. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* Cell lemmas (submission 5's P/Z_dinit_kit, P/Zh_kit)                       *)
(* ------------------------------------------------------------------------- *)




Lemma u16s_zero_seq : forall (f : Z -> Z) n s, (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = 0) ->
  u16s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = repeat b0 (2 * n).
Proof.
  intros f n. induction n as [|n IH]; intros s Hf; [reflexivity|].
  cbn [seq map u16s]. rewrite Hf by lia. rewrite (IH (S s)) by (intros i Hi; apply Hf; lia).
  replace (2 * S n)%nat with (2 + 2 * n)%nat by lia. rewrite repeat_app. reflexivity.
Qed.

Local Transparent zseq.
Lemma av16_zero : forall (a : arr) n, 0 <= n -> (forall i, 0 <= i < n -> arr_get a i = 0) ->
  u16s (av16 a n) = repeat b0 (Z.to_nat (2 * n)).
Proof.
  intros a n Hn Hf. unfold av16, zseq. rewrite (u16s_zero_seq (arr_get a) (Z.to_nat n) 0) by (intros i Hi; apply Hf; lia).
  f_equal. lia.
Qed.




(** a running stream's representation is a reset's input representation (dsBi leaves the descriptor pointers
    free) *)

(* ------------------------------------------------------------------------- *)
(* The configuration table at gzio's address (submission 5's P/Zg_cfgtab)     *)
(* ------------------------------------------------------------------------- *)

Definition Z_CFG_TABLEG : Z := 0x2d550.

(** deflate_stored / deflate_fast / deflate_slow on gzio's link *)
Definition cfg_faddr (lv : Z) : Z := if lv =? 0 then 0x1a7e4 else if lv <=? 3 then 0x1b98c else 0x1c014.



(* ------------------------------------------------------------------------- *)
(* deflateResetKeep (       )                                                 *)
(* ------------------------------------------------------------------------- *)

Definition Z_DRESETKEEP : Z := 0x1933c.
Definition Z_DRESET : Z := 0x18e94.
Definition Z_DRESET_STACK : Z := 64.

(* [comment removed for export] *)
Lemma state_check_cases : forall d, deflateStateCheck d = false ->
  let st := ds_status d in st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.
Proof.
  intros d H. unfold deflateStateCheck in H. apply negb_false_iff in H. cbv zeta.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat (apply orb_true_iff in H; destruct H as [H|H]); apply Z.eqb_eq in H; lia.
Qed.

(** the z_stream's public part (submission 5's P/Zlib_iface.zs_pub) *)
Definition zs_pub (next_in avail_in total_in next_out avail_out total_out : Z) (pad1 pad2 : list byte) : list cell :=
  [C8 (wz next_in); C4 (wz avail_in); CB 4 pad1; C8 (wz total_in); C8 (wz next_out); C4 (wz avail_out); CB 4 pad2; C8 (wz total_out)].

Definition zs_raw (As ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 msg; C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq; C4 dt; CB 4 p3; C8 adl; C8 resv].

(** strm->adler after the reset: crc32's initial value at wrap 2, adler32's otherwise *)
Definition rk_adler (s : deflate_state) : Z := if ds_wrap (rk_wrap s) =? 2 then 0 else 1.


(** the wrap tests the reset's model makes ([W =? 2]), decided by the branch's hypotheses *)
Ltac rk_norm :=
  repeat match goal with |- context [?x =? 2] =>
    first [ replace (x =? 2) with true by (symmetry; apply Z.eqb_eq; lia)
          | replace (x =? 2) with false by (symmetry; apply Z.eqb_neq; lia) ] end;
  unfold INIT_STATE, GZIP_STATE.

(* 1.4: deflateResetKeep also resets part of the match state after _tr_init (block_start := strstart read as an
   unsigned word, match_length := prev_length := 2, match_available := lookahead := 0) and clears gzhead.
   lm_init (deflateReset) overwrites every one of those fields, so LM (RK1 s) = LM (tr_init (RK0 s)). *)
Definition rk1_fields (x : deflate_state) : deflate_state :=
  set_prev_length (set_lookahead (set_match_available (set_match_length (set_block_start x (ds_strstart x mod 2 ^ 32)) 2) 0) 0) 2.
Definition RK1 (s : deflate_state) : deflate_state := rk1_fields (tr_init (RK0 s)).

Lemma LM_rk1_fields : forall x, LM (rk1_fields x) = LM x.
Proof. intros x. destruct x. reflexivity. Qed.

Lemma LM_RK1 : forall s, LM (RK1 s) = LM (tr_init (RK0 s)).
Proof. intros s. apply LM_rk1_fields. Qed.

Lemma tr_init_matches : forall x, ds_matches (tr_init x) = 0.
Proof. intros x. reflexivity. Qed.

(* 1.4: deflateResetKeep keeps s->matches across _tr_init when the level is 0 (a pending slide_hash or hash clear
   for deflateParams; deflate_stored sets it), and zeroes it otherwise. The model's tr_init zeroes it, so
   [deflateResetKeep_any] leaves the matches field open ([set_matches _ k]); lm_init (deflateReset, 1.4) zeroes
   matches again, so deflateReset's result is the model's at every k. *)
Lemma set_matches_id : forall y k, ds_matches y = 0 -> set_matches (set_matches y k) 0 = y.
Proof. intros y k H. destruct y. cbn in H. subst. reflexivity. Qed.

Lemma LM_RK1m : forall x k, LM (tr_init (RK0 x)) = LM (set_matches (set_matches (RK1 x) k) 0).
Proof. intros x k. rewrite set_matches_id by reflexivity. symmetry. apply LM_RK1. Qed.

(** The array-length facts through the reset's setters, by cases on the record.  The same steps inside the walks
    below (a case split on [dlens] in their large contexts) cost the kernel minutes at Qed; as lemmas they cost
    nothing. *)
Lemma dlens_set_wrap : forall s v, dlens s -> dlens (set_wrap s v).
Proof. intros s v H. destruct s. destruct H. constructor; cbn in *; assumption. Qed.

Lemma dlens_RK0 : forall s, dlens s -> dlens (RK0 s).
Proof. intros s H. destruct s. destruct H. constructor; cbn in *; assumption. Qed.

Lemma dlens_rk1_sm : forall y k, dlens y -> dlens (set_matches (rk1_fields y) k).
Proof. intros y k H. destruct y. destruct H. constructor; cbn in *; assumption. Qed.

Lemma dlens_sm : forall x k, dlens x -> dlens (set_matches x k).
Proof. intros x k H. destruct x. destruct H. constructor; cbn in *; assumption. Qed.

Lemma dlens_LM_sm : forall x k, dlens x -> dlens (LM (set_matches x k)).
Proof.
  intros x k H. destruct x. destruct H.
  constructor; unfold LM, clear_hash; dsred; rewrite ?arr_len_fill, ?arr_len_set; cbn in *; assumption.
Qed.

(** The state's representation through the reset's last setters, with the memory and the state abstract: each field
    hypothesis at [y] gives the field at the updated state here, once, rather than by a conversion inside the walks
    below, where the same conversion (a field at [y] against a field at the updated state, over the walk's large
    memory term) costs the kernel minutes at Qed. *)


Section RESET.



  (* [comment removed for export] *)

  (** deflateReset (       ) = deflateResetKeep + lm_init, at any wrap ([deflateReset_eq_any] is its model) *)
End RESET.

(** closed with the kit's _tr_init *)
