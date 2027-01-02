(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(*                    (         , the bk_ok walk; INFL_BK_OK): one inflate call keeps LXS4's back clause
   [BK s := (mode = LENEXT -> 0 <= back <= 64) /\ (mode = DIST -> 0 <= back <= 128)].
   Only three arms write back or enter LENEXT / DIST: LEN (back := 0, then + the code's bits, then LENEXT), LENEXT (+ the
   extra bits, then DIST) and DIST (+ the code's bits, then DISTEXT or BAD, before any exit). Every other arm keeps NLD
   (mode not LENEXT / DIST), which implies BK. LEN's bound needs the length table: <= 15 bits a level (tab_ok's root and
   sub-table entries), from sinv's tables_ok at a dispatch, and from inflate_table's result facts when CODELENS builds the
   table and runs LEN in the same step (TABLE -> LENLENS -> CODELENS -> LEN_ -> LEN). The bound needs iv_aux: without it
   LEN never resets back, and a stream in LEN with any back reaches LENEXT with it. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateGarbBase ubsan_halts.ZlibSpec.zmodel.InflateGarbFast
  Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.InftreesCoverage ubsan_halts.ZlibSpec.zmodel.ItCovIface
  ubsan_halts.ZlibSpec.zmodel.ItCovRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateLeave
  Core.ZlibSpec.zmodel.InflateCall Core.ZlibSpec.zmodel.InfcCall Core.ZlibSpec.zmodel.InflatePad
  Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvCall Core.ZlibSpec.zmodel.InflatePHead
  Core.ZlibSpec.zmodel.InflateCarDef.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateInv
  Core.ZlibSpec.zmodel.InflateInvRun ubsan_halts.ZlibSpec.zmodel.InflateInvTab Core.ZlibSpec.zmodel.InflateInvDec
  Core.ZlibSpec.zmodel.InfcKit ubsan_halts.ZlibSpec.zmodel.InflateInvCov Core.ZlibSpec.zmodel.InfcArms1
  Core.ZlibSpec.zmodel.InfcArms3 Core.ZlibSpec.zmodel.InfcArms4 Core.ZlibSpec.zmodel.InfcArms5
  Core.ZlibSpec.zmodel.InfcArms6 Core.ZlibSpec.zmodel.InfcArms7 Core.ZlibSpec.zmodel.InfcLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateInvC
  ubsan_halts.ZlibSpec.zmodel.InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateWbFrame
  Core.ZlibSpec.zmodel.InflateHmBridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
(* [lia] need not look for quotients in this file. *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.

(** ** the clause, and the mode fact that implies it *)
Definition BK (s : inflate_state) : Prop :=
  (is_mode s = LENEXT -> 0 <= is_back s <= 64) /\ (is_mode s = DIST -> 0 <= is_back s <= 128).
Definition NLD (s : inflate_state) : Prop := is_mode s <> LENEXT /\ is_mode s <> DIST.
Lemma nld_bk : forall s, NLD s -> BK s.
Proof. intros s [A B]. split; intros E; [exfalso; exact (A E)| exfalso; exact (B E)]. Qed.

Abbreviation rkp := InflateWbFrame.rkp.
Abbreviation kp := InflateWbFrame.kp.
Lemma rkp_mono : forall {A} (P Q : inflate_state -> Prop) (a : ares A), (forall s, P s -> Q s) -> rkp P a -> rkp Q a.
Proof. intros A P Q [u w|w|rc w] H X; cbn [InflateWbFrame.rkp] in *; apply H; exact X. Qed.
Lemma kp_nld_bk : forall {A} (m : AM A) w, kp NLD m -> NLD (w_s w) -> rkp BK (m w).
Proof. intros A m w K N. apply (rkp_mono NLD); [exact nld_bk| exact (K w N)]. Qed.

Ltac cbm := cbn [w_s wset_s wset_r wset_c is_mode is_back is_last is_wrap is_havedict is_flags is_dmax is_check is_total
  is_head is_wbits is_wsize is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra
  is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes
  is_sane is_was is_self_blk iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total
  iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length
  iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have
  iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk fixedtables].
Tactic Notation "cbm" "in" hyp_list(H) := cbn [w_s wset_s wset_r wset_c is_mode is_back is_last is_wrap is_havedict is_flags
  is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext is_window is_window_blk is_hold is_bits is_length
  is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work
  is_codes is_sane is_was is_self_blk iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total
  iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length
  iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have
  iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk fixedtables] in H.

(** a [us f] step keeps NLD: f keeps the mode, or writes a mode other than LENEXT / DIST *)
Ltac nld_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold NLD in Hs |- *; cbv beta;
  repeat match goal with
         | |- context [match ?e with pair _ _ => _ end] => destruct e
         | |- context [if ?b then _ else _] => destruct b
         end;
  cbm; first [exact Hs | (split; mlia)].

(** kp NLD through an arm that never enters LENEXT / DIST (WbFrame's kp_t, with nld_us) *)
Ltac nkp_t := first [assumption | nkp_t0]
with nkp_t0 :=
  lazymatch goal with
  | |- kp _ (abind (gs (fun s => s)) _) => apply InflateWbFrame.kp_gs_id; intros ?; nkp_t
  | |- kp _ (abind aget _) => apply InflateWbFrame.kp_aget; intros ?; nkp_t
  | |- kp _ (abind _ _) => apply InflateWbFrame.kp_bind; [nkp_t| intros ?; nkp_t]
  | |- kp _ (if _ then _ else _) => apply InflateWbFrame.kp_ifd; intros ?; nkp_t
  | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; nkp_t
  | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; nkp_t
  | |- kp _ (aret _) => apply InflateWbFrame.kp_ret
  | |- kp _ aleave => apply InflateWbFrame.kp_leave
  | |- kp _ (areturn _) => apply InflateWbFrame.kp_return
  | |- kp _ (gr _) => apply InflateWbFrame.kp_gr
  | |- kp _ (ur _) => apply InflateWbFrame.kp_ur
  | |- kp _ (uc _) => apply InflateWbFrame.kp_uc
  | |- kp _ (gs _) => apply InflateWbFrame.kp_gs
  | |- kp _ (us _) => apply InflateWbFrame.kp_us; nld_us
  | |- kp _ PULLBYTE => apply InflateWbFrame.kp_PULLBYTE
  | |- kp _ (NEEDBITS_k _ _) => apply InflateWbFrame.kp_NEEDBITS_k
  | |- kp _ (DECODE_k _ _ _ _) => apply InflateWbFrame.kp_DECODE_k
  | |- kp _ (crc_input _) => let w := fresh "w" in intros [? ? ?] w; exact w
  | |- kp _ (amodify RESTORE) => apply InflateWbFrame.kp_amodify; intros [? ? ?] ?; assumption
  | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                            cbn [w_s w_c w_r] in Hw |- *;
                            repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                     lazymatch e with pair _ _ => fail | _ => destruct e end end;
                            cbn [InflateWbFrame.rkp w_s wset_s wset_c wset_r]; exact Hw
  | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                  set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; nkp_t
  | |- kp _ _ => progress cbv zeta; nkp_t
  end.

Section Nld.
  Variable iv : ivariant.
  Variable flush : Z.

  (* callees first: a chained arm's lemma sits in the context, where nkp_t's `assumption` takes it *)
  Lemma nkp_DONE : kp NLD arm_DONE. Proof. unfold arm_DONE. nkp_t. Qed.
  Lemma nkp_LENGTH : kp NLD arm_LENGTH. Proof. pose proof nkp_DONE. unfold arm_LENGTH. nkp_t. Qed.
  Lemma nkp_CHECK : kp NLD arm_CHECK. Proof. pose proof nkp_LENGTH. unfold arm_CHECK. nkp_t. Qed.
  Lemma nkp_BAD : kp NLD arm_BAD. Proof. unfold arm_BAD. nkp_t. Qed.
  Lemma nkp_MEM : kp NLD arm_MEM. Proof. unfold arm_MEM. nkp_t. Qed.
  Lemma nkp_SYNC : kp NLD arm_SYNC. Proof. unfold arm_SYNC. nkp_t. Qed.
  Lemma nkp_LIT : kp NLD arm_LIT. Proof. unfold arm_LIT. nkp_t. Qed.
  Lemma nkp_MATCH : kp NLD (arm_MATCH iv). Proof. unfold arm_MATCH. nkp_t. Qed.
  Lemma nkp_DISTEXT : kp NLD (arm_DISTEXT iv). Proof. pose proof nkp_MATCH. unfold arm_DISTEXT. nkp_t. Qed.
  Lemma nkp_COPY : kp NLD arm_COPY. Proof. unfold arm_COPY. nkp_t. Qed.
  Lemma nkp_COPY_ : kp NLD arm_COPY_. Proof. pose proof nkp_COPY. unfold arm_COPY_. nkp_t. Qed.
  Lemma nkp_STORED : kp NLD (arm_STORED iv flush). Proof. pose proof nkp_COPY_. unfold arm_STORED. nkp_t. Qed.
  Lemma nkp_TYPEDO : kp NLD (arm_TYPEDO iv flush). Proof. unfold arm_TYPEDO. nkp_t. Qed.
  Lemma nkp_TYPE : kp NLD (arm_TYPE iv flush). Proof. pose proof nkp_TYPEDO. unfold arm_TYPE. nkp_t. Qed.
  Lemma nkp_DICT : kp NLD (arm_DICT iv flush). Proof. pose proof nkp_TYPE. unfold arm_DICT. nkp_t. Qed.
  Lemma nkp_DICTID : kp NLD (arm_DICTID iv flush). Proof. pose proof nkp_DICT. unfold arm_DICTID. nkp_t. Qed.
  Lemma nkp_HCRC : kp NLD arm_HCRC. Proof. unfold arm_HCRC. nkp_t. Qed.
  Lemma nkp_COMMENT : kp NLD arm_COMMENT. Proof. pose proof nkp_HCRC. unfold arm_COMMENT, name_like. nkp_t. Qed.
  Lemma nkp_NAME : kp NLD arm_NAME. Proof. pose proof nkp_COMMENT. unfold arm_NAME, name_like. nkp_t. Qed.
  Lemma nkp_EXTRA : kp NLD arm_EXTRA. Proof. pose proof nkp_NAME. unfold arm_EXTRA. nkp_t. Qed.
  Lemma nkp_EXLEN : kp NLD arm_EXLEN. Proof. pose proof nkp_EXTRA. unfold arm_EXLEN. nkp_t. Qed.
  Lemma nkp_OS : kp NLD arm_OS. Proof. pose proof nkp_EXLEN. unfold arm_OS. nkp_t. Qed.
  Lemma nkp_TIME : kp NLD arm_TIME. Proof. pose proof nkp_OS. unfold arm_TIME. nkp_t. Qed.
  Lemma nkp_FLAGS : kp NLD arm_FLAGS. Proof. pose proof nkp_TIME. unfold arm_FLAGS. nkp_t. Qed.
  Lemma nkp_HEAD : kp NLD (arm_HEAD iv). Proof. unfold arm_HEAD. nkp_t. Qed.
End Nld.

(** ** register-only steps and the decoder: the state is untouched *)
Lemma st_NEEDBITS_k : forall k n w,
  match NEEDBITS_k k n w with ARun _ w' => w_s w' = w_s w | ALeave w' => w_s w' = w_s w | ARet _ _ => False end.
Proof.
  induction k as [|k IH]; intros n w; cbn [NEEDBITS_k]; [reflexivity|].
  cbv beta iota delta [abind gr aret]. destruct (ir_bits (w_r w) <? n); [| reflexivity].
  unfold PULLBYTE. cbv beta zeta. destruct (ir_have (w_r w) =? 0); [reflexivity|].
  match goal with |- context [NEEDBITS_k k n ?w'] => pose proof (IH n w') as X; destruct (NEEDBITS_k k n w') end;
    exact X.
Qed.

Lemma st_DECODE_k : forall k p idx need w,
  match DECODE_k k p idx need w with
  | ARun here w' => w_s w' = w_s w /\ exists h, here = code_at (w_s w) p (idx h)
  | ALeave w' => w_s w' = w_s w
  | ARet _ _ => False
  end.
Proof.
  induction k as [|k IH]; intros p idx need w; cbn [DECODE_k].
  - cbv beta iota delta [abind gr gs HOLD aret]. split; [reflexivity| eexists; reflexivity].
  - cbv beta iota delta [abind gr gs HOLD aret]. match goal with |- context [if ?b then _ else _] => destruct b end;
      [split; [reflexivity| eexists; reflexivity]|].
    unfold PULLBYTE. cbv beta zeta. destruct (ir_have (w_r w) =? 0); [reflexivity|].
    match goal with |- context [DECODE_k k p idx need ?w'] => pose proof (IH p idx need w') as X; destruct (DECODE_k k p idx need w') end;
      exact X.
Qed.

(** inflate_fast stops in TYPE or BAD, or where it started (pc-inflate's InflateLxsFrame.fast_mode_lx, copied) *)
Lemma fast_mode : forall w,
  is_mode (w_s (inflate_fast w)) = is_mode (w_s w) \/ is_mode (w_s (inflate_fast w)) = TYPE
  \/ is_mode (w_s (inflate_fast w)) = BAD.
Proof.
  intros [s c r]. unfold inflate_fast. cbn [w_s w_c w_r].
  destruct (iterZ _ _ _ _) as [f0 mm] eqn:EI.
  assert (INV : mm = None \/ exists mode msg, mm = Some (mode, msg) /\ (mode = TYPE \/ mode = BAD)).
  { change mm with (snd (f0, mm)). rewrite <- EI. apply InflateHmBridge.iterZ_inv.
    - intros a. left. reflexivity.
    - intros a b E. destruct (fast_trip _ _ a) as [f'|f' mode msg] eqn:F.
      + destruct (_ && _); [discriminate| injection E as <-; left; reflexivity].
      + injection E as <-. right. exists mode, msg. split; [reflexivity|]. unfold fast_trip in F.
        eapply InflateHmBridge.dolen_brk. exact F. }
  destruct INV as [->|(mode & msg & -> & [->| ->])].
  - left. reflexivity.
  - right; left. destruct msg; reflexivity.
  - right; right. destruct msg; reflexivity.
Qed.

Lemma land15_range : forall a, 0 <= a -> 0 <= Z.land a 15 <= 15.
Proof.
  intros a Ha. change 15 with (Z.ones 4). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound a (2 ^ 4) ltac:(lia)). change (Z.ones 4) with 15. lia.
Qed.

(** ** DIST, LENEXT, LEN, LEN_ *)
Section Core.
  Variable iv : ivariant.
  Hypothesis Haux : iv_aux iv = true.

  Ltac red0 := cbv beta iota zeta delta [abind aret gs gr us ur uc aleave areturn amodify set_mode set_msg go_bad BITS HOLD
    DROPBITS aux add_back set_back DECODE1 DECODE2 NEEDBITS wset_s wset_r wset_c]; rewrite ?Haux; cbv beta iota zeta.
  Ltac dec_step :=
    lazymatch goal with |- context [DECODE_k ?k ?p ?i ?n ?w] =>
      let D := fresh "D" in pose proof (st_DECODE_k k p i n w) as D;
      let here := fresh "here" in let w' := fresh "w" in let rc := fresh "rc" in
      destruct (DECODE_k k p i n w) as [here w'|w'|rc w']; [| | destruct D]; cbv beta iota zeta
    end.
  Ltac nb_step :=
    lazymatch goal with |- context [NEEDBITS_k ?k ?n ?w] =>
      let D := fresh "D" in pose proof (st_NEEDBITS_k k n w) as D;
      let u := fresh "u" in let w' := fresh "w" in let rc := fresh "rc" in
      destruct (NEEDBITS_k k n w) as [u w'|w'|rc w']; [| | destruct D]; cbv beta iota zeta
    end.
  Ltac bk_vac := cbn [InflateWbFrame.rkp w_s]; apply nld_bk; unfold NLD; cbm; split; mlia.
  Ltac if_step := match goal with |- context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E end;
    cbv beta iota zeta.
  (* a leave inside a decode / needbits: the entry state, BK by the hypotheses *)
  Ltac bk_same D Hm := cbn [InflateWbFrame.rkp]; rewrite ?D; unfold BK; cbm; rewrite ?Hm;
    split; intros ?E; first [exfalso; mlia | lia].
  (* the same, where the entry mode is neither LENEXT nor DIST *)
  Ltac bk_nld D Hm := cbn [InflateWbFrame.rkp]; rewrite ?D; apply nld_bk; unfold NLD; cbm; rewrite ?Hm; split; mlia.

  Lemma bk_DIST : forall w, is_mode (w_s w) = DIST -> 0 <= is_back (w_s w) <= 128 -> rkp BK (arm_DIST iv w).
  Proof using iv Haux.
    intros w Hm Hb. unfold arm_DIST. red0. dec_step.
    2:{ bk_same D Hm. }
    destruct D as [E1 _]. if_step.
    - dec_step.
      2:{ cbn [InflateWbFrame.rkp]. rewrite D, E1. bk_same D Hm. }
      if_step; [bk_vac|]. apply kp_nld_bk; [apply nkp_DISTEXT| unfold NLD; cbm; split; mlia].
    - if_step; [bk_vac|]. apply kp_nld_bk; [apply nkp_DISTEXT| unfold NLD; cbm; split; mlia].
  Qed.

  Lemma bk_LENEXT : forall w, is_mode (w_s w) = LENEXT -> 0 <= is_back (w_s w) <= 64 -> 0 <= is_extra (w_s w) <= 15 ->
    rkp BK (arm_LENEXT iv w).
  Proof using iv Haux.
    intros w Hm Hb Hx. unfold arm_LENEXT. red0. if_step.
    - nb_step.
      2:{ bk_same D Hm. }
      apply bk_DIST; cbm; [reflexivity|]. rewrite D. rewrite swrap32_id by lia. lia.
    - apply bk_DIST; cbm; [reflexivity|]. lia.
  Qed.

  Lemma land240_lt16 : forall op, 0 <= op < 256 -> Z.land op 240 = 0 -> op < 16.
  Proof.
    intros op Hop H.
    assert (E : Z.land op 255 = op) by (change 255 with (Z.ones 8); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
    change 255 with (Z.lor 15 240) in E. rewrite Z.land_lor_distr_r, H, Z.lor_0_r in E.
    change 15 with (Z.ones 4) in E. rewrite Z.land_ones in E by lia.
    pose proof (Z.mod_pos_bound op (2 ^ 4) ltac:(lia)). lia.
  Qed.

  Lemma bk_LEN : forall w ext, is_mode (w_s w) = LEN ->
    tab_ok LENS (cat (is_codes (w_s w)) (is_lencode (w_s w))) (is_lenbits (w_s w)) ext = true ->
    rkp BK (arm_LEN iv w).
  Proof using iv Haux.
    intros w ext Hm TL. destruct (tab_ok_root _ _ _ _ TL) as (R1 & R2 & R3).
    unfold arm_LEN. red0. if_step.
    - (* the fast path: it stops in LEN, TYPE or BAD *)
      set (W := LOAD (inflate_fast (RESTORE w))).
      assert (FM : is_mode (w_s W) = LEN \/ is_mode (w_s W) = TYPE \/ is_mode (w_s W) = BAD).
      { subst W. unfold LOAD. cbn [w_s wset_r]. destruct (fast_mode (RESTORE w)) as [X|[X|X]]; rewrite X;
          [left; destruct w as [[] c r]; exact Hm | right; left; reflexivity | right; right; reflexivity]. }
      clearbody W. destruct (Z.eqb_spec (is_mode (w_s W)) TYPE) as [T|T]; cbv beta iota zeta.
      + apply nld_bk. unfold NLD. cbm. rewrite T. split; mlia.
      + apply nld_bk. unfold NLD. cbm. destruct FM as [X|[X|X]]; rewrite X; [split; mlia| exfalso; exact (T X)| split; mlia].
    - dec_step.
      2:{ bk_nld D Hm. }
      destruct D as [E1 [h Hh]]. cbm in E1. cbm in Hh. rewrite code_at_cat in Hh. cbm in Hh.
      pose proof (tab_root_entry LENS _ _ _ (BITSv h (is_lenbits (w_s w))) TL (BITSv_root h (is_lenbits (w_s w)) ltac:(lia))) as RE.
      cbv beta in RE. rewrite <- Hh in RE. destruct RE as (HB & _ & _ & CASES).
      pose proof (code_op_bound here) as OB.
      if_step.
      + (* a sub-table link: the second level's code has at most 15 - root bits *)
        match goal with H : negb (code_op here =? 0) && _ = true |- _ =>
          apply andb_prop in H as [L0 L240]; apply negb_true_iff, Z.eqb_neq in L0; apply Z.eqb_eq in L240 end.
        pose proof (land240_lt16 _ OB L240) as L16.
        destruct CASES as [[NL _] | (OP & BB & _ & _ & SUB)].
        { exfalso. apply is_linkop_false in NL. apply NL. lia. }
        dec_step.
        2:{ cbn [InflateWbFrame.rkp]. rewrite D, E1. apply nld_bk. unfold NLD. cbm. rewrite Hm. split; mlia. }
        destruct D as [E2 [h2 Hh2]]. cbm in E2. cbm in Hh2. rewrite code_at_cat in Hh2. cbm in Hh2. rewrite E1 in Hh2.
        cbm in Hh2.
        pose proof (shiftr_BITSv_sub h2 (code_bits here) (code_op here) ltac:(lia) ltac:(lia)) as Hj.
        destruct (SUB _ Hj) as [_ TM2]. rewrite <- Hh2 in TM2. pose proof (term_ok_bits _ _ _ TM2) as B2.
        pose proof (code_op_bound here0) as OB2.
        if_step; [bk_vac|]. if_step; [bk_vac|]. if_step; [bk_vac|].
        apply bk_LENEXT; cbm; [reflexivity| | apply land15_range; lia].
        rewrite E2, E1. cbm. rewrite (swrap32_id (0 + code_bits here)) by lia. rewrite swrap32_id by lia. lia.
      + if_step; [bk_vac|]. if_step; [bk_vac|]. if_step; [bk_vac|].
        apply bk_LENEXT; cbm; [reflexivity| | apply land15_range; lia].
        rewrite E1. cbm. rewrite swrap32_id by lia. lia.
  Qed.

  Lemma bk_LEN_ : forall w ext, is_mode (w_s w) = LEN_ ->
    tab_ok LENS (cat (is_codes (w_s w)) (is_lencode (w_s w))) (is_lenbits (w_s w)) ext = true ->
    rkp BK (arm_LEN_ iv w).
  Proof using iv Haux.
    intros w ext Hm TL. unfold arm_LEN_. red0. apply (bk_LEN _ ext); cbm; [reflexivity| exact TL].
  Qed.
End Core.

Lemma nkp_lenlens_while1 : forall k, kp NLD (lenlens_while1 k).
Proof. induction k as [|k IH]; cbn [lenlens_while1]; nkp_t. Qed.
Lemma nkp_codelens_body : kp NLD codelens_body.
Proof. unfold codelens_body. nkp_t. Qed.
Lemma nkp_codelens_while : forall k, kp NLD (codelens_while k).
Proof. pose proof nkp_codelens_body. induction k as [|k IH]; cbn [codelens_while]; nkp_t. Qed.

(** ** the arms that build the tables and run LEN in the same step: InfcArms6 / 7's P_CODELENS, P_LENLENS, P_TABLE, with
    the post BK in place of apostc; the chained LEN_ takes CODELENS's fresh length table (tab_ok_of_shape) *)
Section Chain.
  Variables (iv : ivariant) (flush : Z) (NI NO WN TOT0 : Z).
  Hypothesis Haux : iv_aux iv = true.
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Local Notation pinvc := (pinvc NI NO WN TOT0).
  Ltac msimp := cbn [Z.eqb Pos.eqb Z.compare Pos.compare Pos.compare_cont CODELENS BAD LEN_ LENLENS TABLE].
  Ltac bkv := cbn [InflateWbFrame.rkp w_s]; apply nld_bk; unfold NLD; cbm; split; mlia.

  Lemma bk_CODELENS : forall w, pinvc w -> is_mode (w_s w) = CODELENS -> rkp BK (arm_CODELENS iv flush w).
  Proof using iv flush NI NO WN TOT0 Haux NI32 NO32.
    intros w PI Hm. pose proof (LLc NI NO WN TOT0 NI32 NO32 321 w PI Hm) as WL.
    pose proof (nkp_codelens_while 321 w ltac:(unfold NLD; rewrite Hm; split; mlia)) as KW.
    unfold arm_CODELENS. unfold abind at 1.
    destruct (codelens_while 321 w) as [u w1|w1|rc w1]; [| apply nld_bk; exact KW | destruct WL].
    destruct WL as (PI1 & CASES & WLE).
    assert (HW0 : 0 <= is_have (w_s w)).
    { clear - PI. destruct w as [s c r]. destruct PI as (_ & LR & _). apply LRNGq_S in LR. unfold SRNGq in LR. cbn [w_s]. lia. }
    destruct CASES as [MB | (MC & EN & ED & HV)].
    { unfold abind, gs. rewrite MB, Z.eqb_refl. cbv beta iota delta [aret]. cbn [InflateWbFrame.rkp].
      apply nld_bk. unfold NLD. rewrite MB. split; mlia. }
    clear PI Hm WLE.
    dworld w1. cbn [w_s is_mode is_nlen is_ndist is_have] in MC, EN, ED, HV. pinv_open PI1.
    subst f_mode. sinv_triage. destruct Qcodelens as (QN & QD & QH & QCT & QL15).
    rewrite <- EN, <- ED in HV. cbn [w_r ir_bits] in HV.
    assert (HVE : f_have = f_nlen + f_ndist) by (cbn in HV; lia). clear HV EN ED.
    wred. msimp. wred.
    destruct (Z.eqb_spec (arr_get f_lens 256) 0) as [E256|E256]; wred.
    { bkv. }
    pose proof (inflate_table_lengths LENS f_lens 0 f_nlen f_codes 0 9 f_work) as LEN1. cbv zeta in LEN1.
    pose proof (tab_ok_of_shape LENS f_lens 0 f_nlen f_codes 0 9 f_work ltac:(clear - QN; lia)
                  ltac:(intros s Hs; rewrite Z.add_0_l; apply QL15; clear - Hs HVE QD QN; lia)
                  ltac:(intros X; discriminate X) ltac:(intros X; discriminate X) ltac:(clear; lia) ltac:(clear; lia)
                  ltac:(cbn [it_room]; unfold ENOUGH_LENS; rewrite Acodes; clear; lia) ltac:(rewrite Awork; clear - QN; lia)) as TS1.
    destruct (inflate_table LENS f_lens 0 f_nlen f_codes 0 9 f_work) as [[[[ret1 tbl1] next1] lb1] work1] eqn:IT1.
    cbn [fst snd] in LEN1, TS1. destruct LEN1 as [LT1 LW1]. wred.
    destruct (Z.eqb_spec ret1 0) as [R1|R1]; wred.
    2:{ bkv. }
    destruct (TS1 R1) as (TL1 & BL1 & NX1 & _ & OUT1). cbn [it_room] in NX1. unfold ENOUGH_LENS in NX1.
    pose proof (inflate_table_lengths DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1) as LEN2. cbv zeta in LEN2.
    pose proof (tab_ok_of_shape DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1 ltac:(clear - QD; lia)
                  ltac:(intros s Hs; apply QL15; clear - Hs HVE QD QN; lia)
                  ltac:(intros X; discriminate X) ltac:(intros _; clear - QD; lia) ltac:(clear; lia) ltac:(clear - NX1 BL1; lia)
                  ltac:(cbn [it_room]; unfold ENOUGH_DISTS; rewrite LT1, Acodes; clear - NX1 BL1; lia) ltac:(rewrite LW1, Awork; clear - QD; lia)) as TS2.
    destruct (inflate_table DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1) as [[[[ret2 tbl2] next2] db2] work2] eqn:IT2.
    cbn [fst snd] in LEN2, TS2. destruct LEN2 as [LT2 LW2]. wred.
    destruct (Z.eqb_spec ret2 0) as [R2|R2]; wred.
    2:{ bkv. }
    destruct (TS2 R2) as (TD2 & BD2 & NX2 & _ & OUT2).
    assert (TL2 : tab_ok LENS (cat tbl2 (CDyn 0)) lb1 next1 = true).
    { apply (tab_ok_ext LENS (cat tbl1 (CDyn 0))). 2:{ replace next1 with (next1 - 0) by lia. exact TL1. }
      intros i Hi. cbn [cat]. Transparent cat. unfold cat. apply OUT2. lia. }
    destruct (iv_flush_exits iv && (flush =? Z_TREES)); wred.
    - bkv.
    - apply (bk_LEN_ iv Haux _ next1); cbm; [reflexivity| exact TL2].
  Qed.

  Lemma bk_LENLENS : forall w, pinvc w -> is_mode (w_s w) = LENLENS -> rkp BK (arm_LENLENS iv flush w).
  Proof using iv flush NI NO WN TOT0 Haux NI32 NO32.
    intros w PI Hm. pose proof (LL1 NI NO WN TOT0 NI32 NO32 19 w PI Hm) as W1.
    pose proof (nkp_lenlens_while1 19 w ltac:(unfold NLD; rewrite Hm; split; mlia)) as KW.
    unfold arm_LENLENS. unfold abind at 1.
    destruct (lenlens_while1 19 w) as [u w1|w1|rc w1]; [| apply nld_bk; exact KW | destruct W1].
    destruct W1 as (PI1 & M1 & _). clear PI Hm KW.
    unfold abind at 1.
    assert (HV0 : 19 - is_have (w_s w1) <= Z.of_nat 19).
    { clear - PI1 M1. destruct w1 as [s c r]. cbn [w_s] in *. destruct PI1 as (_ & _ & SI & _).
      destruct SI as (_ & _ & _ & _ & QL & _). destruct (QL M1) as (_ & _ & _ & QH & _). cbn [w_s] in QH. lia. }
    destruct (LL2 NI NO WN TOT0 NI32 NO32 19 w1 PI1 M1 HV0) as (w2 & E2 & PI2 & M2 & H19 & _ & _).
    rewrite E2. clear E2 PI1 HV0 M1.
    dworld w2. cbn [w_s is_mode is_have] in M2, H19. pinv_open PI2. subst f_mode. subst f_have. sinv_triage.
    destruct Qlenlens as (QN & QD & QC & QH & QL).
    wred.
    assert (L7 : forall s, 0 <= s < 19 -> 0 <= arr_get f_lens (0 + s) <= 7).
    { intros s Hs. rewrite Z.add_0_l. destruct (InfcArms5.order_cover s Hs) as (i & Hi & <-). apply QL. lia. }
    pose proof (tab_ok_of_shape CODES f_lens 0 19 f_codes 0 7 f_work ltac:(lia)
                  ltac:(intros s Hs; pose proof (L7 s Hs); lia)
                  ltac:(intros _; split; [lia|]; split; [reflexivity|]; intros s Hs; pose proof (L7 s Hs); lia)
                  ltac:(intros X; discriminate X) ltac:(lia) ltac:(lia)
                  ltac:(cbn [it_room]; rewrite Acodes; lia) ltac:(rewrite Awork; lia)) as TS1.
    pose proof (rep_ok_of_shape CODES f_lens 0 19 f_codes 0 7 f_work ltac:(lia)
                  ltac:(intros s Hs; pose proof (L7 s Hs); lia)
                  ltac:(intros _; split; [lia|]; split; [reflexivity|]; intros s Hs; pose proof (L7 s Hs); lia)
                  ltac:(intros X; discriminate X) ltac:(lia) ltac:(lia)
                  ltac:(cbn [it_room]; rewrite Acodes; lia) ltac:(rewrite Awork; lia)) as RS1.
    pose proof (inflate_table_lengths CODES f_lens 0 19 f_codes 0 7 f_work) as LEN1. cbv zeta in LEN1.
    pose proof (ARRB_table CODES f_lens 0 19 f_codes 0 7 f_work Sarrb Acodes Awork) as AR1.
    destruct (inflate_table CODES f_lens 0 19 f_codes 0 7 f_work) as [[[[ret1 tbl1] next1] lb1] work1] eqn:IT1.
    cbn [fst snd] in LEN1, TS1, RS1. destruct LEN1 as [LT1 LW1]. destruct AR1 as (AR1 & _ & _ & _). wred.
    destruct (Z.eqb_spec ret1 0) as [R1|R1]; wred.
    2:{ bkv. }
    destruct (TS1 R1) as (TC1 & BC1 & NX1 & TL1 & OUT1). cbn [it_room] in NX1. rewrite Z.sub_0_r in TC1. specialize (RS1 R1).
    eapply bk_CODELENS; [| reflexivity]. pinv_auto.
    { intros _. split; [lia|]. split; [lia|]. split; [lia|]. split; [| intros; lia].
      unfold ctab_ok. cbn [is_lencode is_lenbits is_next is_codes]. apply ctab_okf_intro; [lia | exact TC1]. }
  Qed.

  Lemma bk_TABLE : forall w, pinvc w -> is_mode (w_s w) = TABLE -> rkp BK (arm_TABLE iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_TABLE. wred.
    needbits_run 14 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. bkv. }
    needbits_arun NB r1 RI1. wred. rinv_open RI1.
    pose proof (BITSv_bound ho1 5 ltac:(lia)) as B5. change (2 ^ 5) with 32 in B5.
    dropbits 5%Z RI1 RI2 NI32 NO32. rinv_open RI2.
    pose proof (BITSv_bound (Z.shiftr ho1 5) 5 ltac:(lia)) as B5'. change (2 ^ 5) with 32 in B5'.
    dropbits 5%Z RI2 RI3 NI32 NO32. rinv_open RI3.
    pose proof (BITSv_bound (Z.shiftr (Z.shiftr ho1 5) 5) 4 ltac:(lia)) as B4. change (2 ^ 4) with 16 in B4.
    dropbits 4%Z RI3 RI4 NI32 NO32. rinv_open RI4.
    destruct ((286 <? BITSv ho1 5 + 257) || (30 <? BITSv (Z.shiftr ho1 5) 5 + 1)) eqn:OR; wred.
    { bkv. }
    apply Bool.orb_false_elim in OR. destruct OR as [O1 O2]. apply Z.ltb_ge in O1. apply Z.ltb_ge in O2.
    eapply bk_LENLENS; [| reflexivity]. pinv_auto.
  Qed.
End Chain.

(** ** a dispatch, the loop *)
Section Loop.
  Variables (iv : ivariant) (flush : Z) (NI NO WN TOT0 : Z).
  Hypothesis Haux : iv_aux iv = true.
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Local Notation pinvc := (pinvc NI NO WN TOT0).

  Lemma bk_dispatch : forall w, pinvc w -> BK (w_s w) -> rkp BK (dispatch iv flush w).
  Proof.
    intros w PI B. pose proof PI as (_ & _ & SI & _).
    unfold dispatch. unfold abind at 1, gs at 1. cbv beta iota zeta.
    set (m := is_mode (w_s w)) in *. assert (Em : is_mode (w_s w) = m) by reflexivity. clearbody m.
    assert (NL : m <> LENEXT -> m <> DIST -> NLD (w_s w)) by (intros A C; unfold NLD; rewrite Em; split; assumption).
    Ltac gen K := apply kp_nld_bk; [apply K| match goal with N : _ <> LENEXT -> _ <> DIST -> NLD _ |- _ => apply N end;
      subst; mlia].
    destruct (Z.eqb_spec m HEAD) as [E|NE1]; [gen nkp_HEAD|].
    destruct (Z.eqb_spec m FLAGS) as [E|NE2]; [gen nkp_FLAGS|].
    destruct (Z.eqb_spec m TIME) as [E|NE3]; [gen nkp_TIME|].
    destruct (Z.eqb_spec m OS) as [E|NE4]; [gen nkp_OS|].
    destruct (Z.eqb_spec m EXLEN) as [E|NE5]; [gen nkp_EXLEN|].
    destruct (Z.eqb_spec m EXTRA) as [E|NE6]; [gen nkp_EXTRA|].
    destruct (Z.eqb_spec m NAME) as [E|NE7]; [gen nkp_NAME|].
    destruct (Z.eqb_spec m COMMENT) as [E|NE8]; [gen nkp_COMMENT|].
    destruct (Z.eqb_spec m HCRC) as [E|NE9]; [gen nkp_HCRC|].
    destruct (Z.eqb_spec m DICTID) as [E|NE10]; [gen nkp_DICTID|].
    destruct (Z.eqb_spec m DICT) as [E|NE11]; [gen nkp_DICT|].
    destruct (Z.eqb_spec m TYPE) as [E|NE12]; [gen nkp_TYPE|].
    destruct (Z.eqb_spec m TYPEDO) as [E|NE13]; [gen nkp_TYPEDO|].
    destruct (Z.eqb_spec m STORED) as [E|NE14]; [gen nkp_STORED|].
    destruct (Z.eqb_spec m COPY_) as [E|NE15]; [gen nkp_COPY_|].
    destruct (Z.eqb_spec m COPY) as [E|NE16]; [gen nkp_COPY|].
    destruct (Z.eqb_spec m TABLE) as [E|NE17].
    { apply (bk_TABLE iv flush NI NO WN TOT0 Haux NI32 NO32 w PI). rewrite Em. exact E. }
    destruct (Z.eqb_spec m LENLENS) as [E|NE18].
    { apply (bk_LENLENS iv flush NI NO WN TOT0 Haux NI32 NO32 w PI). rewrite Em. exact E. }
    destruct (Z.eqb_spec m CODELENS) as [E|NE19].
    { apply (bk_CODELENS iv flush NI NO WN TOT0 Haux NI32 NO32 w PI). rewrite Em. exact E. }
    destruct (Z.eqb_spec m LEN_) as [E|NE20].
    { destruct (len_tab _ SI ltac:(rewrite Em, E; reflexivity)) as (ext & TL & _).
      apply (bk_LEN_ iv Haux w ext); [rewrite Em; exact E| exact TL]. }
    destruct (Z.eqb_spec m LEN) as [E|NE21].
    { destruct (len_tab _ SI ltac:(rewrite Em, E; reflexivity)) as (ext & TL & _).
      apply (bk_LEN iv Haux w ext); [rewrite Em; exact E| exact TL]. }
    destruct (Z.eqb_spec m LENEXT) as [E|NE22].
    { destruct SI as (_ & _ & _ & _ & _ & _ & QLE & _). destruct (QLE ltac:(rewrite Em; exact E)) as (_ & QX & _).
      apply (bk_LENEXT iv Haux w); [rewrite Em; exact E| apply (proj1 B); rewrite Em; exact E| exact QX]. }
    destruct (Z.eqb_spec m DIST) as [E|NE23].
    { apply (bk_DIST iv Haux w); [rewrite Em; exact E| apply (proj2 B); rewrite Em; exact E]. }
    destruct (Z.eqb_spec m DISTEXT) as [E|NE24]; [gen nkp_DISTEXT|].
    destruct (Z.eqb_spec m MATCH) as [E|NE25]; [gen nkp_MATCH|].
    destruct (Z.eqb_spec m LIT) as [E|NE26]; [gen nkp_LIT|].
    destruct (Z.eqb_spec m CHECK) as [E|NE27]; [gen nkp_CHECK|].
    destruct (Z.eqb_spec m LENGTH) as [E|NE28]; [gen nkp_LENGTH|].
    destruct (Z.eqb_spec m DONE) as [E|NE29]; [gen nkp_DONE|].
    destruct (Z.eqb_spec m BAD) as [E|NE30]; [gen nkp_BAD|].
    destruct (Z.eqb_spec m MEM) as [E|NE31]; [gen nkp_MEM|].
    apply kp_nld_bk; [apply nkp_SYNC| exact (NL NE22 NE23)].
  Qed.

  Theorem inf_loop_bk : forall w, pinvc w -> BK (w_s w) -> BK (w_s (snd (inf_loop iv flush w))).
  Proof using iv flush NI NO WN TOT0 Haux NI32 NO32.
    intros w PI B. unfold inf_loop.
    apply (InflateWbFrame.iterZ_inv (fun w => pinvc w /\ BK (w_s w)) (fun p => BK (w_s (snd p))));
      [| intros a [_ Ha]; exact Ha | split; assumption].
    intros a [Pa Ba]. pose proof (bk_dispatch a Pa Ba) as X.
    pose proof (dispatch_okc iv flush NI NO WN TOT0 NI32 NO32 a Pa) as [_ A].
    destruct (dispatch iv flush a) as [u a'|a'|rc a']; cbn [apostc] in A; cbn [InflateWbFrame.rkp] in X; cbn [fst snd].
    - split; [exact (proj1 A) | exact X].
    - exact X.
    - exact X.
  Qed.
End Loop.

(** ** the leave keeps the mode and back, or ends in MEM *)
Lemma bk_mb : forall s t, is_mode t = is_mode s -> is_back t = is_back s -> BK s -> BK t.
Proof. intros s t Em Eb B. unfold BK in *. rewrite Em, Eb. exact B. Qed.
Lemma mb_tail : forall flush s c r,
  is_mode (fst (leave_tail flush s c r)) = is_mode s /\ is_back (fst (leave_tail flush s c r)) = is_back s.
Proof. intros flush s c r. rewrite InfcCall.leave_tail_fst. cbv zeta. destruct (_ && _); destruct s; split; reflexivity. Qed.
Lemma mb_core : forall s src e c, is_mode (uw_core s src e c) = is_mode s /\ is_back (uw_core s src e c) = is_back s.
Proof. intros s src e c. destruct (InflateLeave.uw_core_shape s src e c) as (ws & wh & wn & w & ->). destruct s; split; reflexivity. Qed.

Lemma bk_leave : forall ans flush w, BK (w_s w) -> BK (fst (fst (inf_leave_p ans flush w))).
Proof.
  intros ans flush [s c r] B. cbn [w_s] in B. unfold inf_leave_p. rewrite InflateLeave.RESTORE_eq. cbn [w_s w_c w_r].
  assert (BR : BK (iset_bits (iset_hold s (ir_hold r)) (ir_bits r))) by (apply (bk_mb s); [destruct s; reflexivity ..| exact B]).
  set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) in *. clearbody sR.
  destruct (leave_need flush sR _ r); [destruct (is_window_blk sR); [| destruct ans as [[b g]|]] |]; cbn [fst].
  all: try (apply nld_bk; unfold NLD; cbm; split; mlia).
  all: match goal with |- BK (fst (leave_tail ?f ?x ?c0 ?r0)) => destruct (mb_tail f x c0 r0) as [M1 B1] end.
  all: try (match goal with |- context [uw_core ?x ?a ?e ?cp] => destruct (mb_core x a e cp) as [M2 B2] end).
  all: apply (bk_mb sR); [rewrite ?M1, ?M2; try (destruct sR; reflexivity); reflexivity
                         | rewrite ?B1, ?B2; try (destruct sR; reflexivity); reflexivity | exact BR].
Qed.

(** ** THE CALL: one plain inflate step keeps BK, from UIc / WCL *)
Theorem inflate_p_bk_uic : forall iv ans s zc flush, iv_aux iv = true ->
  UIc s -> WCL s -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> BK s ->
  BK (fst (fst (inflate_p iv ans s zc flush))).
Proof.
  intros iv ans s zc flush Haux U W ZC N4 B.
  destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. rewrite Hc. cbn [fst]. exact B.
  - rewrite (InflateCall.inflate_p_W1M iv ans s zc flush Hc).
    pose proof (InflateInvCall.zcall_NI zc ZC) as HNI. pose proof (InflateInvCall.zcall_NO zc ZC) as HNO.
    assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
    pose proof (InfcCall.entryc s zc U ZC N4 W) as PI.
    assert (B0 : BK (w_s (wpad (InflateInvApi.W1M s (icall_of_zcall zc))))).
    { unfold wpad, InflateInvApi.W1M, InflateInvApi.s_entryM. cbn [w_s].
      destruct (is_mode s =? TYPE); [apply nld_bk; unfold NLD; cbm; split; mlia| exact B]. }
    pose proof (inf_loop_bk iv flush _ _ _ _ Haux HNI4 HNO _ PI B0) as X.
    (* [14]                            InflatePad.inf_loop_pad_ex (zlib 1.4 DICT total_in); only the state is read *)
    destruct (InflatePad.inf_loop_pad_ex iv flush (InflateInvApi.W1M s (icall_of_zcall zc))) as (tq & EQ0 & _).
    rewrite EQ0 in X. cbn [fst snd] in X.
    destruct (inf_loop iv flush (InflateInvApi.W1M s (icall_of_zcall zc))) as [stop w'].
    rewrite InflatePad.wpad_eq in X. cbn [fst snd w_s] in X |- *.
    destruct stop as [|rc].
    + apply bk_leave. exact X.
    + cbn [fst]. exact X.
Qed.

(** pc-inflate's statement (         note        item 6), with iv_aux added: the carrier CAR v3 (bk-free) and BKm of the
    entry state give BKm after one plain inflate step. iv_aux is needed, not only iv_16: without it LEN never resets
    back (aux), so a stream in LEN with any back reaches LENEXT with it. The model's ivar_16 has iv_aux = true. *)
Theorem inflate_p_bk : forall iv ans s zc flush, iv_16 iv = true -> iv_aux iv = true ->
  InflateCarDef.CAR s -> InflateCarDef.BKm s -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateCarDef.BKm (fst (fst (inflate_p iv ans s zc flush))).
Proof.
  intros iv ans s zc flush _ Haux C B ZC N4. pose proof C as (U & WC & _).
  assert (WC0 : WCL (iset_head s 0)) by exact WC.
  pose proof (inflate_p_bk_uic iv ans (iset_head s 0) zc flush Haux U WC0 ZC N4 B) as X.
  rewrite InflatePHead.inflate_p_head in X.
  destruct (inflate_p iv ans s zc flush) as [[s' z] a]. cbn [fst] in X |- *. exact X.
Qed.

(* LIA_LEAK firewall (              ): InflateInvKit, loaded above, sets zify's division flag to false; every loader
   of this file gets back the value the arms run with *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
