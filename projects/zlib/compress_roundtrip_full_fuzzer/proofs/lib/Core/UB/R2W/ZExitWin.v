(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of               (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZExitWin — the window algebra of the call exit (       ,           ; Z1 piece (3b))

    [uw_core s src b b] (updatewindow's copy of a call's b output bytes, which end at b in [src]) keeps wsize, makes
    whave [min wsize (whave + b)], and the byte d back is the call's output byte [b - d] for [d <= b], else the old
    window's byte [d - b] back: exactly [hbyte]. NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZHist.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac sred := cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize
       is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode
       is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was
       is_self_blk iset_window iset_wnext iset_whave iset_wsize iset_window_blk iset_total iset_check iset_hold iset_bits
       negb andb orb].

Local Ltac bsolve :=
  repeat match goal with
         | |- context [?x <=? ?y] => destruct (Z.leb_spec x y)
         | |- context [?x <? ?y] => destruct (Z.ltb_spec x y)
         | |- context [?x =? ?y] => destruct (Z.eqb_spec x y)
         end; cbn [andb orb negb]; try lia.

Local Ltac blit := unfold arr_inb; rewrite ?arr_len_blit.

(** the copy step on an existing window ([wsize > 0]) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma uw_core_win : forall s src b,
  0 < is_wsize s < 2 ^ 32 -> arr_len (is_window s) = is_wsize s ->
  0 <= is_wnext s <= is_wsize s -> 0 <= is_whave s <= is_wsize s ->
  (is_whave s < is_wsize s -> is_wnext s = is_whave s) -> 0 <= b < 2 ^ 64 ->
  is_wsize (uw_core s src b b) = is_wsize s
  /\ is_whave (uw_core s src b b) = Z.min (is_wsize s) (is_whave s + b)
  /\ (forall d, 1 <= d <= is_whave (uw_core s src b b) ->
        winbyte (uw_core s src b b) d = if d <=? b then arr_get src (b - d) else winbyte s (d - b)).
Proof.
  intros s src b Hws Hlen Hwn Hwh Hwq Hb.
  set (S := is_wsize s) in *. set (N := is_wnext s) in *. set (H := is_whave s) in *. set (W0 := is_window s) in *.
  unfold uw_core. cbv zeta.
  replace (is_wsize s =? 0) with false by (symmetry; apply Z.eqb_neq; fold S; lia). fold S N H W0.
  destruct (Z.leb_spec S b) as [CA|CB].
  - (* the call's output fills the window *)
    sred. split; [reflexivity|]. split; [lia|].
    intros d Hd. unfold winbyte. sred. fold S.
    replace (0 <? d) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite arr_get_blit. blit. fold S W0. rewrite Hlen.
    replace (d <=? b) with true by (symmetry; apply Z.leb_le; lia).
    bsolve. f_equal. lia.
  - rewrite ?(wrap32_id (S - N)) by lia.
    destruct (Z.ltb_spec b (S - N)) as [D1|D1].
    + (* the output fits after wnext: one blit, no wrap *)
      rewrite ?(wrap32_id (b - b)) by lia. replace (b - b) with 0 by lia. cbn [negb Z.eqb].
      sred. fold S N H W0. rewrite ?(wrap32_id (N + b)) by lia.
      replace (N + b =? S) with false by (symmetry; apply Z.eqb_neq; lia).
      sred. fold S N H W0.
      destruct (Z.ltb_spec H S) as [HL|HL].
      * sred. fold S N H W0. rewrite ?(wrap32_id (H + b)) by lia. split; [reflexivity|]. split; [lia|].
        intros d Hd. unfold winbyte. sred. fold S N H W0. rewrite arr_get_blit. blit. rewrite Hlen.
        specialize (Hwq HL). bsolve; f_equal; lia.
      * sred. fold S N H W0. split; [reflexivity|]. split; [lia|].
        intros d Hd. unfold winbyte. sred. fold S N H W0. rewrite arr_get_blit. blit. rewrite Hlen.
        bsolve; f_equal; lia.
    + rewrite ?(wrap32_id (b - (S - N))) by lia.
      destruct (Z.eqb_spec (b - (S - N)) 0) as [E0|E0].
      * (* the output ends exactly at the window's end: wnext wraps to 0 *)
        cbn [negb]. sred. fold S N H W0. rewrite ?(wrap32_id (N + (S - N))) by lia.
        replace (N + (S - N) =? S) with true by (symmetry; apply Z.eqb_eq; lia). sred. fold S N H W0.
        destruct (Z.ltb_spec H S) as [HL|HL].
        -- sred. fold S N H W0. rewrite ?(wrap32_id (H + (S - N))) by lia. specialize (Hwq HL).
           split; [reflexivity|]. split; [lia|].
           intros d Hd. unfold winbyte. sred. fold S N H W0. rewrite arr_get_blit. blit. rewrite Hlen.
           bsolve; f_equal; lia.
        -- sred. fold S N H W0. split; [reflexivity|]. split; [lia|].
           intros d Hd. unfold winbyte. sred. fold S N H W0. rewrite arr_get_blit. blit. rewrite Hlen.
           bsolve; f_equal; lia.
      * (* the output wraps: the tail lands at 0 *)
        replace (negb (b - (S - N) =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact E0).
        sred. fold S N H W0. split; [reflexivity|].
        split; [destruct (Z.ltb_spec H S) as [HL|HL]; [specialize (Hwq HL)|]; lia|].
        intros d Hd. unfold winbyte. sred. fold S N H W0.
        rewrite arr_get_blit. blit. rewrite arr_get_blit. blit. rewrite Hlen.
        destruct (Z.ltb_spec H S) as [HL|HL]; [specialize (Hwq HL)|]; bsolve; f_equal; lia.
Qed.

(** the copy step on a window not used yet ([wsize = 0]): uw_core first sets [wsize := 2^wbits], [wnext = whave = 0] *)
Lemma uw_core_init : forall s src e c, is_wsize s = 0 -> shl32 1 (is_wbits s) <> 0 ->
  uw_core s src e c = uw_core (iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0) src e c.
Proof.
  intros s src e c H0 H1. unfold uw_core at 1 2. cbv zeta. rewrite H0. cbn [Z.eqb].
  replace (is_wsize (iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0) =? 0) with false
    by (symmetry; apply Z.eqb_neq; exact H1).
  reflexivity.
Qed.

Lemma shl32_1_15 : shl32 1 15 = 32768.
Proof. reflexivity. Qed.

(** [t] differs from [s] only in the nine exit fields *)
Definition PF (s t : inflate_state) : Prop := patch s t = t.

Lemma patch_patch : forall s t u, patch (patch s t) u = patch s u.
Proof. intros [] [] []. reflexivity. Qed.
Lemma PF_refl : forall s, PF s s.
Proof. intros s. apply patch_self. Qed.
Lemma PF_trans : forall s t u, PF s t -> PF t u -> PF s u.
Proof. intros s t u H1 H2. unfold PF in *. rewrite <- (patch_patch s t u). rewrite H1. exact H2. Qed.
Lemma PF_mode : forall s t m, PF s t -> PF (iset_mode s m) (iset_mode t m).
Proof. intros s t m H. unfold PF in *. rewrite <- H at 2. destruct s, t. reflexivity. Qed.
Lemma PF_is_mode : forall s t, PF s t -> is_mode t = is_mode s.
Proof. intros s t H. unfold PF in H. rewrite <- H. destruct s, t. reflexivity. Qed.
Lemma PF_is_flags : forall s t, PF s t -> is_flags t = is_flags s.
Proof. intros s t H. unfold PF in H. rewrite <- H. destruct s, t. reflexivity. Qed.
Lemma PF_is_wrap : forall s t, PF s t -> is_wrap t = is_wrap s.
Proof. intros s t H. unfold PF in H. rewrite <- H. destruct s, t. reflexivity. Qed.
Lemma PF_is_wbits : forall s t, PF s t -> is_wbits t = is_wbits s.
Proof. intros s t H. unfold PF in H. rewrite <- H. destruct s, t. reflexivity. Qed.

End RtBudS.
Local Ltac pf_brute :=
  unfold PF, patch; cbv zeta;
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end); reflexivity.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** [uw_core] sets only fields that [PF] does not compare *)
Local Lemma PF_if : forall s (b : bool) x y, PF s x -> PF s y -> PF s (if b then x else y).
Proof. intros s []; auto. Qed.
Local Lemma PF_window : forall s t v, PF s t -> PF s (iset_window t v).
Proof. intros s t v H. unfold PF in *. rewrite <- H at 2. destruct s, t. reflexivity. Qed.
Local Lemma PF_wsize : forall s t v, PF s t -> PF s (iset_wsize t v).
Proof. intros s t v H. unfold PF in *. rewrite <- H at 2. destruct s, t. reflexivity. Qed.
Local Lemma PF_wnext : forall s t v, PF s t -> PF s (iset_wnext t v).
Proof. intros s t v H. unfold PF in *. rewrite <- H at 2. destruct s, t. reflexivity. Qed.
Local Lemma PF_whave : forall s t v, PF s t -> PF s (iset_whave t v).
Proof. intros s t v H. unfold PF in *. rewrite <- H at 2. destruct s, t. reflexivity. Qed.
Lemma uw_core_PF : forall s src e c, PF s (uw_core s src e c).
Proof.
  intros s src e c. unfold uw_core. cbv zeta.
  repeat lazymatch goal with
    | |- PF _ (if _ then _ else _) => apply PF_if
    | |- PF _ (iset_window _ _) => apply PF_window
    | |- PF _ (iset_wsize _ _) => apply PF_wsize
    | |- PF _ (iset_wnext _ _) => apply PF_wnext
    | |- PF _ (iset_whave _ _) => apply PF_whave
    end; apply PF_refl.
Qed.
Lemma uw_fresh_PF : forall s b g, PF s (uw_fresh s b g).
Proof. intros [] b g. unfold uw_fresh. pf_brute. Qed.
Lemma restore_PF : forall w, PF (w_s w) (w_s (RESTORE w)).
Proof. intros [[] c r]. unfold RESTORE. cbv zeta. pf_brute. Qed.
Lemma leave_tail_PF : forall fl s c r, PF s (fst (leave_tail fl s c r)).
Proof. intros fl [] c r. unfold leave_tail. cbv zeta. pf_brute. Qed.

End RtBudS.
