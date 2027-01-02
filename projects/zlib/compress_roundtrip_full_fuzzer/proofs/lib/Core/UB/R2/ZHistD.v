(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistD — layer 2: LIT, and the arms that compose (pc-inflate,           ; Z1's S2) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMono.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZArmsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZArmsH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZArmsI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZHist.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZHistA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZHistB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZHistC.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** A write at index [i >= b] leaves the first [b] bytes alone. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
(* [lia] need not look for quotients in this file. *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma slice_set_above : forall (a : arr) i v b, b <= i -> 0 <= b ->
  arr_slice (arr_set a i v) 0 b = arr_slice a 0 b.
Proof.
  intros a i v b Hi Hb. apply arr_slice_agree; [lia|]. intros j Hj. rewrite arr_get_set.
  destruct ((i =? j) && arr_inb a i) eqn:E; [|reflexivity].
  apply andb_true_iff in E. destruct E as [E _]. apply Z.eqb_eq in E. lia.
Qed.

Lemma is_length_patch : forall s t, is_length (patch s t) = is_length s.
Proof. reflexivity. Qed.

Lemma LockH_LIT : LockH T3 arm_LIT.
Proof.
  intros a b y u R _. pose proof R as R'.
  destruct R' as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  unfold arm_LIT. cbv [abind gr gs uc ur set_mode us aleave aret]. rewrite Rlf.
  destruct (Z.eqb_spec (ir_left (w_r u)) 0) as [L0|L0].
  { split; [|split].
    - intros x y1 E. discriminate E.
    - intros rc y1 E. discriminate E.
    - intros y1 E. injection E as <-. exists u. split; [reflexivity | exact R]. }
  split; [|split].
  2: { intros rc y1 E. discriminate E. }
  2: { intros y1 E. discriminate E. }
  intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
  assert (El : is_length (w_s y) = is_length (w_s u)) by (rewrite Rs; reflexivity).
  constructor; cbn [w_s w_c w_r wset_s wset_c wset_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out
                    ir_ret irset_put irset_left ic_input ic_outbuf ic_msg ic_total_out icset_outbuf];
    try assumption.
  all: first
    [ (rewrite Rs at 1; reflexivity)
    | (rewrite Rpt; lia)
    | (intros j Hj; rewrite !arr_get_set; unfold arr_inb; rewrite Rol, Rpt, El, Rob by exact Hj;
       replace (ir_put (w_r u) - b =? j) with (ir_put (w_r u) =? j + b) by
         (destruct (Z.eqb_spec (ir_put (w_r u) - b) j); destruct (Z.eqb_spec (ir_put (w_r u)) (j + b)); lia);
       replace (0 <=? ir_put (w_r u) - b) with (0 <=? ir_put (w_r u)) by
         (destruct (Z.leb_spec 0 (ir_put (w_r u) - b)); destruct (Z.leb_spec 0 (ir_put (w_r u))); lia);
       replace (ir_put (w_r u) - b <? arr_len (ic_outbuf (w_c u)) - b)
         with (ir_put (w_r u) <? arr_len (ic_outbuf (w_c u))) by
         (destruct (Z.ltb_spec (ir_put (w_r u) - b) (arr_len (ic_outbuf (w_c u)) - b));
          destruct (Z.ltb_spec (ir_put (w_r u)) (arr_len (ic_outbuf (w_c u)))); lia);
       reflexivity)
    | (rewrite !arr_len_set; exact Rol)
    | (rewrite Rlf; reflexivity)
    | (intros d Hd; change (is_whave (iset_mode (w_s y) LEN)) with (is_whave (w_s y)) in Hd;
       change (winbyte (iset_mode (w_s y) LEN) d) with (winbyte (w_s y) d);
       rewrite Rwi by exact Hd; unfold hbyte; cbn [w_c w_s wset_s wset_c wset_r ic_outbuf icset_outbuf];
       destruct (Z.leb_spec d b); [|reflexivity]; rewrite arr_get_set;
       destruct ((ir_put (w_r u) =? b - d) && arr_inb (ic_outbuf (w_c u)) (ir_put (w_r u))) eqn:E; [|reflexivity];
       apply andb_true_iff in E; destruct E as [E _]; apply Z.eqb_eq in E; lia)
    | (change (is_check (iset_mode (w_s y) LEN)) with (is_check (w_s y));
       rewrite Rck; rewrite slice_set_above by lia; reflexivity)
    | (destruct Rnh as (N1 & N2 & N3); split; [lia | split; [lia | apply wrap32_range]])
    | lia ].
Qed.

Lemma LockH_TYPE : forall iv fl, LockH T3 (arm_TYPE iv fl).
Proof. intros iv fl. unfold arm_TYPE. apply LockH_if; [apply LockH_leave | apply LockH_TYPEDO]. Qed.

Lemma LockH_DONE : LockH T3 arm_DONE.
Proof. unfold arm_DONE. lockh. Qed.

Lemma LockH_BAD : LockH T3 arm_BAD.
Proof. unfold arm_BAD. lockh. Qed.

Lemma LockH_MEM : LockH T3 arm_MEM.
Proof. unfold arm_MEM. lockh. Qed.

Lemma LockH_SYNC : LockH T3 arm_SYNC.
Proof. unfold arm_SYNC. lockh. Qed.

(** A blit at [p >= b] leaves the first [b] bytes alone. *)
Lemma slice_blit_above : forall (dst src : arr) p q n b, b <= p -> 0 <= b ->
  arr_slice (arr_blit dst p src q n) 0 b = arr_slice dst 0 b.
Proof.
  intros dst src p q n b Hp Hb. apply arr_slice_agree; [lia|]. intros j Hj. rewrite arr_get_blit.
  destruct (Z.leb_spec p j); [lia|]. reflexivity.
Qed.

Lemma whave_len : forall s v, is_whave (iset_length s v) = is_whave s.
Proof. reflexivity. Qed.
Lemma winbyte_len : forall s v d, winbyte (iset_length s v) d = winbyte s d.
Proof. reflexivity. Qed.
Lemma check_len : forall s v, is_check (iset_length s v) = is_check s.
Proof. reflexivity. Qed.

(** COPY, from a state whose length is not negative (STORED sets it from 16 bits;        's COPY clause). *)
Lemma LockH_COPY : LockH (fun _ _ y => 0 <= is_length (w_s y)) arm_COPY.
Proof.
  intros a b y u R HL. cbv beta in HL. pose proof R as R'.
  destruct R' as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  destruct Rnh as (N1 & N2 & N3).
  assert (El : is_length (w_s y) = is_length (w_s u)) by (rewrite Rs; reflexivity).
  unfold arm_COPY. cbv [abind gr gs uc ur set_mode us aleave aret]. cbv zeta. rewrite El.
  destruct (negb (is_length (w_s u) =? 0)); cbv beta iota; rewrite ?Rhv, ?Rlf.
  2: { split; [|split].
       - intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
         constructor; cbn [w_s w_c w_r wset_s]; try assumption;
           first [ (rewrite Rs at 1; reflexivity)
                 | (intros d Hd; change (is_whave (iset_mode (w_s y) TYPE)) with (is_whave (w_s y)) in Hd;
                    change (winbyte (iset_mode (w_s y) TYPE) d) with (winbyte (w_s y) d); rewrite Rwi by exact Hd;
                    reflexivity)
                 | (change (is_check (iset_mode (w_s y) TYPE)) with (is_check (w_s y)); rewrite Rck; reflexivity)
                 | (split; [exact N1 | split; [exact N2 | exact N3]]) ].
       - intros rc y1 E. discriminate E.
       - intros y1 E. discriminate E. }
  set (c := if ir_left (w_r u) <? (if ir_have (w_r u) <? is_length (w_s u) then ir_have (w_r u) else is_length (w_s u))
            then ir_left (w_r u)
            else (if ir_have (w_r u) <? is_length (w_s u) then ir_have (w_r u) else is_length (w_s u))).
  assert (Hc : 0 <= c <= ir_have (w_r u) /\ c <= ir_left (w_r u)).
  { unfold c. destruct (Z.ltb_spec (ir_have (w_r u)) (is_length (w_s u))) as [H1|H1]; cbv beta iota;
      [ destruct (Z.ltb_spec (ir_left (w_r u)) (ir_have (w_r u)))
      | destruct (Z.ltb_spec (ir_left (w_r u)) (is_length (w_s u))) ]; cbv beta iota; lia. }
  destruct (Z.eqb_spec c 0) as [C0|C0].
  { split; [|split].
    - intros x y1 E. discriminate E.
    - intros rc y1 E. discriminate E.
    - intros y1 E. injection E as <-. exists u. split; [reflexivity | exact R]. }
  split; [|split].
  2: { intros rc y1 E. discriminate E. }
  2: { intros y1 E. discriminate E. }
  intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
  constructor; cbn [w_s w_c w_r wset_s wset_c wset_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
                    irset_put irset_left irset_next irset_have ic_input ic_outbuf ic_msg ic_total_out icset_outbuf];
    try assumption.
  all: first
    [ (rewrite El; rewrite Rs at 1; reflexivity)
    | lia
    | (rewrite Rhv; reflexivity)
    | (rewrite Rlf; reflexivity)
    | (intros i Hi; apply Rip; rewrite ?wrap32_id in Hi by lia; lia)
    | (intros j Hj; rewrite !arr_get_blit; unfold arr_inb; rewrite Rpt, Rol;
       repeat match goal with
              | |- context [?x <=? ?y] => destruct (Z.leb_spec x y)
              | |- context [?x <? ?y] => destruct (Z.ltb_spec x y)
              end; cbn [andb]; try lia;
       first [ (rewrite Rip by lia; f_equal; lia) | (apply Rob; lia) ])
    | (rewrite !arr_len_blit; exact Rol)
    | (intros d Hd; rewrite whave_len in Hd; rewrite winbyte_len, Rwi by exact Hd; unfold hbyte;
       cbn [w_c w_s wset_s wset_c wset_r ic_outbuf icset_outbuf];
       destruct (Z.leb_spec d b); [|rewrite winbyte_len; reflexivity];
       rewrite arr_get_blit; destruct (Z.leb_spec (ir_put (w_r u)) (b - d)); [lia | reflexivity])
    | (rewrite check_len, Rck, slice_blit_above by lia; reflexivity)
    | (split; [lia | split; [apply wrap32_range | apply (proj1 (wrap32_range _))]]) ].
Qed.

End RtBudS.
