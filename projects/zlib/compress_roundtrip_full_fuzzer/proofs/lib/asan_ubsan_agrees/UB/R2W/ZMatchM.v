(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2W.ZMatchM — MATCH's trips, as MATCH-only steps (pc-inflate,           ; I4a). NEW.

    [MSteps iv fl w w']: [w'] is reached from [w] by trips each taken at mode MATCH. [mfull_exM] and [mgen_exM] are
    R2's [UB.R2.ZMatchRun.mfull_ex] and [UB.R2.ZMatchG2.mgen_ex], copied verbatim (by                  ) and changed only to also
    return the MSteps of the run they build. The layer-2 stutter ([R2W.ZHistRM.Rel2]) records its extra trips as
    MSteps, so the states it skips are at MATCH with the offset kept (the call-to-call distance bound needs them). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchFull.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchSrc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchSh.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchChunk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchG2.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Inductive MSteps (iv : ivariant) (fl : Z) : iw -> iw -> Prop :=
| MS_refl : forall v, MSteps iv fl v v
| MS_step : forall v v1 v', is_mode (w_s v) = MATCH -> dispatch iv fl v = ARun tt v1 -> MSteps iv fl v1 v' ->
    MSteps iv fl v v'.

Lemma MSteps_Steps : forall iv fl v v', MSteps iv fl v v' -> Steps iv fl v v'.
Proof.
  intros iv fl v v' H. induction H as [v | v v1 v' Hm Ed _ IH]; [apply St_refl | exact (St_step _ _ _ _ _ Ed IH)].
Qed.

Theorem mfull_exM : forall iv fl w, MPre w -> exists w', mfull iv fl w w' /\ MSteps iv fl w w'.
Proof.
  intros iv fl.
  assert (G : forall n w, MPre w -> (Z.to_nat (is_length (w_s w)) < n)%nat ->
    exists w', mfull iv fl w w' /\ MSteps iv fl w w').
  2: { intros w H. apply (G (S (Z.to_nat (is_length (w_s w)))) w H). lia. }
  induction n as [|n IH]; intros w H Hn; [lia|].
  destruct H as (Hm & Ho & Ho2 & HL & HL2 & Hc & Hp & Hout & Hwn & Hwh & Hlen).
  set (o := is_offset (w_s w)) in *. set (p := ir_put (w_r w)) in *. set (L := is_length (w_s w)) in *.
  assert (Ecw : (ir_out (w_r w) - ir_left (w_r w)) = p) by (rewrite Hc; try apply wrap32_id; lia).
  (* the source *)
  assert (Hfc : exists from cp, match_fc iv (w_s w) p p = Some (from, cp) /\ 1 <= cp <= L).
  { unfold match_fc. cbv zeta. fold o. fold L.
    destruct (Z.ltb_spec p o) as [Lt|Ge]; cbv beta iota.
    - rewrite ?(wrap32_id (o - p)) by lia.
      replace ((is_whave (w_s w) <? o - p) && (if iv_aux iv then negb (is_sane (w_s w) =? 0) else true)) with false
        by (destruct (Z.ltb_spec (is_whave (w_s w)) (o - p)); [lia | reflexivity]).
      cbv beta iota. destruct (Z.ltb_spec (is_wnext (w_s w)) (o - p)) as [W|W]; cbv beta iota.
      + rewrite ?(wrap32_id (o - p - is_wnext (w_s w))) by lia. do 2 eexists. split; [reflexivity|].
        destruct (Z.ltb_spec L (o - p - is_wnext (w_s w))); lia.
      + do 2 eexists. split; [reflexivity|]. destruct (Z.ltb_spec L (o - p)); lia.
    - do 2 eexists. split; [reflexivity | lia]. }
  destruct Hfc as (from & cp & Hfc & Hcp).
  set (c := Z.min (ir_left (w_r w)) cp).
  assert (Hc1 : 1 <= c <= L) by (unfold c; lia).
  assert (Ed : dispatch iv fl w = ARun tt (match_res w from c)).
  { rewrite dispatch_MATCH by exact Hm. apply arm_MATCH_run; [lia | rewrite Ecw; exact Hfc | unfold c; lia]. }
  pose proof (chunk_wr iv w from cp c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hfc ltac:(lia) ltac:(lia)) as Wr.
  fold o p in Wr.
  set (w1 := match_res w from c) in *.
  assert (Ec1 : w_c w1 = icset_outbuf (w_c w) (fst (fst (mc_nat (Z.to_nat c) (is_window (w_s w)) (ic_outbuf (w_c w)) p from))))
    by (apply mr_c).
  assert (Er1 : w_r w1 = irset_put (irset_left (w_r w) ((ir_left (w_r w) - c)))
                           (snd (fst (mc_nat (Z.to_nat c) (is_window (w_s w)) (ic_outbuf (w_c w)) p from))))
    by (apply mr_r).
  assert (Pp1 : ir_put (w_r w1) = p + c) by (rewrite Er1, ir_put_put, mc_nat_pos; rewrite Z2Nat.id by lia; reflexivity).
  assert (Pl1 : ir_left (w_r w1) = ir_left (w_r w) - c) by (rewrite Er1, ir_left_put, ir_left_left; try apply wrap32_id; lia).
  assert (Po1 : ir_out (w_r w1) = ir_out (w_r w)) by (rewrite Er1, ir_out_put, ir_out_left; reflexivity).
  assert (Ob1 : ic_outbuf (w_c w1) = fst (fst (mc_nat (Z.to_nat c) (is_window (w_s w)) (ic_outbuf (w_c w)) p from)))
    by (rewrite Ec1; reflexivity).
  destruct (Z.eq_dec c L) as [EqL|NeL].
  - (* the last chunk *)
    exists w1. split; [| exact (MS_step iv fl w w1 w1 Hm Ed (MS_refl iv fl w1))].
    assert (Es1 : is_mode (w_s w1) = LEN /\ is_length (w_s w1) = 0).
    { unfold w1. rewrite mr_s. rewrite is_length_set. rewrite EqL, Z.sub_diag. cbn. split; reflexivity. }
    destruct Wr as (W1 & W2 & W3). split; [exact (Steps_one _ _ _ _ Ed)|]. split; [exact (proj1 Es1)|].
    split; [exact (proj2 Es1)|]. split; [rewrite Pp1; fold p; fold L; lia|].
    split; [rewrite Pl1; fold L; lia|]. split; [|split; [|split; [|split; [|split]]]].
    + intros i Hi. rewrite Ob1. apply W1. fold L in Hi. lia.
    + intros j Hj. rewrite Ob1. apply W2. fold p L in Hj. lia.
    + unfold w1. rewrite mr_s. rewrite is_length_set. rewrite EqL, Z.sub_diag. reflexivity.
    + rewrite Ec1. reflexivity.
    + rewrite Er1. unfold RegFr. repeat split.
    + rewrite Ob1. exact W3.
  - (* a chunk, then the rest by induction *)
    assert (Es1 : w_s w1 = iset_length (w_s w) (L - c)) by (apply mr_s_lt; lia).
    assert (Pre1 : MPre w1).
    { unfold MPre. rewrite Es1, Pp1, Pl1, Po1. cbn [is_mode is_offset is_length is_wnext is_whave].
      change (is_mode (iset_length (w_s w) (L - c))) with (is_mode (w_s w)).
      change (is_offset (iset_length (w_s w) (L - c))) with o.
      change (is_whave (iset_length (w_s w) (L - c))) with (is_whave (w_s w)).
      change (is_wnext (iset_length (w_s w) (L - c))) with (is_wnext (w_s w)).
      rewrite is_length_set. rewrite Ob1, mc_nat_len.
      repeat split; try lia. }
    assert (Hn1 : (Z.to_nat (is_length (w_s w1)) < n)%nat) by (rewrite Es1, is_length_set; lia).
    destruct (IH w1 Pre1 Hn1) as (w' & (S' & M' & L' & P' & Lf' & B' & U' & Fs' & Fc' & Fr' & Ln') & MS').
    assert (Fr1 : RegFr (w_r w) (w_r w1)) by (rewrite Er1; unfold RegFr; repeat split).
    rewrite Es1, is_length_set, Pp1, Pl1 in *.
    exists w'. split; [| exact (MS_step iv fl w w1 w' Hm Ed MS')]. destruct Wr as (W1 & W2 & W3).
    assert (Hh : forall k, 1 <= k -> hist w1 k = if k <=? c then lzb w o (c - k) else hist w (k - c)).
    { apply (hist_after w w1 o c); [lia | lia | exact Pp1 | rewrite Ob1; split; [exact W1 | split; [exact W2 | exact W3]] |].
      intros d. rewrite Es1. reflexivity. }
    assert (Eo1 : is_offset (w_s w1) = o) by (rewrite Es1; reflexivity).
    split; [exact (St_step _ _ _ _ _ Ed S')|]. split; [exact M'|]. split; [exact L'|].
    split; [fold L; lia|]. split; [fold L; lia|]. split; [|split; [|split; [|split; [|split]]]].
    6: { rewrite Ln', Ob1. exact W3. }
    3: { rewrite Fs'. reflexivity. }
    3: { rewrite Fc', Ec1. reflexivity. }
    3: { destruct Fr1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7). destruct Fr' as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
         unfold RegFr. rewrite B1, B2, B3, B4, B5, B6, B7. repeat split; assumption. }
    + intros i Hi. fold L in Hi. fold p. fold o. destruct (Z.ltb_spec i c) as [Ic|Ic].
      * rewrite U' by lia. rewrite Ob1. apply W1. lia.
      * replace (p + i) with (p + c + (i - c)) by lia. rewrite B' by lia. change (is_offset (iset_length (w_s w) (L - c))) with o.
        rewrite (lzb_shift w w1 o c) by (lia || exact Hh). f_equal. lia.
    + intros j Hj. fold p L in Hj. rewrite U' by lia. rewrite Ob1. apply W2. lia.
Qed.

Theorem mgen_exM : forall iv fl w, GPre w -> exists w', mgen iv fl w w' /\ MSteps iv fl w w'.
Proof.
  intros iv fl.
  assert (G : forall n w, GPre w -> (Z.to_nat (is_length (w_s w)) < n)%nat ->
    exists w', mgen iv fl w w' /\ MSteps iv fl w w').
  2: { intros w H. apply (G (S (Z.to_nat (is_length (w_s w)))) w H). lia. }
  induction n as [|n IH]; intros w H Hn; [lia|].
  destruct H as (Hm & Ho & Ho2 & HL & Hl0 & Hc & Hp & Hout & Hwn & Hwh & Hlen).
  destruct (Z.eq_dec (ir_left (w_r w)) 0) as [Z0|NZ].
  { (* no room: nothing is copied *)
    exists w. split; [| exact (MS_refl iv fl w)]. unfold mgen. cbv zeta. rewrite Z0.
    replace (Z.min (is_length (w_s w)) 0) with 0 by lia.
    destruct (Z.leb_spec (is_length (w_s w)) 0) as [Le|Gt]; [lia|].
    split; [apply St_refl|]. split; [rewrite Z.sub_0_r, iset_length_self; reflexivity|].
    split; [lia|]. split; [lia|]. split; [intros i Hi; lia|]. split; [intros j _; reflexivity|].
    split; [rewrite icset_outbuf_self; reflexivity|]. split; [unfold RegFr; repeat split | reflexivity]. }
  set (o := is_offset (w_s w)) in *. set (p := ir_put (w_r w)) in *. set (L := is_length (w_s w)) in *.
  assert (Ecw : (ir_out (w_r w) - ir_left (w_r w)) = p) by (rewrite Hc; try apply wrap32_id; lia).
  assert (Hfc : exists from cp, match_fc iv (w_s w) p p = Some (from, cp) /\ 1 <= cp <= L).
  { unfold match_fc. cbv zeta. fold o. fold L.
    destruct (Z.ltb_spec p o) as [Lt|Ge]; cbv beta iota.
    - rewrite ?(wrap32_id (o - p)) by lia.
      replace ((is_whave (w_s w) <? o - p) && (if iv_aux iv then negb (is_sane (w_s w) =? 0) else true)) with false
        by (destruct (Z.ltb_spec (is_whave (w_s w)) (o - p)); [lia | reflexivity]).
      cbv beta iota. destruct (Z.ltb_spec (is_wnext (w_s w)) (o - p)) as [W|W]; cbv beta iota.
      + rewrite ?(wrap32_id (o - p - is_wnext (w_s w))) by lia. do 2 eexists. split; [reflexivity|].
        destruct (Z.ltb_spec L (o - p - is_wnext (w_s w))); lia.
      + do 2 eexists. split; [reflexivity|]. destruct (Z.ltb_spec L (o - p)); lia.
    - do 2 eexists. split; [reflexivity | lia]. }
  destruct Hfc as (from & cp & Hfc & Hcp).
  set (c := Z.min (ir_left (w_r w)) cp).
  assert (Hc1 : 1 <= c <= L /\ c <= ir_left (w_r w)) by (unfold c; lia).
  assert (Ed : dispatch iv fl w = ARun tt (match_res w from c)).
  { rewrite dispatch_MATCH by exact Hm. apply arm_MATCH_run; [lia | rewrite Ecw; exact Hfc | unfold c; lia]. }
  pose proof (chunk_wr iv w from cp c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hfc ltac:(lia) ltac:(lia)) as Wr.
  fold o p in Wr.
  set (w1 := match_res w from c) in *.
  assert (Ec1 : w_c w1 = icset_outbuf (w_c w) (fst (fst (mc_nat (Z.to_nat c) (is_window (w_s w)) (ic_outbuf (w_c w)) p from))))
    by (apply mr_c).
  assert (Er1 : w_r w1 = irset_put (irset_left (w_r w) ((ir_left (w_r w) - c)))
                           (snd (fst (mc_nat (Z.to_nat c) (is_window (w_s w)) (ic_outbuf (w_c w)) p from))))
    by (apply mr_r).
  assert (Pp1 : ir_put (w_r w1) = p + c) by (rewrite Er1, ir_put_put, mc_nat_pos; rewrite Z2Nat.id by lia; reflexivity).
  assert (Pl1 : ir_left (w_r w1) = ir_left (w_r w) - c) by (rewrite Er1, ir_left_put, ir_left_left; try apply wrap32_id; lia).
  assert (Po1 : ir_out (w_r w1) = ir_out (w_r w)) by (rewrite Er1, ir_out_put, ir_out_left; reflexivity).
  assert (Ob1 : ic_outbuf (w_c w1) = fst (fst (mc_nat (Z.to_nat c) (is_window (w_s w)) (ic_outbuf (w_c w)) p from)))
    by (rewrite Ec1; reflexivity).
  assert (Fr1 : RegFr (w_r w) (w_r w1)) by (rewrite Er1; unfold RegFr; repeat split).
  destruct Wr as (W1 & W2 & W3).
  destruct (Z.eq_dec c L) as [EqL|NeL].
  - (* the match ends in this trip *)
    exists w1. split; [| exact (MS_step iv fl w w1 w1 Hm Ed (MS_refl iv fl w1))]. unfold mgen. cbv zeta. fold L. fold p.
    destruct (Z.leb_spec L (ir_left (w_r w))) as [Le|Gt]; [|lia].
    replace (Z.min L (ir_left (w_r w))) with c by (unfold c; lia).
    split; [exact (Steps_one _ _ _ _ Ed)|].
    split; [unfold w1; rewrite mr_s, is_length_set; fold L; rewrite EqL, Z.sub_diag; reflexivity|].
    split; [exact Pp1|]. split; [exact Pl1|].
    split; [intros i Hi; rewrite Ob1; apply W1; lia|]. split; [intros j Hj; rewrite Ob1; apply W2; lia|].
    split; [rewrite Ec1; reflexivity|]. split; [exact Fr1 | rewrite Ob1; exact W3].
  - destruct (Z.eq_dec c (ir_left (w_r w))) as [EqR|NeR].
    + (* the room runs out in this trip *)
      exists w1. split; [| exact (MS_step iv fl w w1 w1 Hm Ed (MS_refl iv fl w1))]. unfold mgen. cbv zeta. fold L. fold p.
      destruct (Z.leb_spec L (ir_left (w_r w))) as [Le|Gt]; [lia|].
      replace (Z.min L (ir_left (w_r w))) with c by (unfold c; lia).
      split; [exact (Steps_one _ _ _ _ Ed)|].
      split; [unfold w1; apply mr_s_lt; lia|].
      split; [exact Pp1|]. split; [exact Pl1|].
      split; [intros i Hi; rewrite Ob1; apply W1; lia|]. split; [intros j Hj; rewrite Ob1; apply W2; lia|].
      split; [rewrite Ec1; reflexivity|]. split; [exact Fr1 | rewrite Ob1; exact W3].
    + (* a chunk, then the rest by induction *)
      assert (Es1 : w_s w1 = iset_length (w_s w) (L - c)) by (apply mr_s_lt; lia).
      assert (Pre1 : GPre w1).
      { unfold GPre. rewrite Es1, Pp1, Pl1, Po1.
        change (is_mode (iset_length (w_s w) (L - c))) with (is_mode (w_s w)).
        change (is_offset (iset_length (w_s w) (L - c))) with o.
        change (is_whave (iset_length (w_s w) (L - c))) with (is_whave (w_s w)).
        change (is_wnext (iset_length (w_s w) (L - c))) with (is_wnext (w_s w)).
        rewrite is_length_set. rewrite Ob1, mc_nat_len.
        repeat split; try lia. }
      assert (Hn1 : (Z.to_nat (is_length (w_s w1)) < n)%nat) by (rewrite Es1, is_length_set; lia).
      destruct (IH w1 Pre1 Hn1) as (w' & (S' & Fs' & P' & Lf' & B' & U' & Fc' & Fr' & Ln') & MS').
      cbv zeta in Fs', P', Lf', B', U'.
      assert (Hh : forall k, 1 <= k -> hist w1 k = if k <=? c then lzb w o (c - k) else hist w (k - c)).
      { apply (hist_after w w1 o c); [lia | lia | exact Pp1 | rewrite Ob1; split; [exact W1 | split; [exact W2 | exact W3]] |].
        intros d. rewrite Es1. reflexivity. }
      rewrite Es1, is_length_set, Pp1, Pl1 in *.
      change (is_offset (iset_length (w_s w) (L - c))) with o in B'.
      exists w'. split; [| exact (MS_step iv fl w w1 w' Hm Ed MS')]. unfold mgen. cbv zeta. fold L. fold p.
      replace (Z.min L (ir_left (w_r w))) with (c + Z.min (L - c) (ir_left (w_r w) - c)) by lia.
      split; [exact (St_step _ _ _ _ _ Ed S')|].
      split.
      { rewrite Fs'. destruct (Z.leb_spec (L - c) (ir_left (w_r w) - c));
          destruct (Z.leb_spec L (ir_left (w_r w))); try lia; [reflexivity|].
        rewrite iset_length_twice. f_equal. lia. }
      split; [lia|]. split; [lia|]. split; [|split; [|split; [|split]]].
      * intros i Hi. destruct (Z.ltb_spec i c) as [Ic|Ic].
        -- rewrite U' by lia. rewrite Ob1. apply W1. lia.
        -- replace (p + i) with (p + c + (i - c)) by lia. rewrite B' by lia.
           rewrite (lzb_shift w w1 o c) by (lia || exact Hh). f_equal. lia.
      * intros j Hj. rewrite U' by lia. rewrite Ob1. apply W2. lia.
      * rewrite Fc', Ec1. reflexivity.
      * destruct Fr1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7). destruct Fr' as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
        unfold RegFr. rewrite B1, B2, B3, B4, B5, B6, B7. repeat split; assumption.
      * rewrite Ln', Ob1. exact W3.
Qed.

End RtBudS.
