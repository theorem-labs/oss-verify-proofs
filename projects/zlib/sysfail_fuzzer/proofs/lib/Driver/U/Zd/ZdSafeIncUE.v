(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6x_G Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_E8M Defl6x_1 Defl6x_1E Defl6x_2 Defl6x_2E Defl6x_T Defl6x_T0 Defl6x_T0E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6x_TE DeflStored6u_3 DeflStored6u_3E DeflStored6u_4 DeflStored6u_4E DeflStored6u_5 DeflStored6u_5E DeflStored6u_6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_6E DeflStored6u_7 DeflStored6u_7E DeflStored6u_9 DeflStored6u_9E DeflStored6u_A DeflStored6u_AE DeflStored6u_B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_BE FlushPend6u FlushPend6uE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflTopU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflInst6x DeflInst6xE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLib2DU ZdLib2DUE ZdLib3DU ZdLib3DUE.
Open Scope Z_scope.

Local Ltac zsu_pred := cbv delta [
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_2E.HIE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_2.HI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_2E.SIE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_2.SI
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T0E.hpreE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T0.hpre OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T0E.hstr_okxE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T0.hstr_okx
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T0E.hstxE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T0.hstx OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3E.lboundsE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.lbounds
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3E.lpreE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.lpre OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3E.trip_preE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.trip_pre
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_5E.UPREE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_5.UPRE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_AE.MPREE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_A.MPRE
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_BE.SPREE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_B.SPRE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.FlushPend6uE.fp_preE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.FlushPend6u.fp_pre
  ].

 
Lemma zsu_fe_0 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_1.nul_len = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_1E.nul_lenE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_1.nul_len, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_1E.nul_lenE. reflexivity. Qed.
Lemma zsu_fe_1 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hbrk = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3E.hbrkE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hbrk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3E.hbrkE. reflexivity. Qed.
Lemma zsu_fe_2 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hlast = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3E.hlastE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hlast, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3E.hlastE. reflexivity. Qed.
Lemma zsu_fe_3 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hstop = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3E.hstopE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hstop, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3E.hstopE. rewrite ?zsu_fe_1. reflexivity. Qed.
Lemma zsu_fe_4 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.strip = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3E.stripE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.strip, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3E.stripE. reflexivity. Qed.
Lemma zsu_fe_5 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_4.e10_ret = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_4E.e10_retE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_4.e10_ret, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_4E.e10_retE. reflexivity. Qed.
Lemma zsu_fe_6 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_4.e3_st = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_4E.e3_stE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_4.e3_st, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_4E.e3_stE. reflexivity. Qed.
Lemma zsu_fe_7 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_4.e9_st = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_4E.e9_stE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_4.e9_st, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_4E.e9_stE. reflexivity. Qed.
Lemma zsu_fe_8 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_6.m3_have = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_6E.m3_haveE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_6.m3_have, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_6E.m3_haveE. reflexivity. Qed.
Lemma zsu_fe_9 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_6.mhave = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_6E.mhaveE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_6.mhave, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_6E.mhaveE. reflexivity. Qed.
Lemma zsu_fe_10 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_7.m6_hh = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_7E.m6_hhE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_7.m6_hh, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_7E.m6_hhE. reflexivity. Qed.
Lemma zsu_fe_11 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_7.m6_h = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_7E.m6_hE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_7.m6_h, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_7E.m6_hE. rewrite ?zsu_fe_10. reflexivity. Qed.
Lemma zsu_fe_12 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9.FLEFT = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9E.FLEFTE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9.FLEFT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9E.FLEFTE. reflexivity. Qed.
Lemma zsu_fe_13 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9.FCOND = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9E.FCONDE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9.FCOND, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9E.FCONDE. rewrite ?zsu_fe_11, ?zsu_fe_12. reflexivity. Qed.
Lemma zsu_fe_14 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9.FLEN = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9E.FLENE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9.FLEN, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9E.FLENE. rewrite ?zsu_fe_11, ?zsu_fe_12. reflexivity. Qed.
Lemma zsu_fe_15 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9.FLAST = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9E.FLASTE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9.FLAST, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9E.FLASTE. rewrite ?zsu_fe_12, ?zsu_fe_14. reflexivity. Qed.
Lemma zsu_fe_16 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9.FTSB = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9E.FTSBE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9.FTSB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9E.FTSBE. rewrite ?zsu_fe_15, ?zsu_fe_14. reflexivity. Qed.
Lemma zsu_fe_17 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_A.MSC = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_AE.MSCE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_A.MSC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_AE.MSCE. rewrite ?zsu_fe_9. reflexivity. Qed.
Lemma zsu_fe_18 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_A.SL3 = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_AE.SL3E.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_A.SL3, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_AE.SL3E. reflexivity. Qed.
Lemma zsu_fe_19 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_A.MIDN = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_AE.MIDNE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_A.MIDN, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_AE.MIDNE. rewrite ?zsu_fe_6, ?zsu_fe_8, ?zsu_fe_9, ?zsu_fe_17, ?zsu_fe_18. reflexivity. Qed.
Lemma zsu_fe_20 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_A.MRD = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_AE.MRDE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_A.MRD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_AE.MRDE. reflexivity. Qed.
Lemma zsu_fe_21 : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_A.MIDS = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_AE.MIDSE.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_A.MIDS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_AE.MIDSE. rewrite ?zsu_fe_8, ?zsu_fe_9, ?zsu_fe_20, ?zsu_fe_17. reflexivity. Qed.
Local Ltac zsu_rw := rewrite ?zsu_fe_0, ?zsu_fe_1, ?zsu_fe_2, ?zsu_fe_3, ?zsu_fe_4, ?zsu_fe_5, ?zsu_fe_6, ?zsu_fe_7, ?zsu_fe_8, ?zsu_fe_9, ?zsu_fe_10, ?zsu_fe_11, ?zsu_fe_12, ?zsu_fe_13, ?zsu_fe_14, ?zsu_fe_15, ?zsu_fe_16, ?zsu_fe_17, ?zsu_fe_18, ?zsu_fe_19, ?zsu_fe_20, ?zsu_fe_21.

Lemma zsu_and_mono : forall A B C D : Prop, (A -> C) -> (B -> D) -> A /\ B -> C /\ D.
Proof. intros A B C D f g [a b]. exact (conj (f a) (g b)). Qed.
Lemma zsu_or_mono : forall A B C D : Prop, (A -> C) -> (B -> D) -> A \/ B -> C \/ D.
Proof. intros A B C D f g [a|b]; [left; exact (f a) | right; exact (g b)]. Qed.
Lemma zsu_imp_mono : forall A B C D : Prop, (C -> A) -> (B -> D) -> (A -> B) -> (C -> D).
Proof. intros A B C D f g h c. exact (g (h (f c))). Qed.

Local Ltac zsu_incl :=
  lazymatch goal with
  | |- ?A -> ?A => exact (fun x => x)
  | |- (?A /\ ?B) -> (?C /\ ?D) => apply (zsu_and_mono A B C D); [zsu_incl | zsu_incl]
  | |- (?A \/ ?B) -> (?C \/ ?D) => apply (zsu_or_mono A B C D); [zsu_incl | zsu_incl]
  | |- (?A -> ?B) -> (?C -> ?D) => apply (zsu_imp_mono A B C D); [zsu_incl | zsu_incl]
  | |- (forall x : ?T, _) -> (forall y : ?T, _) =>
      let H := fresh "H" in let z := fresh "z" in intros H z; specialize (H z); revert H; zsu_incl
  | |- (exists x : ?T, _) -> (exists y : ?T, _) =>
      let z := fresh "z" in let w := fresh "w" in intros [z w]; exists z; revert w; zsu_incl
  | |- (let x := _ in _) -> _ => cbv zeta; zsu_incl
  | |- _ -> (let x := _ in _) => cbv zeta; zsu_incl
  end.
Local Ltac zsu_top := zsu_pred; cbv beta; zsu_rw; zsu_incl.

 
Lemma zsu_hpre_inc : forall gzh ds f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T0.hpre gzh ds f -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T0E.hpreE gzh ds f.
Proof. intros gzh ds f. zsu_top. Qed.
Lemma zsu_spre_inc : forall ds f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_B.SPRE ds f -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_BE.SPREE ds f.
Proof. intros ds f. zsu_top. Qed.

 
Lemma zsu_stored_inc : forall ds f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_B.stored_safe6u ds f -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_BE.stored_safe6uE ds f.
Proof.
  intros ds f H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_B.stored_safe6u in H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_BE.stored_safe6uE.
  destruct H as [W S]. exact (conj W (zsu_spre_inc ds f S)).
Qed.

 
Lemma zsu_strat_inc : forall (S1 F1 L1 H1 R1 S2 F2 L2 H2 R2 : deflate_state -> Z -> Prop),
  (forall x f, S1 x f -> S2 x f) -> (forall x f, F1 x f -> F2 x f) -> (forall x f, L1 x f -> L2 x f) ->
  (forall x f, H1 x f -> H2 x f) -> (forall x f, R1 x f -> R2 x f) ->
  forall x f, Defl6g_M.strat_safe S1 F1 L1 H1 R1 x f -> Defl6g_M.strat_safe S2 F2 L2 H2 R2 x f.
Proof.
  intros S1 F1 L1 H1 R1 S2 F2 L2 H2 R2 IS IF IL IH IR x f.
  unfold Defl6g_M.strat_safe.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; auto.
Qed.
Lemma zsu_dsafe6x_inc : forall (P Q : deflate_state -> Z -> Prop), (forall x f, P x f -> Q x f) ->
  forall gzh ds f, Defl6x_G.dsafe6x P gzh ds f -> Defl6x_G.dsafe6x Q gzh ds f.
Proof.
  intros P Q PQ gzh ds f H.
  unfold Defl6x_G.dsafe6x in H |- *. cbv zeta in H |- *.
  destruct H as [A1 [A2 [A3 A4]]].
  refine (conj A1 (conj A2 (conj _ A4))).
  intros Y HY. pose proof (A3 Y HY) as B.
  unfold Defl6x_G.bsafe_f in B |- *. cbv zeta in B |- *.
  destruct B as [B1 [B2 [B3 [B4 [B5 [B6 [B7 B8]]]]]]].
  refine (conj B1 (conj B2 (conj B3 (conj B4 (conj B5 (conj B6 (conj _ B8))))))).
  intros BC. destruct (B7 BC) as [C R]. exact (conj (PQ _ _ C) R).
Qed.
Lemma zsu_dsafe6h_inc : forall (P Q : deflate_state -> Z -> Prop), (forall x f, P x f -> Q x f) ->
  forall ds f, Defl6h_M.dsafe6h P ds f -> Defl6h_M.dsafe6h Q ds f.
Proof.
  intros P Q PQ ds f H.
  unfold Defl6h_M.dsafe6h in H |- *. cbv zeta in H |- *.
  destruct H as [A1 [A2 [A3 [A4 [A5 [A6 [A7 [A8 [A9 [A10 [A11 [A12 [A13 A14]]]]]]]]]]]]].
  refine (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 (conj A9 (conj A10 (conj A11
            (conj _ (conj A13 A14))))))))))))).
  intros G BC. destruct (A12 G BC) as [C R]. exact (conj (PQ _ _ C) R).
Qed.
Lemma zsu_dsafe6uh_inc : forall (P Q : deflate_state -> Z -> Prop), (forall x f, P x f -> Q x f) ->
  forall ds f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_E8M.dsafe6uh P ds f -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_E8M.dsafe6uh Q ds f.
Proof.
  intros P Q PQ ds f H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_E8M.dsafe6uh in H |- *.
  destruct H as [H R]. exact (conj (zsu_dsafe6h_inc P Q PQ ds f H) R).
Qed.

 
Lemma zsu_safegx_inc : forall (S1 S2 F L H R : deflate_state -> Z -> Prop), (forall x f, S1 x f -> S2 x f) ->
  forall gzh ds f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T.SAFEGx S1 F L H R gzh ds f -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_TE.SAFEGxE S2 F L H R gzh ds f.
Proof.
  intros S1 S2 F L H R I gzh ds f X.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_T.SAFEGx in X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_TE.SAFEGxE.
  pose proof (zsu_strat_inc S1 F L H R S2 F L H R I (fun _ _ y => y) (fun _ _ y => y) (fun _ _ y => y) (fun _ _ y => y)) as SI.
  destruct X as [D [HC NH]].
  split; [exact D |].
  split.
  - intros C. destruct (HC C) as [Xs P]. split; [exact (zsu_dsafe6x_inc _ _ SI _ _ _ Xs) | exact (zsu_hpre_inc _ _ _ P)].
  - intros C. exact (zsu_dsafe6uh_inc _ _ SI _ _ (NH C)).
Qed.

 
Lemma dfacts_monoU : forall P Q : gz_header -> deflate_state -> Z -> Prop,
  (forall gzh ds f, P gzh ds f -> Q gzh ds f) ->
  forall gzh ds ds' gh zc flush, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflTopU.dfacts P gzh ds ds' gh zc flush -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflTopU.dfacts Q gzh ds ds' gh zc flush.
Proof.
  intros P Q PQ gzh ds ds' gh zc flush H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflTopU.dfacts in H |- *.
  destruct H as [S R]. exact (conj (PQ _ _ _ S) R).
Qed.

 
Lemma zsu_sts_inc : forall ds f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflInst6x.STS6x ds f -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflInst6xE.STS6xE ds f.
Proof.
  intros ds f H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflInst6x.STS6x in H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflInst6xE.STS6xE.
  destruct H as [D S]. exact (conj D (zsu_stored_inc ds f S)).
Qed.

 
Lemma zsu_safeg6x_inc : forall gzh ds f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflInst6x.SAFEG6x gzh ds f -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflInst6xE.SAFEG6xE gzh ds f.
Proof.
  intros gzh ds f H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflInst6x.SAFEG6x in H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflInst6xE.SAFEG6xE.
  exact (zsu_safegx_inc _ _ _ _ _ _ zsu_sts_inc gzh ds f H).
Qed.

 
Lemma zsu_safeu3_inc : forall gzh ds f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLib3DU.SAFEU3 gzh ds f -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLib3DUE.SAFEU3E gzh ds f.
Proof.
  intros gzh ds f H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLib3DU.SAFEU3, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLib2DU.SAFEU in H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLib3DUE.SAFEU3E, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLib2DUE.SAFEUE.
  destruct H as [[[G|E]|R]|F].
  - left; left; left. exact (zsu_safeg6x_inc gzh ds f G).
  - left; left; right. exact E.
  - left; right. exact R.
  - right. exact F.
Qed.
