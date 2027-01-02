(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2IHC — IHC holds at ZL2/Z2Inst.zo2 (pc-inflate,           ;        I1). NEW.
      [IHC_R6] is the r6 text of IHC (                ; frozen by            as RtGlueIface r6         , laid in
      window IE): the two counter equations are asked only when the call answers Z_OK, Z_BUF_ERROR or Z_STREAM_END.
      r5 IHC was false at zo2 (Z_NEED_DICT skips the totals). [ihc_zo2] states it at live RtGlueIface.IHC.

    - [CPOST]: one call bounds (used within the input, output bytes within the room) and, at the three codes, the
      counters; [post_fin] reads it off InflateCall.IPOST and InflateResultR (output bytes);
    - [zstep_post]: CPOST for one I4bRun.zstep from a state with IRepS.smodS and C-range stream fields;
    - [reach_rj]: every state reachable from inflateInit2 at a harness windowBits has a Z2Junk.RJ partner (on the
      zero-junk side, where smodS holds);
    - [ihc_r6_zo2 : IHC_R6 zo2]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateIeq
  Core.ZlibSpec.zmodel.InflateIeqApi Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.InflateInvW
  Core.ZlibSpec.zmodel.InflateInvC Core.ZlibSpec.zmodel.InflateCall Core.ZlibSpec.zmodel.InflateResultR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzI.IRepS Core.GzI.IRealSL Core.GzI.IJunkRS
  Core.GzI.IRealSPost.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.I3Init
  Core.ZL2.I4bRun Core.ZL2.RtLoop Core.ZL2.RtGlueIface Core.ZL2.DhRt NoAsan.ZL2.Z2Inst NoAsan.ZL2.Z2Glue
  NoAsan.ZL2.Z2Junk.
Import ListNotations.
Local Open Scope Z_scope.

(** r6 IHC (DRAFT): r5 text with the counter equations guarded by the three codes the harness accepts. *)
Definition IHC_R6 (zo : zops) : Prop :=
  (forall f w iwb s0, j1_window_ok f w -> rt_iwb_ok f w iwb -> RtLoop.i_init zo iwb = (RZ_OK, s0) ->
     RtLoop.i_tin zo s0 = 0 /\ RtLoop.i_tout zo s0 = 0)
  /\ (forall f w iwb s0 s inb ao fl ret s' used out,
        j1_window_ok f w -> rt_iwb_ok f w iwb -> RtLoop.i_init zo iwb = (RZ_OK, s0) -> ireach zo s0 s ->
        bytes inb -> 1 <= ao <= RT_PIECE_MAX -> In fl [0; 2; 4; 5; 6] ->
        RtLoop.i_call zo s inb ao fl = (ret, s', used, out) ->
        0 <= used <= rlen inb /\ bytes out /\ rlen out <= ao
        /\ ((ret = RZ_OK \/ ret = RZ_BUF_ERROR \/ ret = RZ_STREAM_END) ->
            RtLoop.i_tin zo s' = (RtLoop.i_tin zo s + used) mod 2 ^ 64
            /\ RtLoop.i_tout zo s' = (RtLoop.i_tout zo s + rlen out) mod 2 ^ 64)).

Section C.
Context {ptr : Type}.

Definition CPOST (i : istate ptr) (inb : list Z) (ao : Z) (i' : istate ptr) (used : Z) (out : list Z) (rc : Z)
  : Prop :=
  0 <= used <= rlen inb /\ bytes out /\ rlen out <= ao
  /\ ((rc = RZ_OK \/ rc = RZ_BUF_ERROR \/ rc = RZ_STREAM_END) ->
      IRealS.i_tin i' = (IRealS.i_tin i + used) mod 2 ^ 64 /\ IRealS.i_tout i' = (IRealS.i_tout i + rlen out) mod 2 ^ 64).

Lemma wrap64_mod : forall x, wrap64 x = x mod 2 ^ 64.
Proof. intros x. unfold wrap64. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

Lemma post_fin : forall (i : istate ptr) w (r : inflate_state * ZRet) inb ao i' used out rc m,
  InflateCall.IPOST (izc i inb ao) (snd r) -> Forall (fun b => 0 <= b < 256) (zr_output (snd r)) ->
  ifin i w r = (i', used, out, rc, m) -> CPOST i inb ao i' used out rc.
Proof.
  intros i w [s' zr] inb ao i' used out rc m P Bo E. cbn [snd] in P, Bo. unfold ifin in E.
  injection E as E1 E2 E3 E4 E5. subst i' used out rc.
  destruct P as (_ & C & O & _ & TOT & _).
  unfold izc in C, O, TOT. cbn [zc_input zc_avail_out zc_strm] in C, O, TOT.
  unfold zlength in C, O, TOT. rewrite length_map in C.
  unfold CPOST, rlen. split; [lia|]. split; [exact Bo|]. split; [lia|].
  intros G. destruct TOT as [Ebad | [Eto Eti]].
  - exfalso. unfold RZ_OK, RZ_BUF_ERROR, RZ_STREAM_END in G. unfold Z_NEED_DICT, Z_MEM_ERROR, Z_STREAM_ERROR in Ebad.
    lia.
  - unfold IRealS.i_tin, IRealS.i_tout. cbn [ii_z]. rewrite Eti, Eto, !wrap64_mod. split; reflexivity.
Qed.

Lemma post_p : forall ans s zc fl, InflateInvCall.UI s -> InflateInvCall.zcall_ok zc -> InflateInvW.WCL s ->
  InflateCall.IPOST zc (snd (fst (inflate_p ivar_ref ans s zc fl))).
Proof.
  intros ans s zc fl U ZC W.
  pose proof (InflateCall.inflate_p_post ivar_ref ans s zc fl U ZC W) as P.
  destruct (inflate_p ivar_ref ans s zc fl) as [p asked]. exact (proj2 P).
Qed.

(** UR pins the gzip-header pointer to 0 (no inflateGetHeader), so the head-erased state is the state. *)
Lemma iset_head0 : forall s, is_head s = 0 -> iset_head s 0 = s.
Proof. intros [] H. cbn in H. subst. reflexivity. Qed.

Lemma ur_head : forall s, InflateInvCall.UR s -> is_head s = 0.
Proof. intros s H. unfold InflateInvCall.UR, InflateInv.SRNGq in H. tauto. Qed.

Lemma uic_head : forall s, InflateInvCall.UI s -> is_bits s <= 39 -> InflateInvC.UIc (iset_head s 0).
Proof.
  intros s (U1 & U2 & U3 & U4) B. rewrite (iset_head0 s (ur_head s U1)). exact (conj U1 (conj U2 (conj B U4))).
Qed.

Lemma out_bytes_p : forall ans s zc fl, IRepS.smodS s -> InflateInvCall.zcall_ok zc ->
  zlength (zc_input zc) + 4 < 2 ^ 32 -> Forall (fun b => 0 <= b < 256) (zr_output (snd (fst (inflate_p ivar_ref ans s zc fl)))).
Proof.
  intros ans s zc fl (U & W & B & _) ZC N4.
  pose proof (InflateResultR.infl_result_ok_uic ivar_ref ans s zc fl (uic_head s U B) W ZC N4) as R. cbv zeta in R.
  destruct R as (_ & _ & _ & _ & _ & Hb & _). exact Hb.
Qed.

Lemma out_bytes_den : forall s zc fl, IRepS.smodS s -> InflateInvCall.zcall_ok zc ->
  zlength (zc_input zc) + 4 < 2 ^ 32 -> Forall (fun b => 0 <= b < 256) (zr_output (snd (inflate_den ivar_ref s zc fl))).
Proof.
  intros s zc fl (U & W & B & _) ZC N4.
  pose proof (IRealSPost.infl_result_den_uic ivar_ref s zc fl (uic_head s U B) W ZC N4) as R. cbv zeta in R.
  destruct R as (_ & _ & _ & _ & _ & Hb & _). exact Hb.
Qed.

Theorem zstep_post : forall (i : istate ptr) inb ao a fl i' used out rc m,
  IRepS.smodS (ii_x i) -> IJunkRS.ZSOK (ii_z i) -> 0 <= ao ->
  zstep ivar_ref i inb ao a fl = (i', used, out, rc, m) -> CPOST i inb ao i' used out rc.
Proof.
  intros i inb ao a fl i' used out rc m SM ZS Hao E. pose proof SM as (U & W & B & X).
  unfold zstep in E. destruct (izc_ok inb ao) eqn:EK; cbn [negb] in E.
  2:{ injection E as E1 E2 E3 E4 E5. subst i' used out rc. unfold CPOST, rlen.
      split; [lia|]. split; [constructor|]. split; [cbn; lia|].
      intros G. exfalso. unfold RZ_OK, RZ_BUF_ERROR, RZ_STREAM_END, Z_STREAM_ERROR in G. lia. }
  assert (HZ : IRealSL.ZCz (izc i inb ao)) by (apply IJunkRS.ZCz_of_ok; assumption).
  destruct HZ as [ZC N4]. cbv zeta in E.
  set (zc := izc i inb ao) in *.
  revert E. destruct (ii_w i) as [w1|] eqn:EW; intros E.
  { exact (post_fin i (Some w1) _ inb ao i' used out rc m (post_p None (ii_x i) zc fl U ZC W)
             (out_bytes_p None (ii_x i) zc fl SM ZC N4) E). }
  revert E. destruct (snd (inflate_p ivar_ref None (ii_x i) zc fl)) as [n|] eqn:EA; intros E.
  - destruct a as [[pw jw]|].
    + exact (post_fin i (Some pw) _ inb ao i' used out rc m (post_p _ (ii_x i) zc fl U ZC W)
               (out_bytes_p _ (ii_x i) zc fl SM ZC N4) E).
    + exact (post_fin i None _ inb ao i' used out rc m
               (proj2 (IRealSPost.inflate_den_post ivar_ref (ii_x i) zc fl U ZC W))
               (out_bytes_den (ii_x i) zc fl SM ZC N4) E).
  - exact (post_fin i None _ inb ao i' used out rc m (post_p None (ii_x i) zc fl U ZC W)
             (out_bytes_p None (ii_x i) zc fl SM ZC N4) E).
Qed.

(** A call on the junk side, from a state with an RJ partner: CPOST, and an RJ partner after. *)
Theorem zstep_post_rj : forall (s1 s : istate ptr) inb ao a fl i' used out rc m, RJ s1 s -> 0 <= ao ->
  zstep ivar_ref s inb ao a fl = (i', used, out, rc, m) ->
  CPOST s inb ao i' used out rc /\ exists s1', RJ s1' i'.
Proof.
  intros s1 s inb ao a fl i' used out rc m HJ Hao E.
  pose proof (zstep_rj s1 s inb ao a fl HJ) as R. rewrite E in R.
  destruct (zstep ivar_ref s1 inb ao a fl) as [[[[j1 v1] q1] d1] n1] eqn:E1.
  unfold RQ, zq_st, zq_obs in R. cbn [fst snd] in R. destruct R as [RJ1 Eo].
  injection Eo as Ev Eq Ed. subst v1 q1 d1.
  pose proof HJ as (SM & _ & ZE & ZS & _).
  destruct (zstep_post s1 inb ao a fl j1 used out rc n1 SM ZS Hao E1) as (H1 & H2 & H3 & H4).
  split; [| exists j1; exact RJ1].
  pose proof RJ1 as (_ & _ & ZE1 & _ & _).
  destruct ZE as (Ti & To & _). destruct ZE1 as (Ti1 & To1 & _).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  intros G. destruct (H4 G) as [A1 A2]. unfold IRealS.i_tin, IRealS.i_tout in *.
  rewrite Ti1, To1, Ti, To. split; assumption.
Qed.

Section Z.
Variables (p : ptr) (junk : list Z) (grant : ptr * list Z) (ie : istate ptr -> Z).
Variable cu : list Z -> Z -> Z * list Z * Z.

Lemma zo2_tin : forall s, RtLoop.i_tin (zo2 p junk grant ie cu) s = IRealS.i_tin s.
Proof. reflexivity. Qed.
Lemma zo2_tout : forall s, RtLoop.i_tout (zo2 p junk grant ie cu) s = IRealS.i_tout s.
Proof. reflexivity. Qed.

Lemma zo2_init_s : forall iwb r s0, RtLoop.i_init (zo2 p junk grant ie cu) iwb = (r, s0) -> s0 = iW junk p iwb.
Proof.
  intros iwb r s0 H. change (RtLoop.i_init (zo2 p junk grant ie cu) iwb) with (z2_ii p junk iwb) in H.
  unfold z2_ii in H. injection H as _ E. symmetry. exact E.
Qed.

Lemma zo2_call_step : forall (s : istate ptr) inb ao fl ret s' used out,
  RtLoop.i_call (zo2 p junk grant ie cu) s inb ao fl = (ret, s', used, out) ->
  exists m, zstep ivar_ref s inb ao (Some grant) fl = (s', used, out, ret, m).
Proof.
  intros s inb ao fl ret s' used out H. rewrite zo2_i_call in H.
  destruct (zstep ivar_ref s inb ao (Some grant) fl) as [[[[i1 u1] o1] c1] m1].
  injection H as E1 E2 E3 E4. subst. exists m1. reflexivity.
Qed.

Lemma reach_rj : forall iwb, iwb_ok iwb ->
  forall s, ireach (zo2 p junk grant ie cu) (iW junk p iwb) s -> exists s1, RJ s1 s.
Proof.
  intros iwb Hk s Hr.
  induction Hr as [| s inb ao fl ret s' used out Hr IH Hb Hao Hfl Hc].
  - exists (iW [] p iwb). exact (rj_iW p junk iwb Hk).
  - destruct IH as [s1 HJ]. destruct (zo2_call_step s inb ao fl ret s' used out Hc) as [m E].
    exact (proj2 (zstep_post_rj s1 s inb ao (Some grant) fl s' used out ret m HJ ltac:(lia) E)).
Qed.

Theorem ihc_r6_zo2 : IHC_R6 (zo2 p junk grant ie cu).
Proof.
  split.
  - intros f w iwb s0 Hw Hrt Hi. rewrite (zo2_init_s iwb RZ_OK s0 Hi), zo2_tin, zo2_tout.
    unfold IRealS.i_tin, IRealS.i_tout. rewrite iW_z. split; reflexivity.
  - intros f w iwb s0 s inb ao fl ret s' used out Hw Hrt Hi Hr Hb Hao Hfl Hc.
    pose proof (zo2_init_s iwb RZ_OK s0 Hi) as E0. subst s0.
    destruct (reach_rj iwb (rt_iwb_ok_ok f w iwb Hw Hrt) s Hr) as [s1 HJ].
    destruct (zo2_call_step s inb ao fl ret s' used out Hc) as [m E].
    destruct (zstep_post_rj s1 s inb ao (Some grant) fl s' used out ret m HJ ltac:(lia) E) as [(H1 & H2 & H3 & H4) _].
    rewrite !zo2_tin, !zo2_tout. split; [exact H1|]. split; [exact H2|]. split; [exact H3 | exact H4].
Qed.

(** Live IHC (RtGlueIface r6         , laid in window IE) is IHC_R6 word for word. *)
Theorem ihc_zo2 : IHC (zo2 p junk grant ie cu).
Proof. exact ihc_r6_zo2. Qed.

End Z.
End C.
