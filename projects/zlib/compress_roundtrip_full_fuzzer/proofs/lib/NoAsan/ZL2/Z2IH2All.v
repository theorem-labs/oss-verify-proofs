(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2IH2All — r9 IH2P at        RT zops zo2 for EVERY class, closed (pc-inflate,           ;        (C),
      r9 rider R-T as amended by ERRATUM-1-RT 30fb2ef6). NEW.

    - [feed_of_ifeed]: IH2P own ifeed_ok at zo2 gives Z2Top64S.zfeed_ok at the zero-junk handle (live
      Z2Glue.irun_zrun and the junk premise).
    - [ih2p_all]: from Z2Top64S.Z1ALL and JUNK_IRREL, IH2P P zo2 for every class P (as live Z2IH2.ih2_small proves
      IH2 on small from z1_small).
    - [ih2p_64_zo2] / [ih2p_long_zo2]: the r9 classes enc64 and enclong, with Z1ALL from ZL2/Z2Xport.z1all_live and
      JUNK_IRREL from live ZL2/Z2Junk.junk_irrel: no hypothesis left.
    - [ih4p_of_ih2p] / [ih4p_64_zo2] / [ih4p_long_zo2]: rider R-4, IH4P at both classes, from IH2P at the class of every
      stream through live ZL2/Z2IH4b.frame_fp2 (the bytes up to a flush point start a J1 frame of the data so far). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.RtLoop
  Core.ZL2.RtGlueIface Core.ZL2.RtGlueJ1 Core.ZL2.DhRt Core.ZL2.I3Init Core.ZL2.I4bRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import NoAsan.ZL2.Z2Inst NoAsan.ZL2.Z2Glue
  NoAsan.ZL2.Z2IH2 NoAsan.ZL2.Z2Junk Core.ZL2.Z2Top64S NoAsan.ZL2.Z2Xport.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.Z2IH4b.
Import ListNotations.
Local Open Scope Z_scope.

Section P.
Context {ptr : Type}.
Variables (p : ptr) (junk : list Z) (grant : ptr * list Z) (ie : istate ptr -> Z).
Variable cu : list Z -> Z -> Z * list Z * Z.

Hypothesis HJR : JUNK_IRREL p junk.

Lemma feed_of_ifeed : forall iwb ops, iwb_ok iwb ->
  ifeed_ok (zo2 p junk grant ie cu) (iW junk p iwb) ops -> zfeed_ok p iwb (map (to_zf grant) ops).
Proof using ptr p junk grant ie cu HJR.
  intros iwb ops Hok (F1 & F2). split.
  - apply Forall_map. eapply Forall_impl; [| exact F1]. intros o Ho. cbn. unfold rlen in Ho. unfold zlength. exact Ho.
  - intros zops1 zo zops2 E Hne.
    apply map_eq_app in E. destruct E as (l1 & l2 & -> & E1 & E2).
    apply map_eq_cons in E2. destruct E2 as (a & l2' & -> & Ea & _).
    subst zops1 zo. cbn in Hne.
    specialize (F2 l1 a l2' eq_refl Hne).
    pose proof (irun_zrun p junk grant ie cu l1 (iW junk p iwb) []) as Z.
    destruct (irun (zo2 p junk grant ie cu) (iW junk p iwb) [] l1) as [[[s1 u1] obs1] outs1] eqn:E1.
    cbn [fst snd] in F2. subst u1.
    destruct (HJR iwb (map (to_zf grant) l1) Hok) as (J1 & _ & _).
    rewrite Z in J1. cbn [fst snd] in J1. symmetry. exact J1.
Qed.

Hypothesis HALL : Z1ALL p.

Theorem ih2p_all : forall P : list Z -> Prop, IH2P P (zo2 p junk grant ie cu).
Proof using ptr p junk grant ie cu HJR HALL.
  intros P f w enc X iwb s0 ops s u obs outs HJ Hrt Hi0 Hops Hrest Hrun Hfeed _ HX.
  pose proof (j1_window_of_frame f w enc X HJ) as Hw.
  pose proof (rt_iwb_ok_ok f w iwb Hw Hrt) as Hok.
  rewrite (zo2_i_init p junk grant ie cu iwb Hok) in Hi0. injection Hi0 as <-.
  pose proof (feed_of_ifeed iwb ops Hok Hfeed) as Hzf.
  pose proof (irun_zrun p junk grant ie cu ops (iW junk p iwb) []) as Z. rewrite Hrun in Z.
  destruct (HJR iwb (map (to_zf grant) ops) Hok) as (J1 & J2 & J3).
  rewrite Z in J1, J2, J3. cbn [fst snd] in J1, J2, J3.
  destruct (zrun ivar_ref (iW [] p iwb) [] (map (to_zf grant) ops)) as [[[i0 u0] c0] o0] eqn:E0.
  cbn [fst snd] in J1, J2, J3. subst u0 c0 o0.
  assert (Hf : exists rest, zfed (map (to_zf grant) ops) ++ rest = enc)
    by (destruct Hrest as (rest & Hr); exists rest; rewrite <- ifed_zfed; exact Hr).
  assert (Hao : Forall (fun o => 0 < zf_ao o <= RT_PIECE_MAX) (map (to_zf grant) ops)).
  { apply Forall_map. eapply Forall_impl; [| exact Hops]. intros o (_ & Ho & _). cbn. lia. }
  assert (Ha : Forall (fun o => zf_alloc o <> None) (map (to_zf grant) ops)).
  { apply Forall_map. apply Forall_forall. intros o _. cbn. discriminate. }
  assert (HX' : zlength X + RT_PIECE_MAX < 2 ^ 64) by (unfold rlen in HX; unfold zlength; exact HX).
  destruct (HALL f w enc X iwb _ i0 u (map obs_code obs) outs HX' HJ Hrt Hf Hao Ha E0 Hzf) as (C1 & C2 & C3).
  unfold RZ_OK, RZ_BUF_ERROR, RZ_STREAM_END. unfold Z_OK, Z_BUF_ERROR, Z_STREAM_END in C1, C3.
  split; [exact C1|]. split; [exact C2|].
  intros Hin. destruct (C3 Hin) as (D1 & D2 & D3). split; [exact D1|]. split; [exact D2|].
  rewrite ifed_zfed with (grant := grant). exact D3.
Qed.

End P.

Theorem ih2p_64_zo2 : forall (ptr : Type) (p : ptr) junk grant ie cu, IH2P enc64 (zo2 p junk grant ie cu).
Proof.
  intros ptr p junk grant ie cu. exact (ih2p_all p junk grant ie cu (junk_irrel p junk) (z1all_live ptr p) enc64).
Qed.

Theorem ih2p_long_zo2 : forall (ptr : Type) (p : ptr) junk grant ie cu, IH2P enclong (zo2 p junk grant ie cu).
Proof.
  intros ptr p junk grant ie cu. exact (ih2p_all p junk grant ie cu (junk_irrel p junk) (z1all_live ptr p) enclong).
Qed.

(** ** r9 rider R-4: IH4P from IH2P at every class, through live Z2IH4b.frame_fp2 (as live ih4_2_of_ih2) *)

Theorem ih4p_of_ih2p : forall zo, (forall P, IH2P P zo) -> forall P, IH4P P zo.
Proof.
  intros zo H2 P f w enc X iwb s0 ops s u obs outs t n HJ Hrt Hi0 Hops HFP Hfed Hrun Hfd _ HX.
  destruct (Z2IH4b.frame_fp2 f w enc X n (firstn t X) HJ HFP) as [rest HJ2].
  assert (HX2 : rlen (firstn t X) + RT_PIECE_MAX < 2 ^ 64) by (unfold rlen in *; rewrite length_firstn; lia).
  destruct (H2 (fun _ => True) f w (firstn n enc ++ rest) (firstn t X) iwb s0 ops s u obs outs HJ2 Hrt Hi0 Hops
              ltac:(exists rest; rewrite Hfed; reflexivity) Hrun Hfd I HX2) as (_ & [y Hy] & _).
  apply (f_equal (@length Z)) in Hy. rewrite length_app, length_firstn in Hy. lia.
Qed.

Theorem ih4p_64_zo2 : forall (ptr : Type) (p : ptr) junk grant ie cu, IH4P enc64 (zo2 p junk grant ie cu).
Proof.
  intros ptr p junk grant ie cu.
  exact (ih4p_of_ih2p _ (ih2p_all p junk grant ie cu (junk_irrel p junk) (z1all_live ptr p)) enc64).
Qed.

Theorem ih4p_long_zo2 : forall (ptr : Type) (p : ptr) junk grant ie cu, IH4P enclong (zo2 p junk grant ie cu).
Proof.
  intros ptr p junk grant ie cu.
  exact (ih4p_of_ih2p _ (ih2p_all p junk grant ie cu (junk_irrel p junk) (z1all_live ptr p)) enclong).
Qed.
