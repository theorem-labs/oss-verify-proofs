(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2IH2 — RtGlueIface's IH2 at       's RT zops (ZL2/Z2Inst.zo2), from the laid Z1 tops (pc-inflate,
                ;        plain tops). NEW.

    IH2 (glue r5) is split at the bounds the Z1 tops and link 1 carry:
    - [IH2_SMALL]: |enc| <= 4294967290 and |X| + RT_PIECE_MAX < 2^31. PROVED here ([ih2_small]) from
      Z1fZ31.Z1A_closedz31 + Z1fInit.hstartF_iW + I3bTopC.i3b_topz31c(_raw) at a nonzero window, and
      Z1fW0d.Z1A_w0 + i3b_topz31c at its twin at windowBits 0 / 16 / 32, with the one-call decodes from
      I3Top.i3_zga_zero / I3Raw.i3_raw_zero over link 1 (I3bL1/RtTop.rt_dist_stmt3), the slow one from
      Z2Slow.dec_slow_closed, and the session read through Z2Glue.irun_zrun;
    - [I4D]: the complement (          's        condition: the whole complement, since a short X can have a long
      enc). A NAMED PREMISE:      's ask d60bcb1f (routes E1 / E2).
    One more NAMED PREMISE, mine (       I1): [JUNK_IRREL], a session from the handle whose state block holds
    malloc junk answers as from the zero-junk handle the Z1 tops and link 1 are stated at. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.RtLoop
  Core.ZL2.RtGlueIface Core.ZL2.RtGlueJ1 Core.ZL2.DhRt Core.ZL2.I3Init Core.ZL2.I4bRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2.Z2Inst Asan.ZL2.Z2Glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I3Top Core.ZL2.I3Raw Core.ZL2.Z1fZ31
  Core.ZL2.Z1fInit Core.ZL2.Z1fW0d Core.ZL2.I3bTopC Core.ZL2.Z2Slow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.R2W.ZS2n Core.R2W.Z5Fin Core.R2W.Z5Close.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.I3bL1.RtTop.
Import ListNotations.
Local Open Scope Z_scope.


(** IH2's conclusion, as RtGlueIface states it. *)
Definition ih2_concl (enc X : list Z) (ops : list iop) (u : list Z) (obs : list (Z * Z * Z)) (outs : list Z) : Prop :=
  Forall (fun c => c = RZ_OK \/ c = RZ_BUF_ERROR \/ c = RZ_STREAM_END) (map obs_code obs)
  /\ (exists y, outs ++ y = X)
  /\ (In RZ_STREAM_END (map obs_code obs) -> outs = X /\ u = [] /\ ifed ops = enc).

(** IH2 under a size condition [P] on (enc, X). *)
Definition IH2_ON (P : list Z -> list Z -> Prop) (zo : zops) : Prop :=
  forall f w enc X iwb s0 ops s u obs outs,
    P enc X ->
    J1Frame f w enc X -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) ->
    Forall harness_iop ops -> (exists rest, ifed ops ++ rest = enc) ->
    irun zo s0 [] ops = (s, u, obs, outs) -> ifeed_ok zo s0 ops ->
    ih2_concl enc X ops u obs outs.

Definition small (enc X : list Z) : Prop := zlength enc <= 4294967290 /\ zlength X + RT_PIECE_MAX < 2 ^ 31.

Definition IH2_SMALL (zo : zops) : Prop := IH2_ON small zo.

(** I4d, the named premise: IH2 on the whole complement of [small]. *)
Definition I4D (zo : zops) : Prop := IH2_ON (fun enc X => ~ small enc X) zo.

Lemma IH2_of_split : forall zo, IH2_SMALL zo -> I4D zo -> IH2 zo.
Proof.
  intros zo Hs Hb f w enc X iwb s0 ops s u obs outs HJ Hrt Hi0 Hops Hrest Hrun Hfeed.
  assert (D : small enc X \/ ~ small enc X).
  { unfold small. destruct (Z_le_dec (zlength enc) 4294967290); destruct (Z_lt_dec (zlength X + RT_PIECE_MAX) (2 ^ 31));
      [left; split; assumption | right | right | right]; intros (A & B); contradiction. }
  destruct D as [D | D];
    [exact (Hs f w enc X iwb s0 ops s u obs outs D HJ Hrt Hi0 Hops Hrest Hrun Hfeed)
    | exact (Hb f w enc X iwb s0 ops s u obs outs D HJ Hrt Hi0 Hops Hrest Hrun Hfeed)].
Qed.

Section Small.
Context {ptr : Type}.
Variables (p : ptr) (junk : list Z) (grant : ptr * list Z) (ie : istate ptr -> Z).
Variable cu : list Z -> Z -> Z * list Z * Z.

(** The junk premise (       I1, open; pc-inflate). *)
Definition JUNK_IRREL : Prop :=
  forall iwb (ops : list (@ziopF ptr)), iwb_ok iwb ->
    snd (fst (fst (zrun ivar_ref (iW junk p iwb) [] ops))) = snd (fst (fst (zrun ivar_ref (iW [] p iwb) [] ops)))
    /\ snd (fst (zrun ivar_ref (iW junk p iwb) [] ops)) = snd (fst (zrun ivar_ref (iW [] p iwb) [] ops))
    /\ snd (zrun ivar_ref (iW junk p iwb) [] ops) = snd (zrun ivar_ref (iW [] p iwb) [] ops).

Hypothesis HJR : JUNK_IRREL.

(** Z1's conclusion for the zero-junk handle, for a small J1 session. *)
Lemma z1_small : forall f w enc X iwb (ops : list (@ziopF ptr)) i' u codes outs,
  small enc X -> J1Frame f w enc X -> rt_iwb_ok f w iwb ->
  (exists rest, zfed ops ++ rest = enc) ->
  Forall (fun o => 0 < zf_ao o <= RT_PIECE_MAX) ops ->
  Forall (fun o => zf_alloc o <> None) ops ->
  zrun ivar_ref (iW [] p iwb) [] ops = (i', u, codes, outs) ->
  Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
  /\ (exists y, outs ++ y = X)
  /\ (In Z_STREAM_END codes -> outs = X /\ u = [] /\ zfed ops = enc).
Proof.
  intros f w enc X iwb ops i' u codes outs (Hen & HX) HJ Hrt Hf Hao Ha Er.
  pose proof (j1_window_of_frame f w enc X HJ) as Hw.
  pose proof (j1_frame_bytes f w enc X HJ) as Hb.
  pose proof (rt_iwb_ok_ok f w iwb Hw Hrt) as Hok.
  unfold RT_PIECE_MAX in *.
  assert (HL : zlength enc < 2 ^ 32) by lia.
  assert (HL4 : zlength enc + 4 < 2 ^ 32) by lia.
  assert (Hx31 : zlength X < 2 ^ 31) by lia.
  assert (Hx0 : 0 <= zlength X < 2 ^ 31) by (pose proof (zlength_nonneg X); lia).
  assert (Hao' : Forall (fun o => 0 < zf_ao o < 2 ^ 32) ops)
    by (eapply Forall_impl; [| exact Hao]; intros o Ho; cbn beta in Ho; lia).
  assert (Hxo : Forall (fun o => zlength X + zf_ao o < 2 ^ 31) ops)
    by (eapply Forall_impl; [| exact Hao]; intros o Ho; cbn beta in Ho; lia).
  (* link 1 and the one-call decode at any rt_iwb_ok windowBits of this frame *)
  assert (DEC : forall iwb', rt_iwb_ok f w iwb' ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.R2W.ZS2n.zdecH (iW [] p iwb') enc X).
  { intros iwb' Hrt'. pose proof (rt_iwb_ok_ok f w iwb' Hw Hrt') as Hok'.
    destruct (RtTop.rt_dist_stmt3 f w enc X iwb' HJ Hrt' Hen (zlength X) (conj (Z.le_refl _) Hx31))
      as (s' & z' & E & _).
    destruct Hok' as [Hzg | [Hr | Hau]].
    - exact (I3Top.i3_zga_zero iwb' enc X s' z' (or_introl Hzg) Hb HL4 Hx0 (hdr_ok_of_J1 f w enc X iwb' HJ Hrt') E ptr p).
    - exact (I3Raw.i3_raw_zero iwb' enc X s' z' Hr Hb HL4 Hx0 E ptr p).
    - exact (I3Top.i3_zga_zero iwb' enc X s' z' (or_intror Hau) Hb HL4 Hx0 (hdr_ok_of_J1 f w enc X iwb' HJ Hrt') E ptr p). }
  (* the base at a nonzero window *)
  assert (BASE : forall iwb', rt_iwb_ok f w iwb' -> iwbits iwb' <> 0 ->
            I4bS2l31.BaseD31 (2 ^ iwbits iwb') (iW [] p iwb') enc X).
  { intros iwb' Hrt' Hnz. pose proof (rt_iwb_ok_ok f w iwb' Hw Hrt') as Hok'.
    destruct (weff_le_iwbits f w iwb' Hw Hrt' Hnz) as (Hwe & HWB).
    pose proof (Z1fInit.hstartF_iW ptr [] p iwb' Hok' Hnz) as HSt.
    pose proof (Z2Slow.dec_slow_closed (iwbits iwb') HWB ptr (iW [] p iwb') enc X HSt (DEC iwb' Hrt')) as Ds.
    destruct Hok' as [Hzg | [Hr | Hau]].
    - exact (I3bTopC.i3b_topz31c ptr p f w enc X iwb' (iwbits iwb') HWB (Z5Fin.TRAV_of_14 Z5Close.TRAV14_ok) HSt Ds
               HJ Hrt' Hen (or_introl Hzg) Hb HL (hdr_ok_of_J1 f w enc X iwb' HJ Hrt') Hwe).
    - exact (I3bTopC.i3b_topz31c_raw ptr p f w enc X iwb' (iwbits iwb') HWB (Z5Fin.TRAV_of_14 Z5Close.TRAV14_ok) HSt
               Ds HJ Hrt' Hen Hr Hb HL Hwe).
    - exact (I3bTopC.i3b_topz31c ptr p f w enc X iwb' (iwbits iwb') HWB (Z5Fin.TRAV_of_14 Z5Close.TRAV14_ok) HSt Ds
               HJ Hrt' Hen (or_intror Hau) Hb HL (hdr_ok_of_J1 f w enc X iwb' HJ Hrt') Hwe). }
  destruct (Z.eq_dec (iwbits iwb) 0) as [H0 | Hnz].
  - (* windowBits 0 / 16 / 32: the twin *)
    destruct (Z1fW0d.j1_kc f w enc X iwb HJ Hrt Hok H0 Hb) as (Hrt2 & _).
    pose proof (Z1fW0d.kcF_rng iwb enc) as Kr.
    destruct (Z1fW0d.twin_wb iwb (Z1fW0d.kcF iwb enc) (Z1fW0d.iwb0_cases iwb Hok H0) Kr) as (_ & Tb & _).
    assert (Hnz2 : iwbits (iwb + Z1fW0d.kcF iwb enc) <> 0) by (rewrite Tb; lia).
    pose proof (BASE _ Hrt2 Hnz2) as B2. rewrite Tb in B2.
    exact (Z1fW0d.Z1A_w0 (2 ^ Z1fW0d.kcF iwb enc) ptr p iwb enc X ops i' u codes outs Hok H0 (Z.le_refl _)
             (DEC iwb Hrt) B2 Hx31 Hb HL Hf Hao' Hxo Ha Er).
  - destruct (weff_le_iwbits f w iwb Hw Hrt Hnz) as (_ & HWB).
    exact (Z1fZ31.Z1A_closedz31 (2 ^ iwbits iwb) (iwbits iwb) HWB (Z.le_refl _) ptr (iW [] p iwb) enc X ops i' u
             codes outs (Z1fInit.hstartF_iW ptr [] p iwb Hok Hnz) (DEC iwb Hrt) (BASE iwb Hrt Hnz) Hx31 Hb HL Hf Hao'
             Hxo Ha Er).
Qed.

Theorem ih2_small : IH2_SMALL (zo2 p junk grant ie cu).
Proof.
  intros f w enc X iwb s0 ops s u obs outs Hsm HJ Hrt Hi0 Hops Hrest Hrun _.
  pose proof (j1_window_of_frame f w enc X HJ) as Hw.
  pose proof (rt_iwb_ok_ok f w iwb Hw Hrt) as Hok.
  rewrite (zo2_i_init p junk grant ie cu iwb Hok) in Hi0. injection Hi0 as <-.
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
  destruct (z1_small f w enc X iwb _ i0 u (map obs_code obs) outs Hsm HJ Hrt Hf Hao Ha E0) as (C1 & C2 & C3).
  unfold ih2_concl. unfold RZ_OK, RZ_BUF_ERROR, RZ_STREAM_END. unfold Z_OK, Z_BUF_ERROR, Z_STREAM_END in C1, C3.
  split; [exact C1|]. split; [exact C2|].
  intros Hin. destruct (C3 Hin) as (D1 & D2 & D3). split; [exact D1|]. split; [exact D2|].
  rewrite ifed_zfed with (grant := grant). exact D3.
Qed.

(** IH2 at       's RT zops, with the two named premises. *)
Theorem ih2_zo2 : I4D (zo2 p junk grant ie cu) -> IH2 (zo2 p junk grant ie cu).
Proof. intros H4. exact (IH2_of_split _ ih2_small H4). Qed.

End Small.
