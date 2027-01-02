(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                           (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                           (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmLenDec — pair I10 (helper pci-len): the two-level decode of LEN and
    DIST, as one S5 statement sequence against RT's [inf_decode].

    [dseq p root k REST] is S5's [DECODE1], then [DECODE2] + [DROPBITS] + [add_back] of the
    root entry when it is a link ([tsub k]), then [DROPBITS] + [add_back] of the entry, then
    [REST entry].  LEN ([InflateArms.v:249-261]) and DIST ([:213-223]) are both this
    sequence followed by their own tail.  [dseq_sim] carries [icb] (= [icore] + the two
    tables) to RT's post-decode state and returns the entry facts the tails need. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLitKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition dseq (p : ubsan_halts.ZlibSpec.zmodel.InflateState.codeptr) (root : Z) (k : tkind) (REST : Z ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.AM unit) : ubsan_halts.ZlibSpec.zmodel.InflateState.AM unit :=
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.DECODE1 p root) (fun
    here =>
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (if tsub k (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here) then
              ubsan_halts.ZlibSpec.zmodel.InflateState.abind
                (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.DECODE2 p
                here) (fun here2 =>
              ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateArms.DROPBITS
                (ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits here)) (fun _ =>
              ubsan_halts.ZlibSpec.zmodel.InflateState.abind
                (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.add_back
                ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref (ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits
                here)) (fun _ =>
              ubsan_halts.ZlibSpec.zmodel.InflateState.aret here2)))
            else ubsan_halts.ZlibSpec.zmodel.InflateState.aret here) (fun here =>
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateArms.DROPBITS
    (ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits here)) (fun _ =>
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.add_back
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref (ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits here)) (fun _
    =>
  REST here)))).

Lemma abind_assoc : forall {A B C} (m : ubsan_halts.ZlibSpec.zmodel.InflateState.AM A) (f : A ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) (g : B -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM C) w,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.abind m f) g w =
    ubsan_halts.ZlibSpec.zmodel.InflateState.abind m (fun x => ubsan_halts.ZlibSpec.zmodel.InflateState.abind (f x) g)
    w.
Proof. intros. unfold ubsan_halts.ZlibSpec.zmodel.InflateState.abind. destruct (m w); reflexivity. Qed.

Lemma abind_aret : forall {A B} (a : A) (f : A -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) w,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.aret a) f w = f a w.
Proof. reflexivity. Qed.

Lemma add_back_eq : forall v w,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.add_back
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref v w
  = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_back (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) (swrap32
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_back (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) + v)))).
Proof. reflexivity. Qed.

End RtBudS.
Ltac astep E := rewrite (abind_ARun _ _ _ _ _ E); cbv beta.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac astep_back := erewrite (abind_ARun _ _ _ _ _ (add_back_eq _ _)); cbv beta.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma dseq_sim : forall k p root g REST W0 Q0 h b' nb,
  icb W0 Q0 ->
  tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s W0) p) g root k
    ->
  UB.Spec.PngModel.Inflate.inf_decode (fun h => tsub k (Base.c_op h)) g root (UB.Spec.PngModel.Inflate.q_br Q0) =
    UB.Spec.PngModel.Inflate.DecOk h b' nb ->
  exists W', dseq p root k REST W0 = REST (Base.code_enc h) W'
    /\ icb W' (UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qset_st Q0 (UB.Spec.PngModel.Inflate.set_back
      (UB.Spec.PngModel.Inflate.q_st Q0)
                                          (UB.Spec.PngModel.Inflate.u_back (UB.Spec.PngModel.Inflate.s_cur
                                            (UB.Spec.PngModel.Inflate.q_st Q0)) + nb))) b')
    /\ code_rng h /\ tent k (Base.code_enc h) /\ tsub k (Base.c_op h) = false.
Proof.
  intros k p root g REST W0 Q0 h b' nb Hb Htv Hd.
  pose proof (icb_brel _ _ Hb) as Hbr.
  pose proof Htv as [Hroot Htv'].
  unfold UB.Spec.PngModel.Inflate.inf_decode in Hd.
  destruct (UB.Spec.PngModel.Inflate.inf_fetch g root (UB.Spec.PngModel.Inflate.q_br Q0)) as [h0 b0| |] eqn:Ef; try
    discriminate.
  destruct (decode1_sim W0 (UB.Spec.PngModel.Inflate.q_br Q0) b0 p g root k h0 Hbr Htv Ef)
    as (E1 & Hb0 & Hin0 & Hsum0 & (x & Hx & _ & Eh0) & Hc0).
  subst h0.
  destruct (Htv' x Hx) as (Efx & Hrx & _ & Htx & Hsx).
  pose proof Hrx as (Hop & Hbits & Hval).
  pose proof (fetch_bnx _ _ _ _ _ Ef) as (Hbn0 & _).
  assert (Hcb0 : icb (wbr W0 b0) (UB.Spec.PngModel.Inflate.qset_br Q0 b0))
    by (apply B_br; [exact Hb | exact Hb0 | exact Hin0 | exact Hsum0 | lia]).
  unfold dseq. astep E1.
  rewrite (enc_op _ Hrx).
  destruct (tsub k (Base.c_op (g x))) eqn:Es.
  - (* the root entry is a link: second level *)
    destruct (UB.Spec.PngModel.Inflate.inf_fetch2 g (g x) b0) as [h1 b1| |] eqn:Ef2; try discriminate.
    cbv zeta in Hd. injection Hd as <- <- <-.
    assert (Htv0 : tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
      (wbr W0 b0)) p) g root k) by (rewrite wbr_s; exact Htv).
    destruct (decode2_sim (wbr W0 b0) b0 b1 p g root k x h1 Hb0 Htv0 Hx Es Hc0 Ef2)
      as (E2 & Hb1 & Hin1 & Hsum1 & (y & Hy & Eh1) & Hc1).
    rewrite wbr_wbr in E2, Hb1.
    pose proof (fetch2_bnx _ _ _ _ _ Ef2) as (Hbn1 & _).
    (* the sub-table entry *)
    rewrite Efx, (enc_op _ Hrx), (enc_val _ Hrx) in Hsx.
    destruct (Hsx Es) as (_ & _ & _ & Hz).
    destruct (Hz y Hy) as (Efz & Hrz & _ & Hsz & Htz).
    cbv zeta in Efz, Hrz, Hsz, Htz. rewrite <- Eh1 in Efz, Hrz.
    rewrite Efz in Hsz, Htz. rewrite (enc_op _ Hrz) in Hsz.
    pose proof Hrz as (Hop1 & Hbits1 & Hval1).
    cbv beta iota.
    rewrite abind_assoc. astep E2.
    rewrite (enc_bits _ Hrx).
    (* drop the root entry's bits *)
    assert (Hcb1 : icb (wbr W0 b1) (UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qset_br Q0 b0) b1)).
    { pose proof (B_br _ _ b1 Hcb0) as HH. rewrite wbr_wbr in HH. apply HH; clear HH.
      - exact Hb1.
      - rewrite Hin1. reflexivity.
      - cbn [UB.Spec.PngModel.Inflate.q_br UB.Spec.PngModel.Inflate.qset_br]. lia.
      - cbn [UB.Spec.PngModel.Inflate.q_br UB.Spec.PngModel.Inflate.qset_br]. lia. }
    destruct (dropbits_sim (wbr W0 b1) b1 (Base.c_bits (g x)) Hb1 ltac:(lia)) as (E3 & Hb2).
    rewrite wbr_wbr in E3, Hb2.
    set (b2 := ZBitsIn.br_dropbits (Base.c_bits (g x)) b1) in *.
    assert (Hcb2 : icb (wbr W0 b2) (UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qset_br
      (UB.Spec.PngModel.Inflate.qset_br Q0 b0) b1) b2)).
    { pose proof (B_br _ _ b2 Hcb1) as HH. rewrite wbr_wbr in HH. apply HH; clear HH.
      - exact Hb2.
      - reflexivity.
      - reflexivity.
      - unfold b2. rewrite drop_bnx. cbn [UB.Spec.PngModel.Inflate.q_br UB.Spec.PngModel.Inflate.qset_br]. lia. }
    rewrite abind_assoc. astep E3.
    rewrite abind_assoc. astep_back.
    rewrite abind_aret. cbv beta.
    pose proof (B_addback _ _ (Base.c_bits (g x)) Hcb2) as Hcb3.
    match type of Hcb3 with icb ?W ?Q => set (W3 := W) in *; set (Q3 := Q) in * end.
    rewrite (enc_bits _ Hrz).
    (* drop the sub-table entry's bits *)
    assert (Hd4 : 0 <= Base.c_bits h1 <= ZBitsIn.br_bits b2) by (unfold b2; cbn [ZBitsIn.br_dropbits ZBitsIn.br_bits];
      lia).
    destruct (dropbits_sim W3 b2 (Base.c_bits h1) (icb_brel _ _ Hcb3) Hd4) as (E4 & Hb4).
    astep E4.
    assert (Hcb4 : icb (wbr W3 (ZBitsIn.br_dropbits (Base.c_bits h1) b2))
                       (UB.Spec.PngModel.Inflate.qset_br Q3 (ZBitsIn.br_dropbits (Base.c_bits h1) b2))).
    { apply B_br; [exact Hcb3 | exact Hb4 | reflexivity | reflexivity |].
      rewrite drop_bnx. change (UB.Spec.PngModel.Inflate.q_br Q3) with b2. lia. }
    astep_back.
    eexists. split; [reflexivity|].
    split; [|split; [exact Hrz | split; [exact Htz | exact Hsz]]].
    rewrite Z.add_assoc.
    exact (B_addback _ _ (Base.c_bits h1) Hcb4).
  - (* the root entry is the entry *)
    injection Hd as <- <- <-.
    cbv beta iota. rewrite abind_aret. cbv beta.
    rewrite (enc_bits _ Hrx).
    destruct (dropbits_sim (wbr W0 b0) b0 (Base.c_bits (g x)) Hb0 ltac:(lia)) as (E3 & Hb2).
    rewrite wbr_wbr in E3, Hb2.
    astep E3.
    assert (Hcb2 : icb (wbr W0 (ZBitsIn.br_dropbits (Base.c_bits (g x)) b0))
                       (UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qset_br Q0 b0) (ZBitsIn.br_dropbits
                         (Base.c_bits (g x)) b0))).
    { pose proof (B_br _ _ (ZBitsIn.br_dropbits (Base.c_bits (g x)) b0) Hcb0) as HH. rewrite wbr_wbr in HH.
      apply HH; clear HH.
      - exact Hb2.
      - reflexivity.
      - reflexivity.
      - rewrite drop_bnx. cbn [UB.Spec.PngModel.Inflate.q_br UB.Spec.PngModel.Inflate.qset_br]. lia. }
    astep_back.
    eexists. split; [reflexivity|].
    split; [|split; [exact Hrx | split; [rewrite <- Efx; exact Htx | exact Es]]].
    exact (B_addback _ _ (Base.c_bits (g x)) Hcb2).
Qed.

End RtBudS.
