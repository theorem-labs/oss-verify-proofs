(** * ZL2.DhRt14 —        DH at zlib 1.4's model: RT's zops with g-residue's 1.4 twin of deflate ([deflate14c]),
      the same [dh_reach_rt], and DH from the class steps over the twin, modulo level 0's start (as at 1.3.1).

    OWNER: mmap-port (          ;            DH's 1.4 instance takes an RT deflate 1.4 twin as a second zops record).
    NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [zo14RT] differs from DhRt's [zoRT] in the deflate call only ([rt_dcall14 deflate14c], D4d14 / D4d14Twin):
    deflateInit2, deflateEnd, the counters and compress2 are 1.3.1's.  DH_STEP is DhCls's [cls_step14] (the 1.3.1
    step mapped through D4d14's twin_run / twin_init: the same exit and bytes, the end state RT's or RT's with the room
    reset); DH_INIT / DH_CNT / DH5 are DhRt's; DH_END reads the status only. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.RtParamsMl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session plain_halts.J2M1.M1ClsHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2Inv ubsan_agrees.J2M2.M2KitHR plain_halts.J2M2.M2HRWalkH ubsan_agrees.J2M2.M2HRWalkR ubsan_agrees.J2M2.M2L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.J1Frame plain_halts.ZL2.J1FrameE1 plain_halts.ZL2.J1FrameE2 plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface ubsan_agrees.ZL2.D4dLoop ubsan_agrees.ZL2.D4dCall2
  ubsan_agrees.ZL2.D4dDrain2 ubsan_agrees.ZL2.D4dExit ubsan_agrees.ZL2.D4d14 ubsan_agrees.ZL2.D4d14Twin ubsan_agrees.ZL2.D4cMark ubsan_agrees.ZL2.D4cCall plain_halts.ZL2.D4bEnd ubsan_agrees.ZL2.D5Compress2 ubsan_agrees.ZL2.D5Close ubsan_agrees.ZL2.DhCls ubsan_agrees.ZL2.DhClsInst ubsan_agrees.ZL2.DhRt ubsan_agrees.ZL2.DhStart.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Section Zo.
Variable IS : Type.
Variable ii : Z -> Z * IS.
Variable ic : IS -> list Z -> Z -> Z -> Z * IS * Z * list Z.
Variable ie iti ito : IS -> Z.
Variable cu : list Z -> Z -> Z * list Z * Z.

Definition zo14RT : zops := mkZops DSt IS rt_dinit (rt_dcall14 deflate14c) rt_dend rt_dtin rt_dtout ii ic ie iti ito
                              rt_cbound rt_compress2 cu.

Theorem dh_step14_rt : DH_STEP zo14RT dh_reach_rt.
Proof.
  intros st s fed out p room fl Hst Hr Hds.
  destruct (dstep_facts IS ii ic cu p room fl Hds) as (Hp & HR & Hfl & Hm8 & Hpc).
  pose proof (wb_ok_of_set st Hst) as Hw.
  pose proof (j1f_wbits_of_set st Hst) as Ef.
  pose proof Hst as (_ & _ & _ & Hwin & Ewb & _).
  set (R := droom fl room) in *.
  assert (Hcls : forall Aux Init Open,
    (exists fuel x s' o, rt_dstep14 deflate14c fuel s p fl R 0 = ROk (x, s', o)
       /\ ClsOut14 (s_wbits st) Aux Init Open s' (fed ++ p) (out ++ o) x
       /\ (x = DXBreak -> is_mark fl -> FPt (s_wbits st) s' (fed ++ p))) ->
    (forall s' fed' out', Reach Aux Init Open s' fed' out' -> dh_reach_rt st s' fed' out') ->
    exists fuel x s' o, dstep_only zo14RT fuel s p fl R 0 = ROk (x, s', o)
      /\ (x = DXBreak -> dh_reach_rt st s' (fed ++ p) (out ++ o)
                         /\ (is_marker fl -> J1FlushPoint2 (j1f_of (s_format st)) (out ++ o) (length (out ++ o)) (fed ++ p)))
      /\ (x = DXEnd -> J1Frame (j1f_of (s_format st)) (s_window st) (out ++ o) (fed ++ p)
                       /\ d_end zo14RT s' = RZ_OK /\ d_tin zo14RT s' = rlen (fed ++ p) mod 2 ^ 64
                       /\ d_tout zo14RT s' = rlen (out ++ o) mod 2 ^ 64)).
  { intros Aux Init Open (fuel & x & s' & o & E & (Cb & Ce) & Fm) Hback.
    exists fuel, x, s', o. split; [unfold zo14RT; rewrite dstep14_rt; exact E|].
    split.
    - intros Ex. pose proof (Cb Ex) as Rs. split; [exact (Hback _ _ _ Rs)|].
      intros Hmk. assert (Hmk' : is_mark fl) by exact Hmk.
      pose proof (Fm Ex Hmk') as F. unfold FPt in F.
      destruct Rs as (_ & _ & _ & Eo & _). rewrite Eo, Ef in F. exact F.
    - intros Ex. destruct (Ce Ex) as (s1 & Hen & Eo1 & Eo & Est & Ti & To).
      destruct (end_facts (s_wbits st) (j1f_of (s_format st)) (s_window st) s1 (fed ++ p) (out ++ o) Hwin Ewb Hen Eo1)
        as (J & De).
      split; [exact J|].
      split; [change (rt_dend s' = RZ_OK); unfold rt_dend in *; rewrite Est; exact De|].
      split.
      + change (zs_totalin (d_strm s') mod 2 ^ 64 = rlen (fed ++ p) mod 2 ^ 64). rewrite Ti. reflexivity.
      + change (zs_totalout (d_strm s') mod 2 ^ 64 = rlen (out ++ o) mod 2 ^ 64). rewrite To. reflexivity. }
  unfold dh_reach_rt in Hr. cbv zeta in Hr.
  destruct (zdefl_level (s_level st) =? 0) eqn:E0.
  - eapply Hcls; [exact (step14_l0 (s_wbits st) Hw deflate14c tw14c p R fl s fed out Hr Hp HR Hfl Hm8 Hpc)|].
    intros s' fed' out' Rs. unfold dh_reach_rt. cbv zeta. rewrite E0. exact Rs.
  - destruct (s_strategy st =? Z_HUFFMAN_ONLY) eqn:E1.
    + eapply Hcls; [exact (step14_h (s_wbits st) Hw deflate14c tw14c p R fl s fed out Hr Hp HR Hfl Hm8 Hpc)|].
      intros s' fed' out' Rs. unfold dh_reach_rt. cbv zeta. rewrite E0, E1. exact Rs.
    + destruct (s_strategy st =? Z_RLE) eqn:E2.
      * eapply Hcls; [exact (step14_r (s_wbits st) Hw deflate14c tw14c p R fl s fed out Hr Hp HR Hfl Hm8 Hpc)|].
        intros s' fed' out' Rs. unfold dh_reach_rt. cbv zeta. rewrite E0, E1, E2. exact Rs.
      * eapply Hcls; [exact (step14_sf0 (s_wbits st) Hw deflate14c tw14c p R fl s fed out Hr Hp HR Hfl Hm8 Hpc)|].
        intros s' fed' out' Rs. unfold dh_reach_rt. cbv zeta. rewrite E0, E1, E2. exact Rs.
Qed.

End Zo.
