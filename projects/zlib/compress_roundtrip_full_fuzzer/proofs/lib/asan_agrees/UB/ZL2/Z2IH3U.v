(** * UB.ZL2.Z2IH3U — IH3 contexts (ii) and (iii) at the UB zrun level, at every budget instance (pc-inflate,
                ;        R-3). NEW.

    The UB forms of live ZL2/Z2IH3iiZ.ii_zero and ZL2/Z2IH3iiiZ.iii_zero, with the 64 lemmas and the stream bound
    |enc| <= rt_bud - 6 in place of Z2IH2.small (the consumer picks rt_bud := max (2^64) (|enc| + 6), as for
    UB.ZL2.Z2AllU.z1_all_u):
    - [dec_u] / [base_u]: the one-call decode and the base at any rt_iwb_ok windowBits of the frame (as z1_all_u);
    - [anchor_u]: piece (b) of (iii) at the 64 form, by the stream format (UB anchors Z2FpRw / Zl / Gz);
    - [ii_zero_u]: after a session that fed all of enc, read it all and did not end, 512 more no-input calls give a
      byte or answer Z_STREAM_END;
    - [iii_zero_u]: after a session that fed a flush point for the first t bytes of X and wrote fewer than t, 512
      more no-input calls give a byte.
    Form C and (d0) are UB.ZL2.Z2BTU's (from        's live Z2BTCallS / Z2BTCall). Every room is at most 64 KiB (the
    harness bound), which also gives form C its C-range room. The facts live ZL2/RtGlueJ1 and ZL2/Z2Glue derive from
    a J1 frame (bytes, iwb_ok, hdr_ok, the window range) are premises, as in z1_all_u. *)

From Stdlib Require Import ZArith List Lia Bool.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3iiR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3iiS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3iii.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2IH3iiiR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2BTU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2FpZl.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2FpGz.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2FpRw.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fW0c.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZW0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZRun.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.Z5Fin.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.Z5Close.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Top.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Raw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.J1Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.J1FrameE2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bTop31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fS2n31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fZ31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fComp31a.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fTop31a.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fInit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fW0d.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2Slow.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2AllU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.I3bL1.RtTop.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module WN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n expanded *)
(* kitfix4 alias stage: Module UG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface expanded *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** ** 1. The one-call decode, the base, the anchor *)

Lemma dec_u : forall (ptr : Type) (p : ptr) (f : j1_fmt) w enc X,
  zlength enc <= rt_bud - 6 -> zlength X + 65536 < 2 ^ 64 ->
  J1Frame f w enc X -> Forall (fun b => 0 <= b < 256) enc ->
  (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> iwb_ok iwb') ->
  (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> hdr_ok iwb' enc) ->
  forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zdecH (iW [] p iwb') enc X.
Proof.
  intros ptr p f w enc X Hen HX HJ Hb HOK HHD iwb' Hrt'.
  assert (RT : UB.ZL2.I3bTop31.RT_DIST_STMT64) by exact UB.I3bL1.RtTop.rt_dist_stmt3.
  assert (HL4 : zlength enc + 4 < rt_bud) by lia.
  assert (Hx0 : 0 <= zlength X < 2 ^ 64) by (pose proof (zlength_nonneg X); lia).
  pose proof (HOK iwb' Hrt') as Hok'.
  destruct (RT f w enc X iwb' HJ Hrt' Hen (zlength X) (conj (Z.le_refl _) (proj2 Hx0))) as (s' & z' & E & _).
  destruct Hok' as [Hzg | [Hr | Hau]].
  - exact (UB.ZL2.I3Top.i3_zga_zero iwb' enc X s' z' (or_introl Hzg) Hb HL4 Hx0 (HHD iwb' Hrt') E ptr p).
  - exact (UB.ZL2.I3Raw.i3_raw_zero iwb' enc X s' z' Hr Hb HL4 Hx0 E ptr p).
  - exact (UB.ZL2.I3Top.i3_zga_zero iwb' enc X s' z' (or_intror Hau) Hb HL4 Hx0 (HHD iwb' Hrt') E ptr p).
Qed.

Lemma base_u : forall (ptr : Type) (p : ptr) (f : j1_fmt) w enc X,
  zlength enc <= rt_bud - 6 -> zlength X + 65536 < 2 ^ 64 ->
  J1Frame f w enc X -> Forall (fun b => 0 <= b < 256) enc ->
  (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> iwb_ok iwb') ->
  (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> hdr_ok iwb' enc) ->
  (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> iwbits iwb' <> 0 ->
     0 <= j1_weff w <= iwbits iwb' /\ 0 < iwbits iwb' <= 15) ->
  forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> iwbits iwb' <> 0 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.BaseD (2 ^ iwbits iwb') (iW [] p iwb') enc X.
Proof.
  intros ptr p f w enc X Hen HX HJ Hb HOK HHD HWE iwb' Hrt' Hnz.
  assert (RT : UB.ZL2.I3bTop31.RT_DIST_STMT64) by exact UB.I3bL1.RtTop.rt_dist_stmt3.
  pose proof (UB.R2W.Z5Fin.TRAV_of_14 UB.R2W.Z5Close.TRAV14_ok) as T.
  pose proof (HOK iwb' Hrt') as Hok'.
  destruct (HWE iwb' Hrt' Hnz) as (Hwe & HWB).
  pose proof (UB.ZL2.Z1fInit.hstartF_iW ptr [] p iwb' Hok' Hnz) as HSt.
  pose proof (UB.ZL2.Z2Slow.dec_slow_closed (iwbits iwb') HWB ptr (iW [] p iwb') enc X HSt
                (dec_u ptr p f w enc X Hen HX HJ Hb HOK HHD iwb' Hrt')) as Ds.
  destruct Hok' as [Hzg | [Hr | Hau]].
  - exact (UB.ZL2.Z1fTop31a.i3b_topz64 RT ptr p f w enc X iwb' (iwbits iwb') HWB T HSt Ds HJ Hrt' (or_introl Hzg)
             Hb Hen (HHD iwb' Hrt') Hwe).
  - exact (UB.ZL2.Z2AllU.i3b_topz64_raw RT ptr p f w enc X iwb' (iwbits iwb') HWB T HSt Ds HJ Hrt' Hr Hb Hen Hwe).
  - exact (UB.ZL2.Z1fTop31a.i3b_topz64 RT ptr p f w enc X iwb' (iwbits iwb') HWB T HSt Ds HJ Hrt' (or_intror Hau)
             Hb Hen (HHD iwb' Hrt') Hwe).
Qed.

Lemma anchor_u : forall (ptr : Type) (p : ptr) (f : j1_fmt) w enc X iwb t n,
  zlength enc <= rt_bud - 6 -> J1Frame f w enc X -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb -> iwbits iwb <> 0 ->
  J1FlushPoint2 f enc n (firstn t X) -> (t <= length X)%nat ->
  UB.ZL2.Z2IH3iii.zsdecS (iW [] p iwb) (firstn n enc) (firstn t X)
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.BaseD (2 ^ iwbits iwb) (iW [] p iwb) (firstn n enc) (firstn t X).
Proof.
  intros ptr p f w enc X iwb t n Hen HJ Hok Hnz Hfp Ht.
  destruct f.
  - exact (UB.ZL2.Z2FpRw.anchor_raw ptr p w enc X iwb t n Hen HJ Hok Hnz Hfp Ht).
  - exact (UB.ZL2.Z2FpZl.anchor_zl ptr p w enc X iwb t n Hen HJ Hok Hnz Hfp Ht).
  - exact (UB.ZL2.Z2FpGz.anchor_gz ptr p w enc X iwb t n Hen HJ Hok Hnz Hfp Ht).
Qed.

(** ** 2. Context (ii) at the zero-junk handle, every harness windowBits *)

Lemma rooms_of : forall {ptr : Type} (X : list Z) (ops more : list (@ziopF ptr)),
  zlength X + 65536 < 2 ^ 64 -> Forall (fun o => 0 < zf_ao o <= 65536) (ops ++ more) ->
  Forall (fun o => 0 < zf_ao o < 2 ^ 64) (ops ++ more)
  /\ Forall (fun o => zlength X + zf_ao o < 2 ^ 64) (ops ++ more)
  /\ Forall (fun o => zf_ao o < 2 ^ 32) more.
Proof.
  intros ptr X ops more HX Hao. split; [| split].
  - eapply Forall_impl; [| exact Hao]. intros o Ho. cbn beta in Ho. lia.
  - eapply Forall_impl; [| exact Hao]. intros o Ho. cbn beta in Ho. lia.
  - apply Forall_app in Hao as [_ Hm]. eapply Forall_impl; [| exact Hm]. intros o Ho. cbn beta in Ho. lia.
Qed.

Theorem ii_zero_u : forall (ptr : Type) (p : ptr) (f : j1_fmt) w enc X iwb (ops more : list (@ziopF ptr))
    i0 c0 o0 i2 u2 c2 o2,
  zlength enc <= rt_bud - 6 -> zlength X + 65536 < 2 ^ 64 ->
  J1Frame f w enc X -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb ->
  Forall (fun b => 0 <= b < 256) enc ->
  (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> iwb_ok iwb') ->
  (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> hdr_ok iwb' enc) ->
  (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> iwbits iwb' <> 0 ->
     0 <= j1_weff w <= iwbits iwb' /\ 0 < iwbits iwb' <= 15) ->
  zfed ops = enc -> Forall (fun o => zf_extra o = []) more ->
  Forall (fun o => 0 < zf_ao o <= 65536) (ops ++ more) ->
  Forall (fun o => zf_alloc o <> None) (ops ++ more) ->
  zrun ivar_ref (iW [] p iwb) [] ops = (i0, [], c0, o0) -> ~ In Z_STREAM_END c0 ->
  zrun ivar_ref i0 [] more = (i2, u2, c2, o2) -> (512 <= length more)%nat ->
  o2 <> [] \/ In Z_STREAM_END c2.
Proof.
  intros ptr p f w enc X iwb ops more i0 c0 o0 i2 u2 c2 o2 Hen HX HJ Hrt Hb HOK HHD HWE Hall Hext Hao Ha E0 NE E2
    Hlen.
  pose proof (HOK iwb Hrt) as Hok.
  assert (HL : zlength enc < rt_bud) by lia.
  assert (Hx64 : zlength X < 2 ^ 64) by lia.
  destruct (rooms_of X ops more HX Hao) as (Hao' & Hxo & Hm32).
  pose proof UB.ZL2.Z2BTU.bt_stop_decr_s_u as HC. pose proof UB.ZL2.Z2BTU.bt_range_u as HR.
  destruct (Z.eq_dec (iwbits iwb) 0) as [H0 | Hnz].
  - (* windowBits 0 / 16 / 32: the twin *)
    destruct (UB.ZL2.Z1fW0d.j1_kc f w enc X iwb HJ Hrt Hok H0 Hb) as (Hrt2 & _).
    pose proof (UB.ZL2.Z1fW0d.kcF_rng iwb enc) as Kr.
    remember (UB.ZL2.Z1fW0d.kcF iwb enc) as kc eqn:Ekc.
    destruct (UB.ZL2.Z1fW0d.twin_wb iwb kc (UB.ZL2.Z1fW0d.iwb0_cases iwb Hok H0) Kr) as (Tr & Tb & Tz).
    pose proof (UB.ZL2.Z1fW0d.iW_twin ptr [] p iwb kc H0 Tr Tb) as Et.
    destruct (UB.ZL2.Z1fW0d.iW_S0h ptr [] p iwb enc Hok H0 Hb) as (HS0 & B0). rewrite <- Ekc in HS0.
    assert (Hnz2 : iwbits (iwb + kc) <> 0) by (rewrite Tb; lia).
    pose proof (base_u ptr p f w enc X Hen HX HJ Hb HOK HHD HWE (iwb + kc) Hrt2 Hnz2) as B2. rewrite Tb in B2.
    pose proof (dec_u ptr p f w enc X Hen HX HJ Hb HOK HHD (iwb + kc) Hrt2) as D2.
    pose proof (UB.ZL2.Z1fInit.hstartF_iW ptr [] p (iwb + kc) (iwb_zga_ok _ Tz) ltac:(rewrite Tb; lia)) as HSt.
    rewrite Tb in HSt.
    remember (iW [] p iwb) as i00 eqn:Ei00.
    assert (EF1 : [] ++ [] ++ zfed ops ++ [] = enc) by (cbn [app]; rewrite app_nil_r; exact Hall).
    assert (EF2 : [] ++ [] ++ zfed (ops ++ more) ++ [] = enc).
    { cbn [app]. rewrite app_nil_r. unfold zfed in *. rewrite map_app, concat_app.
      fold (zfed more). rewrite (UB.ZL2.Z2IH3iiS.zfed_nil_extra more Hext), app_nil_r. exact Hall. }
    destruct (UB.ZL2.Z1fW0c.zrun_w0h ivar_ref ops i00 [] (UB.ZL2.Z1fW0c.hof enc) kc enc [] [] HS0 Hb eq_refl EF1
                ltac:(intros _; rewrite B0; reflexivity)) as (R1 & R2 & R3).
    destruct (UB.ZL2.Z1fW0c.zrun_w0h ivar_ref (ops ++ more) i00 [] (UB.ZL2.Z1fW0c.hof enc) kc enc [] [] HS0 Hb eq_refl
                EF2 ltac:(intros _; rewrite B0; reflexivity)) as (Q1 & Q2 & Q3).
    remember (UB.R2W.ZW0.iwb i00 kc) as j00 eqn:Ej00.
    rewrite E0 in R1, R2, R3. cbn [fst snd] in R1, R2, R3.
    rewrite (UB.ZL2.Z2IH3iiR.zrun_app ivar_ref i00 [] ops more), E0, E2 in Q1, Q2, Q3. cbn [fst snd] in Q1, Q2, Q3.
    destruct (zrun ivar_ref j00 [] ops) as [[[ik uk] ck] ok] eqn:Ek. cbn [fst snd] in R1, R2, R3.
    subst uk ck ok. rewrite (UB.ZL2.Z2IH3iiR.zrun_app ivar_ref j00 [] ops more), Ek in Q1, Q2, Q3.
    destruct (zrun ivar_ref ik [] more) as [[[ik2 uk2] ck2] ok2] eqn:Ek2. cbn [fst snd] in Q1, Q2, Q3.
    apply app_inv_head in Q2. apply app_inv_head in Q3. subst ck2 ok2.
    rewrite <- Et in Ek.
    exact (UB.ZL2.Z2IH3iiS.ii_ref_seqz31 (2 ^ kc) kc ltac:(lia) (Z.le_refl _) HC HR ptr (iW [] p (iwb + kc)) enc X
             ops more ik c0 o0 ik2 uk2 c2 o2 HSt D2 B2 Hx64 Hb HL Hall Hext Hao' Hxo Ha Ek NE Ek2 Hlen Hm32).
  - destruct (HWE iwb Hrt Hnz) as (_ & HWB).
    exact (UB.ZL2.Z2IH3iiS.ii_ref_seqz31 (2 ^ iwbits iwb) (iwbits iwb) HWB (Z.le_refl _) HC HR ptr (iW [] p iwb) enc
             X ops more i0 c0 o0 i2 u2 c2 o2 (UB.ZL2.Z1fInit.hstartF_iW ptr [] p iwb Hok Hnz)
             (dec_u ptr p f w enc X Hen HX HJ Hb HOK HHD iwb Hrt)
             (base_u ptr p f w enc X Hen HX HJ Hb HOK HHD HWE iwb Hrt Hnz) Hx64 Hb HL Hall Hext Hao' Hxo Ha E0 NE E2
             Hlen Hm32).
Qed.

(** ** 3. Context (iii) at the zero-junk handle, every harness windowBits *)

Theorem iii_zero_u : forall (ptr : Type) (p : ptr) (f : j1_fmt) w enc X iwb t n (ops more : list (@ziopF ptr))
    i0 c0 o0 i2 u2 c2 o2,
  zlength enc <= rt_bud - 6 -> zlength X + 65536 < 2 ^ 64 ->
  J1Frame f w enc X -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb ->
  Forall (fun b => 0 <= b < 256) enc ->
  (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> iwb_ok iwb') ->
  (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> hdr_ok iwb' enc) ->
  (forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> iwbits iwb' <> 0 ->
     0 <= j1_weff w <= iwbits iwb' /\ 0 < iwbits iwb' <= 15) ->
  J1FlushPoint2 f enc n (firstn t X) -> (t <= length X)%nat ->
  zfed ops = firstn n enc -> Forall (fun o => zf_extra o = []) more ->
  Forall (fun o => 0 < zf_ao o <= 65536) (ops ++ more) ->
  Forall (fun o => zf_alloc o <> None) (ops ++ more) ->
  zrun ivar_ref (iW [] p iwb) [] ops = (i0, [], c0, o0) -> (length o0 < t)%nat ->
  zrun ivar_ref i0 [] more = (i2, u2, c2, o2) -> (512 <= length more)%nat ->
  o2 <> [].
Proof.
  intros ptr p f w enc X iwb t n ops more i0 c0 o0 i2 u2 c2 o2 Hen HX HJ Hrt Hb HOK HHD HWE Hfp Ht Hall Hext Hao Ha
    E0 Hlt E2 Hlen.
  pose proof (HOK iwb Hrt) as Hok.
  assert (HL : zlength enc < rt_bud) by lia.
  assert (Hx64 : zlength X < 2 ^ 64) by lia.
  destruct (rooms_of X ops more HX Hao) as (Hao' & Hxo & Hm32).
  pose proof UB.ZL2.Z2BTU.bt_stop_decr_s_u as HC. pose proof UB.ZL2.Z2BTU.bt_range_u as HR.
  assert (Hxle : zlength (firstn t X) <= zlength X) by (unfold zlength; rewrite length_firstn; lia).
  assert (Hlt' : zlength o0 < zlength (firstn t X))
    by (unfold zlength; rewrite length_firstn, Nat.min_l by exact Ht; lia).
  assert (HF4 : zlength (firstn n enc) + 4 < rt_bud)
    by (assert (zlength (firstn n enc) <= zlength enc) by (unfold zlength; rewrite length_firstn; lia); lia).
  assert (HFE : exists rest, firstn n enc ++ rest = enc) by (exists (skipn n enc); apply firstn_skipn).
  destruct (Z.eq_dec (iwbits iwb) 0) as [H0 | Hnz].
  - (* windowBits 0 / 16 / 32: the twin *)
    destruct (UB.ZL2.Z1fW0d.j1_kc f w enc X iwb HJ Hrt Hok H0 Hb) as (Hrt2 & _).
    pose proof (UB.ZL2.Z1fW0d.kcF_rng iwb enc) as Kr.
    remember (UB.ZL2.Z1fW0d.kcF iwb enc) as kc eqn:Ekc.
    destruct (UB.ZL2.Z1fW0d.twin_wb iwb kc (UB.ZL2.Z1fW0d.iwb0_cases iwb Hok H0) Kr) as (Tr & Tb & Tz).
    pose proof (UB.ZL2.Z1fW0d.iW_twin ptr [] p iwb kc H0 Tr Tb) as Et.
    destruct (UB.ZL2.Z1fW0d.iW_S0h ptr [] p iwb enc Hok H0 Hb) as (HS0 & B0). rewrite <- Ekc in HS0.
    assert (Hnz2 : iwbits (iwb + kc) <> 0) by (rewrite Tb; lia).
    pose proof (base_u ptr p f w enc X Hen HX HJ Hb HOK HHD HWE (iwb + kc) Hrt2 Hnz2) as B2. rewrite Tb in B2.
    pose proof (dec_u ptr p f w enc X Hen HX HJ Hb HOK HHD (iwb + kc) Hrt2) as D2.
    destruct (anchor_u ptr p f w enc X (iwb + kc) t n Hen HJ Hrt2 Hnz2 Hfp Ht) as (AS & AB). rewrite Tb in AB.
    pose proof (UB.ZL2.Z1fInit.hstartF_iW ptr [] p (iwb + kc) (iwb_zga_ok _ Tz) ltac:(rewrite Tb; lia)) as HSt.
    rewrite Tb in HSt.
    remember (iW [] p iwb) as i00 eqn:Ei00.
    assert (EF1 : [] ++ [] ++ zfed ops ++ skipn n enc = enc) by (cbn [app]; rewrite Hall; apply firstn_skipn).
    assert (EF2 : [] ++ [] ++ zfed (ops ++ more) ++ skipn n enc = enc).
    { cbn [app]. unfold zfed in *. rewrite map_app, concat_app.
      fold (zfed more). rewrite (UB.ZL2.Z2IH3iiS.zfed_nil_extra more Hext), app_nil_r. rewrite Hall.
      apply firstn_skipn. }
    destruct (UB.ZL2.Z1fW0c.zrun_w0h ivar_ref ops i00 [] (UB.ZL2.Z1fW0c.hof enc) kc enc [] (skipn n enc) HS0 Hb
                eq_refl EF1 ltac:(intros _; rewrite B0; reflexivity)) as (R1 & R2 & R3).
    destruct (UB.ZL2.Z1fW0c.zrun_w0h ivar_ref (ops ++ more) i00 [] (UB.ZL2.Z1fW0c.hof enc) kc enc [] (skipn n enc) HS0
                Hb eq_refl EF2 ltac:(intros _; rewrite B0; reflexivity)) as (Q1 & Q2 & Q3).
    remember (UB.R2W.ZW0.iwb i00 kc) as j00 eqn:Ej00.
    rewrite E0 in R1, R2, R3. cbn [fst snd] in R1, R2, R3.
    rewrite (UB.ZL2.Z2IH3iiR.zrun_app ivar_ref i00 [] ops more), E0, E2 in Q1, Q2, Q3. cbn [fst snd] in Q1, Q2, Q3.
    destruct (zrun ivar_ref j00 [] ops) as [[[ik uk] ck] ok] eqn:Ek. cbn [fst snd] in R1, R2, R3.
    subst uk ck ok. rewrite (UB.ZL2.Z2IH3iiR.zrun_app ivar_ref j00 [] ops more), Ek in Q1, Q2, Q3.
    destruct (zrun ivar_ref ik [] more) as [[[ik2 uk2] ck2] ok2] eqn:Ek2. cbn [fst snd] in Q1, Q2, Q3.
    apply app_inv_head in Q2. apply app_inv_head in Q3. subst ck2 ok2.
    rewrite <- Et in Ek.
    exact (UB.ZL2.Z2IH3iiiR.iii_ref_seqz31 (2 ^ kc) kc ltac:(lia) (Z.le_refl _) HC HR ptr (iW [] p (iwb + kc)) enc X
             (firstn n enc) (firstn t X) ops more ik c0 o0 ik2 uk2 c2 o2 HSt D2 B2 Hx64 Hb HL AS AB Hxle HF4 HFE
             Hall Hext Hao' Hxo Ha Ek Hlt' Ek2 Hlen Hm32).
  - destruct (HWE iwb Hrt Hnz) as (_ & HWB).
    destruct (anchor_u ptr p f w enc X iwb t n Hen HJ Hrt Hnz Hfp Ht) as (AS & AB).
    exact (UB.ZL2.Z2IH3iiiR.iii_ref_seqz31 (2 ^ iwbits iwb) (iwbits iwb) HWB (Z.le_refl _) HC HR ptr (iW [] p iwb)
             enc X (firstn n enc) (firstn t X) ops more i0 c0 o0 i2 u2 c2 o2
             (UB.ZL2.Z1fInit.hstartF_iW ptr [] p iwb Hok Hnz) (dec_u ptr p f w enc X Hen HX HJ Hb HOK HHD iwb Hrt)
             (base_u ptr p f w enc X Hen HX HJ Hb HOK HHD HWE iwb Hrt Hnz) Hx64 Hb HL AS AB Hxle HF4 HFE Hall Hext
             Hao' Hxo Ha E0 Hlt' E2 Hlen Hm32).
Qed.

End RtBudS.
