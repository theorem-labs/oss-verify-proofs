(** * UB.ZL2.Z2AllU — the decompress session top in the UB world, at every budget instance (pc-inflate,           ;
             (C) transport,           /        (ii)). NEW.

    The UB form of live ZL2/Z2IH2.z1_small with the 64 lemmas in place of the 31 ones and the RT statement
    (UB.I3bL1.RtTop.rt_dist_stmt3) at the section instance, so the stream bound is |enc| <= rt_bud - 6 (any length:
    the consumer picks rt_bud := max (2^64) (|enc| + 6)).
    - [i3b_topz64_raw]: the raw-format base at every size (UB.ZL2.Z1fTop31a.i3b_topz64 is the zlib / gzip / auto one).
    - [z1_all_u]: every session on a J1 stream from the zero-junk handle, rooms of at most 64 KiB, answers only OK /
      BUF_ERROR / STREAM_END, writes a prefix of the data, and at STREAM_END all of it with all input used. The
      facts live ZL2/RtGlueJ1 and ZL2/Z2Glue derive from a J1 frame (bytes, iwb_ok, hdr_ok, the window range) are
      premises here; the transport (ZL2/Z2Xport) supplies them from the live lemmas. *)

From Stdlib Require Import ZArith List Lia Bool.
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.I3bL1.RtTop.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module WN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n expanded *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Theorem i3b_topz64_raw : UB.ZL2.I3bTop31.RT_DIST_STMT64 ->
  forall (ptr : Type) (p : ptr) (f : j1_fmt) w F x iwb WB,
    0 < WB <= 15 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.TRAV -> UB.ZL2.Z1fS2n31.HStartF WB (iW [] p iwb) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zsdecH (iW [] p iwb) F x ->
    J1Frame f w F x -> UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb -> iwb_raw iwb ->
    Forall (fun b => 0 <= b < 256) F -> zlength F <= rt_bud - 6 -> 0 <= j1_weff w <= WB ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.BaseD (2 ^ WB) (iW [] p iwb) F x.
Proof.
  intros RT ptr p f w F x iwb WB HWB T HS Hdec HJ Hok Hr Hb HF Hw.
  apply (UB.ZL2.Z1fTop31a.BaseD_mono ptr (2 ^ j1_weff w)); [exact (UB.ZL2.I3bTop31.pow_le _ _ Hw)|].
  apply (UB.ZL2.Z1fComp31a.baseD64_raw ptr p WB iwb F x _ HWB T HS Hdec Hr Hb ltac:(lia)).
  - apply Z.pow_nonneg. lia.
  - intros n Hn. exact (RT f w F x iwb HJ Hok HF n Hn).
Qed.

Theorem z1_all_u : forall (ptr : Type) (p : ptr) (f : j1_fmt) w enc X iwb (ops : list (@ziopF ptr)) (i' : istate ptr)
    (u codes outs : list Z),
  zlength enc <= rt_bud - 6 -> zlength X + 65536 < 2 ^ 64 ->
  J1Frame f w enc X -> UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb ->
  Forall (fun b => 0 <= b < 256) enc ->
  (forall iwb', UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> iwb_ok iwb') ->
  (forall iwb', UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> hdr_ok iwb' enc) ->
  (forall iwb', UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> iwbits iwb' <> 0 ->
     0 <= j1_weff w <= iwbits iwb' /\ 0 < iwbits iwb' <= 15) ->
  (exists rest, zfed ops ++ rest = enc) ->
  Forall (fun o => 0 < zf_ao o <= 65536) ops ->
  Forall (fun o => zf_alloc o <> None) ops ->
  zrun ivar_ref (iW [] p iwb) [] ops = (i', u, codes, outs) ->
  Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
  /\ (exists y, outs ++ y = X)
  /\ (In Z_STREAM_END codes -> outs = X /\ u = [] /\ zfed ops = enc).
Proof.
  intros ptr p f w enc X iwb ops i' u codes outs Hen HX HJ Hrt Hb HOK HHD HWE Hf Hao Ha Er.
  pose proof (HOK iwb Hrt) as Hok.
  assert (RT : UB.ZL2.I3bTop31.RT_DIST_STMT64) by exact UB.I3bL1.RtTop.rt_dist_stmt3.
  pose proof (UB.R2W.Z5Fin.TRAV_of_14 UB.R2W.Z5Close.TRAV14_ok) as T.
  assert (HL4 : zlength enc + 4 < rt_bud) by lia.
  assert (HL : zlength enc < rt_bud) by lia.
  assert (Hx0 : 0 <= zlength X < 2 ^ 64) by (pose proof (zlength_nonneg X); lia).
  assert (Hao' : Forall (fun o => 0 < zf_ao o < 2 ^ 64) ops)
    by (eapply Forall_impl; [| exact Hao]; intros o Ho; cbn beta in Ho; lia).
  assert (Hxo : Forall (fun o => zlength X + zf_ao o < 2 ^ 64) ops)
    by (eapply Forall_impl; [| exact Hao]; intros o Ho; cbn beta in Ho; lia).
  (* link 1 and the one-call decode at any rt_iwb_ok windowBits of this frame *)
  assert (DEC : forall iwb', UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zdecH (iW [] p iwb') enc X).
  { intros iwb' Hrt'. pose proof (HOK iwb' Hrt') as Hok'.
    destruct (RT f w enc X iwb' HJ Hrt' Hen (zlength X) (conj (Z.le_refl _) (proj2 Hx0))) as (s' & z' & E & _).
    destruct Hok' as [Hzg | [Hr | Hau]].
    - exact (UB.ZL2.I3Top.i3_zga_zero iwb' enc X s' z' (or_introl Hzg) Hb HL4 Hx0 (HHD iwb' Hrt') E ptr p).
    - exact (UB.ZL2.I3Raw.i3_raw_zero iwb' enc X s' z' Hr Hb HL4 Hx0 E ptr p).
    - exact (UB.ZL2.I3Top.i3_zga_zero iwb' enc X s' z' (or_intror Hau) Hb HL4 Hx0 (HHD iwb' Hrt') E ptr p). }
  (* the base at a nonzero window *)
  assert (BASE : forall iwb', UB.ZL2.RtGlueIface.rt_iwb_ok f w iwb' -> iwbits iwb' <> 0 ->
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.BaseD (2 ^ iwbits iwb') (iW [] p iwb') enc X).
  { intros iwb' Hrt' Hnz. pose proof (HOK iwb' Hrt') as Hok'.
    destruct (HWE iwb' Hrt' Hnz) as (Hwe & HWB).
    pose proof (UB.ZL2.Z1fInit.hstartF_iW ptr [] p iwb' Hok' Hnz) as HSt.
    pose proof (UB.ZL2.Z2Slow.dec_slow_closed (iwbits iwb') HWB ptr (iW [] p iwb') enc X HSt (DEC iwb' Hrt')) as Ds.
    destruct Hok' as [Hzg | [Hr | Hau]].
    - exact (UB.ZL2.Z1fTop31a.i3b_topz64 RT ptr p f w enc X iwb' (iwbits iwb') HWB T HSt Ds HJ Hrt' (or_introl Hzg)
               Hb Hen (HHD iwb' Hrt') Hwe).
    - exact (i3b_topz64_raw RT ptr p f w enc X iwb' (iwbits iwb') HWB T HSt Ds HJ Hrt' Hr Hb Hen Hwe).
    - exact (UB.ZL2.Z1fTop31a.i3b_topz64 RT ptr p f w enc X iwb' (iwbits iwb') HWB T HSt Ds HJ Hrt' (or_intror Hau)
               Hb Hen (HHD iwb' Hrt') Hwe). }
  destruct (Z.eq_dec (iwbits iwb) 0) as [H0 | Hnz].
  - (* windowBits 0 / 16 / 32: the twin *)
    destruct (UB.ZL2.Z1fW0d.j1_kc f w enc X iwb HJ Hrt Hok H0 Hb) as (Hrt2 & _).
    pose proof (UB.ZL2.Z1fW0d.kcF_rng iwb enc) as Kr.
    destruct (UB.ZL2.Z1fW0d.twin_wb iwb (UB.ZL2.Z1fW0d.kcF iwb enc) (UB.ZL2.Z1fW0d.iwb0_cases iwb Hok H0) Kr)
      as (_ & Tb & _).
    assert (Hnz2 : iwbits (iwb + UB.ZL2.Z1fW0d.kcF iwb enc) <> 0) by (rewrite Tb; lia).
    pose proof (BASE _ Hrt2 Hnz2) as B2. rewrite Tb in B2.
    exact (UB.ZL2.Z1fW0d.Z1A_w0_64 (2 ^ UB.ZL2.Z1fW0d.kcF iwb enc) ptr p iwb enc X ops i' u codes outs Hok H0
             (Z.le_refl _) (DEC iwb Hrt) B2 Hb HL Hf Hao' Hxo Ha Er).
  - destruct (HWE iwb Hrt Hnz) as (_ & HWB).
    exact (UB.ZL2.Z1fZ31.Z1A_closedz64 (2 ^ iwbits iwb) (iwbits iwb) HWB (Z.le_refl _) ptr (iW [] p iwb) enc X ops i' u
             codes outs (UB.ZL2.Z1fInit.hstartF_iW ptr [] p iwb Hok Hnz) (DEC iwb Hrt) (BASE iwb Hrt Hnz) Hb HL Hf
             Hao' Hxo Ha Er).
Qed.

End RtBudS.
