(** * ZL2.Z2Xport — the (C) transport: the every-size decompress top over LIVE types from the UB world
      (pc-inflate,           ;       ,           (C),           (ii)). NEW.

    [z1all_live : forall ptr p, Z2Top64S.Z1ALL p] (r9 receipt rider R-T, as amended by Z2Top64S r2).

    - The UB twins of j1_fmt / J1Frame / rt_iwb_ok / iwb_ok / iwbits / hdr_ok / j1_weff / iW are the live texts
      (convertible after unfolding: [x_*]); UB ziopF is a copy of the record ([conv]).
    - The UB call UB.ZL2.I4bRun.zstep is UB.ZL2.ZstepU.zstepU ([x_zstep]), which is the live zstep on a call izc_ok
      accepts from a state with UI, WCL and a C-range stream (UB.ZL2.ZstepU.zstepU_agree). Live ZL2/Z2Junk's RJ s s
      carries those along every live run from the zero-junk handle (rj_iW, zstep_rj).
    - Z2Top64S.zfeed_ok keeps every call input at most 64 KiB, so live izc_ok accepts every call ([zrun_agree]).
    - The budget instance is B_of |enc| = max (2^64) (|enc| + 6); UB.ZL2.Z2AllU.z1_all_u holds there. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateInvCall InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require IRepS IJunkRS IRealSL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.J1Frame plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface plain_halts.ZL2.RtGlueJ1 asan_agrees.ZL2.I3Init asan_agrees.ZL2.I3Top asan_agrees.ZL2.I4bRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import Z2Glue Z2Junk Z2Top64S.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1Frame.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.RtGlueIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Top.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.ZstepU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.GzI.IRealSU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2AllU.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module UJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.J1Frame expanded *)
(* kitfix4 alias stage: Module UG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface expanded *)
(* kitfix4 alias stage: Module UI0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init expanded *)
(* kitfix4 alias stage: Module UT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Top expanded *)
(* kitfix4 alias stage: Module UR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun expanded *)
(* kitfix4 alias stage: Module US := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.ZstepU expanded *)
(* kitfix4 alias stage: Module UBB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud expanded *)
(* kitfix4 alias stage: Module UIR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.GzI.IRealSU expanded *)
(* kitfix4 alias stage: Module UZ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2AllU expanded *)

(** ** 1. The twin definitions *)

Definition f2u (f : j1_fmt) : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1Frame.j1_fmt :=
  match f with J1Raw => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1Frame.J1Raw | J1Zlib => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1Frame.J1Zlib | J1Gzip => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1Frame.J1Gzip end.

Lemma x_frame : forall f w enc X, J1Frame f w enc X -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1Frame.J1Frame (f2u f) w enc X.
Proof. intros f w enc X H. destruct f; exact H. Qed.

Lemma x_rtiwb : forall f w iwb, rt_iwb_ok f w iwb -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.RtGlueIface.rt_iwb_ok (f2u f) w iwb.
Proof. intros f w iwb H. destruct f; exact H. Qed.

Lemma x_rtiwb_back : forall f w iwb, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.RtGlueIface.rt_iwb_ok (f2u f) w iwb -> rt_iwb_ok f w iwb.
Proof. intros f w iwb H. destruct f; exact H. Qed.

Lemma x_iwbok : forall iwb, iwb_ok iwb -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iwb_ok iwb.
Proof. intros iwb H. exact H. Qed.

Lemma x_iwbits : forall iwb, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iwbits iwb = iwbits iwb.
Proof. reflexivity. Qed.

Lemma x_hdr : forall iwb F, hdr_ok iwb F -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Top.hdr_ok iwb F.
Proof. intros iwb F H. exact H. Qed.

Lemma x_weff : forall w, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1Frame.j1_weff w = j1_weff w.
Proof. reflexivity. Qed.

Lemma x_iW : forall (ptr : Type) j (p : ptr) iwb, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iW j p iwb = iW j p iwb.
Proof.
  intros ptr j p iwb. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iW, iW, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.initW, initW, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.initW_pre, initW_pre, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iwrap, iwrap, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iwbits, iwbits.
  reflexivity.
Qed.

Section Conv.
Context {ptr : Type}.

Definition conv (o : @ziopF ptr) : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.ziopF ptr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.mkZIOpF (zf_extra o) (zf_ao o) (zf_alloc o) (zf_fl o).

Lemma zfed_conv : forall ops, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zfed (map conv ops) = zfed ops.
Proof. intros ops. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zfed, zfed. rewrite map_map. reflexivity. Qed.

Lemma izc_ok_small : forall inb ao, zlength inb <= 65536 -> 0 <= ao <= 65536 -> izc_ok inb ao = true.
Proof.
  intros inb ao Hi Ha. unfold zlength in Hi. unfold izc_ok.
  apply andb_true_intro; split; [apply andb_true_intro; split|].
  - apply Z.ltb_lt. lia.
  - apply Z.leb_le. lia.
  - apply Z.ltb_lt. lia.
Qed.

Lemma zlength_skipn_le : forall n (l : list Z), zlength (skipn n l) <= zlength l.
Proof. intros n l. unfold zlength. rewrite length_skipn. lia. Qed.

End Conv.

(** ** 2. One call and one run agree, at every budget instance *)

Section Agree.
Context `{B : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.RtBud}.
Context {ptr : Type}.

Lemma x_zstep : forall iv (i : istate ptr) inb ao a fl, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zstep iv i inb ao a fl = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.ZstepU.zstepU iv i inb ao a fl.
Proof.
  intros iv i inb ao a fl. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zstep, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.ZstepU.zstepU.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.GzI.IRealSU.izc_ok, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.ZstepU.izc_okU, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.GzI.IRealSU.inflate_den, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.ZstepU.inflate_denU, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.GzI.IRealSU.lv_preI, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.ZstepU.lv_preIU.
  reflexivity.
Qed.

Lemma zstep_agree_rj : forall (i : istate ptr) inb ao a fl, RJ i i -> izc_ok inb ao = true ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zstep ivar_ref i inb ao a fl = zstep ivar_ref i inb ao a fl.
Proof.
  intros i inb ao a fl HJ EK. rewrite x_zstep.
  destruct HJ as (SM & _ & _ & ZS & _). destruct SM as (U & W & _ & _).
  destruct (IJunkRS.ZCz_of_ok ptr i inb ao EK ZS) as [ZC _].
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.ZstepU.zstepU_agree ivar_ref i inb ao a fl EK U W ZC).
Qed.

Lemma zrun_agree : forall ops (i : istate ptr) u,
  RJ i i -> zlength u <= 65536 ->
  Forall (fun o => zlength (zf_extra o) <= 65536 /\ 0 <= zf_ao o <= 65536) ops ->
  (forall ops1 o ops2, ops = ops1 ++ o :: ops2 -> zf_extra o <> [] ->
     snd (fst (fst (zrun ivar_ref i u ops1))) = []) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zrun ivar_ref i u (map conv ops) = zrun ivar_ref i u ops.
Proof.
  induction ops as [|o ops IH]; intros i u HJ Hu HF HD; [reflexivity|].
  apply Forall_cons_iff in HF. destruct HF as ((Ho1 & Ho2) & HF').
  assert (Hin : zlength (u ++ zf_extra o) <= 65536).
  { destruct (zf_extra o) as [|e es] eqn:Ee.
    - rewrite app_nil_r. exact Hu.
    - assert (Eu : u = []).
      { specialize (HD [] o ops eq_refl). rewrite Ee in HD. specialize (HD ltac:(discriminate)). cbn in HD. exact HD. }
      subst u. rewrite app_nil_l. exact Ho1. }
  assert (EK : izc_ok (u ++ zf_extra o) (zf_ao o) = true) by (apply izc_ok_small; lia).
  cbn [map OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zrun zrun conv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zf_extra OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zf_ao OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zf_alloc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zf_fl].
  rewrite (zstep_agree_rj i (u ++ zf_extra o) (zf_ao o) (zf_alloc o) (zf_fl o) HJ EK).
  pose proof (zstep_rj i i (u ++ zf_extra o) (zf_ao o) (zf_alloc o) (zf_fl o) HJ) as R.
  destruct (zstep ivar_ref i (u ++ zf_extra o) (zf_ao o) (zf_alloc o) (zf_fl o)) as [[[[i1 used] outb] rc] m] eqn:ES.
  unfold RQ, zq_st in R. cbn [fst snd] in R. destruct R as [RJ1 _].
  assert (Hu1 : zlength (skipn (Z.to_nat used) (u ++ zf_extra o)) <= 65536)
    by (pose proof (zlength_skipn_le (Z.to_nat used) (u ++ zf_extra o)); lia).
  assert (HD1 : forall ops1 o' ops2, ops = ops1 ++ o' :: ops2 -> zf_extra o' <> [] ->
            snd (fst (fst (zrun ivar_ref i1 (skipn (Z.to_nat used) (u ++ zf_extra o)) ops1))) = []).
  { intros ops1 o' ops2 E Hne. specialize (HD (o :: ops1) o' ops2 (f_equal (cons o) E) Hne).
    cbn [zrun] in HD. rewrite ES in HD. cbv beta iota zeta in HD.
    destruct (zrun ivar_ref i1 (skipn (Z.to_nat used) (u ++ zf_extra o)) ops1) as [[[i2 u2] c2] o2].
    cbn [fst snd] in HD |- *. exact HD. }
  cbv beta iota zeta.
  rewrite (IH i1 (skipn (Z.to_nat used) (u ++ zf_extra o)) RJ1 Hu1 HF' HD1).
  reflexivity.
Qed.

End Agree.

(** ** 3. The budget instance for a stream, and the top *)

Definition B_of (n : Z) : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.RtBud :=
  {| OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.rt_bud := Z.max (2 ^ 64) (n + 6); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.rt_bud_ge := Z.le_max_l _ _ |}.

Theorem z1all_live : forall (ptr : Type) (p : ptr), Z1ALL p.
Proof.
  intros ptr p f w enc X iwb ops i' u codes outs HX HJ Hrt Hf Hao Ha Er Hfeed.
  pose proof (j1_window_of_frame f w enc X HJ) as Hw.
  pose proof (rt_iwb_ok_ok f w iwb Hw Hrt) as Hok.
  pose proof (j1_frame_bytes f w enc X HJ) as Hb.
  unfold RT_PIECE_MAX in HX, Hao. destruct Hfeed as (Hfe & Hfd). unfold RT_PIECE_MAX in Hfe.
  assert (Hen : zlength enc <= @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.rt_bud (B_of (zlength enc)) - 6) by (unfold B_of; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.rt_bud]; lia).
  assert (HJ0 : RJ (iW [] p iwb) (iW [] p iwb)) by exact (rj_iW p [] iwb Hok).
  assert (HF : Forall (fun o => zlength (zf_extra o) <= 65536 /\ 0 <= zf_ao o <= 65536) ops).
  { apply Forall_forall. intros o Ho. rewrite Forall_forall in Hfe, Hao.
    specialize (Hfe o Ho). specialize (Hao o Ho). cbn beta in Hfe, Hao. lia. }
  pose proof (@zrun_agree (B_of (zlength enc)) ptr ops (iW [] p iwb) [] HJ0 ltac:(unfold zlength; cbn; lia) HF Hfd)
    as AG.
  rewrite Er, <- (x_iW ptr [] p iwb) in AG.
  assert (HfU : exists rest, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zfed (map conv ops) ++ rest = enc) by (rewrite zfed_conv; exact Hf).
  assert (HaoU : Forall (fun o => 0 < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zf_ao o <= 65536) (map conv ops))
    by (apply Forall_map; eapply Forall_impl; [| exact Hao]; intros o Ho; exact Ho).
  assert (HaU : Forall (fun o => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.zf_alloc o <> None) (map conv ops))
    by (apply Forall_map; eapply Forall_impl; [| exact Ha]; intros o Ho; exact Ho).
  assert (HOK : forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.RtGlueIface.rt_iwb_ok (f2u f) w iwb' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iwb_ok iwb')
    by (intros iwb' H'; exact (x_iwbok iwb' (rt_iwb_ok_ok f w iwb' Hw (x_rtiwb_back f w iwb' H')))).
  assert (HHD : forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.RtGlueIface.rt_iwb_ok (f2u f) w iwb' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Top.hdr_ok iwb' enc)
    by (intros iwb' H'; exact (x_hdr iwb' enc (hdr_ok_of_J1 f w enc X iwb' HJ (x_rtiwb_back f w iwb' H')))).
  assert (HWE : forall iwb', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.RtGlueIface.rt_iwb_ok (f2u f) w iwb' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iwbits iwb' <> 0 ->
            0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1Frame.j1_weff w <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iwbits iwb' /\ 0 < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.iwbits iwb' <= 15).
  { intros iwb' H' Hnz. rewrite x_iwbits, x_weff in *.
    exact (weff_le_iwbits f w iwb' Hw (x_rtiwb_back f w iwb' H') Hnz). }
  destruct (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z2AllU.z1_all_u (B_of (zlength enc)) ptr p (f2u f) w enc X iwb (map conv ops) i' u codes outs Hen HX
              (x_frame f w enc X HJ) (x_rtiwb f w iwb Hrt) Hb HOK HHD HWE HfU HaoU HaU AG) as (C1 & C2 & C3).
  split; [exact C1|]. split; [exact C2|].
  intros Hin. destruct (C3 Hin) as (D1 & D2 & D3). rewrite zfed_conv in D3.
  split; [exact D1|]. split; [exact D2 | exact D3].
Qed.

Theorem z1small64_live : forall (ptr : Type) (p : ptr), Z1SMALL64 p.
Proof. intros ptr p. exact (z1all_small64 ptr p (z1all_live ptr p)). Qed.
