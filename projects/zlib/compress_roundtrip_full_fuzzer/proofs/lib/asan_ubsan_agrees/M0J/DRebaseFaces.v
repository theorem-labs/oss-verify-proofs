(*                           (          s1, round B of the 1.4 top, the M0J re-point class): rt14 REPLACE of live
   M0J/DRebaseFaces.v md5                                  (unit-d text): the harness call is the 1.4 one,
   D4d14.rt_dcall14 RtDeflate14.deflate (as the 1.4 DM0Tot states it,         m0j14), and the RD shift is
   M0J.DShiftE14.rd_shift_call14.  Edits marked [14]. *)
(** * M0J.DRebaseFaces — the deflate arms' faces of M0 modulo the output total (unit-d,           , r0, NEW;          
    s1: the arms' output-total premise [dtout + room + 2^17 < 2^64] is false at every size and goes).

    [DRebaseStmt.dm0w] is               's W3 relation (M0 at the zeroed pair, RT's output total >= 0, S5's the RT
    total mod 2^64), and [DRebaseDone.dm0w_call] its call step with no output premise.  What an arm reads besides:
    - [dm0w_call_tot]: one call moves RT's two totals by what it took and wrote (no mod: RT does not wrap), with NO
      output premise.  [DM0Tot.dm0_call_tot] at the zeroed pair [(tz sa, tzR t)], where its premise
      [0 + room + 2^17 < 2^64] holds, then the RD shift back to [t] (DShiftE.rd_shift_call_proved);
    - [dm0w_inv] / [dm0w_inv_15_8]: D6's walk invariant on [sa] itself: the zeroed state's, with [sa]'s own
      total_out put back by the set_strm kit (DRebaseTz.dinvq6G_tz the other way); [sa]'s total_out is in range
      because it is RT's total mod 2^64;
    - [dm0w_tout]: S5's output total is RT's mod 2^64, and RT's is >= 0.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require DeflateState Deflate DeflateSafe RefDeflSafeI1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge Require Import IRelArr IRelDefl IRelCall IRelCallC IRelCallR2 IRelCallL0
  IRelCallM5T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DEmit Require Import DEmitDefs BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DMatch Require Import DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzDA Require QZ_Core.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2.D4dLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2.D4d14 ubsan_agrees.ZL2.RtDeflate14.   (* [14] *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DShiftE14.                (* [14] *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Dp6_pat.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Dinv6.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Dinv6G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DCallRT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DM0Pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DM0Tot.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseTz.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DShiftE.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. Putting [sa]'s own stream back on the zeroed state *)

Lemma tz_back : forall s, s = DS.set_strm (tz s) (DS.ds_strm s).
Proof. intros s. destruct s; reflexivity. Qed.

Lemma dinvq6G_untz : forall x, Dinv6G.dinvq6G (tz x) -> 0 <= DS.cs_total_out (DS.ds_strm x) < 2 ^ 64 ->
  Dinv6G.dinvq6G x.
Proof.
  intros x ((Dd & Pg & Zk) & Q) Hr.
  split; [split; [|split]|].
  - rewrite (tz_back x). exact (RefDeflSafeI1.DD_set_strm _ _ Dd).
  - rewrite (tz_back x). exact (ZL2D6.Dp6_pat.PATG6_set_strm _ _ Pg).
  - destruct Zk as (Z1 & _ & Z3 & Z4). split; [exact Z1|]. split; [exact Hr|]. split; [exact Z3 | exact Z4].
  - rewrite (tz_back x). exact (QZ_Core.QZ_strm _ _ Q).
Qed.

Lemma dinvq6_untz : forall x, Dinv6.dinvq6 (tz x) -> 0 <= DS.cs_total_out (DS.ds_strm x) < 2 ^ 64 ->
  Dinv6.dinvq6 x.
Proof.
  intros x ((Dd & Pg & Ws & Hs & Ls & Zk) & Q) Hr.
  split; [split; [|split; [|split; [|split; [|split]]]]|].
  - rewrite (tz_back x). exact (RefDeflSafeI1.DD_set_strm _ _ Dd).
  - rewrite (tz_back x). exact (ZL2D6.Dp6_pat.PATG6_set_strm _ _ Pg).
  - exact Ws.
  - exact Hs.
  - exact Ls.
  - destruct Zk as (Z1 & _ & Z3 & Z4). split; [exact Z1|]. split; [exact Hr|]. split; [exact Z3 | exact Z4].
  - rewrite (tz_back x). exact (QZ_Core.QZ_strm _ _ Q).
Qed.

(** ** 2. The faces *)

Lemma dm0w_tout : forall sa t, dm0w sa t ->
  DS.cs_total_out (DS.ds_strm sa) = RD.zs_totalout (RD.d_strm t) mod 2 ^ 64 /\ 0 <= RD.zs_totalout (RD.d_strm t).
Proof. intros sa t (_ & Hnn & Hmod). split; [exact Hmod | exact Hnn]. Qed.

Lemma dm0w_tout_range : forall sa t, dm0w sa t -> 0 <= DS.cs_total_out (DS.ds_strm sa) < 2 ^ 64.
Proof. intros sa t (_ & _ & Hmod). rewrite Hmod. apply Z.mod_pos_bound. lia. Qed.

Lemma dm0w_inv : forall sa t, dm0w sa t -> Dinv6G.dinvq6G sa.
Proof.
  intros sa t H. pose proof (dm0w_tout_range sa t H) as Hr. destruct H as (H0 & _).
  exact (dinvq6G_untz sa (dm0_inv _ _ H0) Hr).
Qed.

Lemma dm0w_inv_15_8 : forall sa t, dm0w sa t -> rt_bi_g 15 8 t -> Dinv6.dinvq6 sa.
Proof.
  intros sa t H G. pose proof (dm0w_tout_range sa t H) as Hr. destruct H as (H0 & _).
  exact (dinvq6_untz sa (dm0_inv_15_8 _ _ H0 (DRebaseTz.rt_bi_g_tzR 15 8 t G)) Hr).
Qed.

(** one call moves RT's totals by what it took and wrote, with no output-total premise *)
Theorem dm0w_call_tot : forall sa t din room fl rc t1 used made,
  dm0w sa t ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  RD.zs_totalin (RD.d_strm t) mod 2 ^ 64 + Chunk.zlen din < 2 ^ 32 ->
  m2f fl ->
  (D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl = (rc, t1, used, made) ->   (* [14] *)
  RD.zs_totalin (RD.d_strm t1) = RD.zs_totalin (RD.d_strm t) + used
  /\ RD.zs_totalout (RD.d_strm t1) = RD.zs_totalout (RD.d_strm t) + Chunk.zlen made.
Proof.
  intros sa t din room fl rc t1 used made (H0 & Hnn & _) Hb Hdl Hroom Hti Hfl E.
  set (T := RD.zs_totalout (RD.d_strm t)) in *.
  pose proof (DShiftE14.rd_shift_call14 T (tzR t) din room fl) as Esh.   (* [14] *)
  unfold T in Esh. rewrite (shift_tzR t Hnn) in Esh. fold T in Esh.
  destruct (D4d14.rt_dcall14 RtDeflate14.deflate (tzR t) din room fl) as [[[rc0 t10] used0] made0] eqn:E0.   (* [14] *)
  rewrite E in Esh. injection Esh as Erc Et1 Eu Em. subst rc t1 used made.
  assert (Hti0 : RD.zs_totalin (RD.d_strm (tzR t)) mod 2 ^ 64 + Chunk.zlen din < 2 ^ 32)
    by (destruct t; destruct d_strm; exact Hti).
  assert (Hto0 : RD.zs_totalout (RD.d_strm (tzR t)) + room + 2 ^ 17 < 2 ^ 64)
    by (destruct t; destruct d_strm; cbn; lia).
  destruct (DM0Tot.dm0_call_tot (tz sa) (tzR t) din room fl rc0 t10 used0 made0 H0 Hb Hdl Hroom Hti0 Hto0 Hfl E0)
    as (Ti & To).
  replace (RD.zs_totalin (RD.d_strm (SH.shift_out T t10))) with (RD.zs_totalin (RD.d_strm t10))
    by (destruct t10; destruct d_strm; reflexivity).
  replace (RD.zs_totalout (RD.d_strm (SH.shift_out T t10))) with (RD.zs_totalout (RD.d_strm t10) + T)
    by (destruct t10; destruct d_strm; reflexivity).
  rewrite Ti, To.
  replace (RD.zs_totalin (RD.d_strm (tzR t))) with (RD.zs_totalin (RD.d_strm t))
    by (destruct t; destruct d_strm; reflexivity).
  replace (RD.zs_totalout (RD.d_strm (tzR t))) with 0 by (destruct t; destruct d_strm; reflexivity).
  split; lia.
Qed.
