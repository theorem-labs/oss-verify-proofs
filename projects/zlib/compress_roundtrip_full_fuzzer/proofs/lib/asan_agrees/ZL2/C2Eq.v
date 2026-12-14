(** * ZL2.C2Eq — c2_eq (              ,           , NEW): RT's compress2 answers what S5's compress2 answers.

    [c2_eq4 rt_compress2]: for every input of at most 2^28 bytes, every level -1..9 and the room compressBound,
    when the S5 harness compress2 loop ([c2_pure the_zapiC]) answers [(out, tout, e)], RT's [rt_compress2] answers
    [(e, out)].  This is unit-d's RtC2Arm.c2_eq with the four premises its only user c2_arm_msim has in hand (room =
    compressBound, |src| <= 2^28, bytes, level -1..9; note       ).

    Route: level -1 is level 6 on both sides (both inits map Z_DEFAULT_COMPRESSION to 6 before reading it); RT's
    compress2 succeeds with bytes c (D5Close.dh5_rt_holds), which is ZRepro.zr_deflate's answer; S5's first deflate
    call returns Z_STREAM_END with the same bytes (DTop28.br_compress_call28, compress_fuzzer's DTop at 2^28); the
    S5 loop stops after that call (C2Bound28.c2_first28). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim ZApi ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require ZIface ZApiInst ZApiInstC Deflate HarnessCompress.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface asan_agrees.ZL2.D5Compress2 asan_agrees.ZL2.D5Close.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Bridge.C2Bound28.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require DTop28.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module ZDf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate expanded *)
(* kitfix4 alias stage: Module ZHC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessCompress expanded *)
(* kitfix4 alias stage: Module ZAC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC expanded *)
(* kitfix4 alias stage: Module RC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Chunk expanded *)

(** the equality, with the four premises of its one user *)
Definition c2_eq4 (rtc2 : list Z -> Z -> Z -> Z * list Z) : Prop :=
  forall (src : list Z) (room lv : Z) out tout e,
    -1 <= lv <= 9 -> 0 <= rlen src <= 268435456 -> room = ZApiC.zc_bound the_zapiC (rlen src) ->
    Forall (fun x => 0 <= x < 256) src ->
    c2_pure the_zapiC room src lv = Some (out, tout, e) -> rtc2 src room lv = (e, out).

(** level -1 is level 6: RT *)
Lemma defl_init2_m1 : forall m w ml st, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.defl_init2 (-1) m w ml st = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.defl_init2 6 m w ml st.
Proof. intros. reflexivity. Qed.

Lemma rt_c2_m1 : forall X b, rt_compress2 X b (-1) = rt_compress2 X b 6.
Proof. intros X b. unfold rt_compress2, PD.defl_new. rewrite defl_init2_m1. reflexivity. Qed.

(** level -1 is level 6: S5 *)
Lemma dinitC_m1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessCompress.dinitC (-1) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessCompress.dinitC 6.
Proof. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessCompress.dinitC, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessCompress.dinitC_run. reflexivity. Qed.

Lemma zdc_init_m1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC.zdc_init (-1) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC.zdc_init 6.
Proof. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC.zdc_init, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessCompress.dsC, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessCompress.dzC. rewrite dinitC_m1. reflexivity. Qed.

Lemma c2_pure_m1 : forall N src, c2_pure the_zapiC N src (-1) = c2_pure the_zapiC N src 6.
Proof.
  intros N src. unfold c2_pure, c2_loop, c2_x0.
  change (dc_init the_zapiC (-1)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC.zdc_init (-1)).
  change (dc_init the_zapiC 6) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC.zdc_init 6).
  rewrite zdc_init_m1. reflexivity.
Qed.

(** RT's compress2 at compressBound succeeds exactly when zr_deflate does, with the same bytes *)
Lemma zr_deflate_of_rt_c2 : forall L X c,
  rt_compress2 X (rt_cbound (rlen X)) L = (RZ_OK, c) -> ZRepro.zr_deflate L 15 X = Some c.
Proof.
  intros L X c H. unfold rt_compress2, rt_cbound in H. unfold ZRepro.zr_deflate.
  change (rlen X) with (Chunk.zlen X) in H.
  destruct (PD.defl_new L 8 15 8 ZR.ZR_STRATEGY) as [s0|];
    [|apply (f_equal fst) in H; vm_compute in H; discriminate H].
  destruct (PD.deflate PB.Z_FINISH _) as [code s2|];
    [|apply (f_equal fst) in H; vm_compute in H; discriminate H].
  destruct (Z.eqb code PB.Z_STREAM_END).
  - apply (f_equal snd) in H. cbn [snd] in H. rewrite H. reflexivity.
  - exfalso. destruct (Z.eqb code PB.Z_OK) eqn:Eok; apply (f_equal fst) in H; cbn [fst] in H.
    + vm_compute in H. discriminate H.
    + subst code. vm_compute in Eok. discriminate Eok.
Qed.

Theorem c2_eq4_rt : c2_eq4 rt_compress2.
Proof.
  intros src room lv out tout e Hlv Hn Hroom Hb Hc2.
  (* level -1 is 6 on both sides *)
  assert (HL : exists L, 0 <= L <= 9 /\ c2_pure the_zapiC room src lv = c2_pure the_zapiC room src L
                         /\ rt_compress2 src room lv = rt_compress2 src room L).
  { destruct (Z.eq_dec lv (-1)) as [->|Hne].
    - exists 6. split; [lia|]. split; [apply c2_pure_m1 | apply rt_c2_m1].
    - exists lv. split; [lia|]. split; reflexivity. }
  destruct HL as (L & HL & E1 & E2). rewrite E1 in Hc2. rewrite E2. clear E1 E2.
  assert (Hz0 : zlength src = rlen src) by reflexivity.
  assert (Hn' : zlength src <= 268435456) by (rewrite Hz0; lia).
  (* the room *)
  assert (Hrm : room = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate.compressBound_m (zlength src)) by (rewrite Hroom, Hz0; reflexivity).
  assert (Hcb : rt_cbound (rlen src) = room).
  { rewrite Hrm, Hz0. unfold rt_cbound. symmetry. apply DMatchIface.dm_compress_bound. lia. }
  (* RT *)
  destruct (dh5_rt_holds src L Hb ltac:(lia) ltac:(unfold RT_INPUT_CAP; lia)) as (c & Hrt & _).
  pose proof (zr_deflate_of_rt_c2 L src c Hrt) as Hz.
  rewrite Hcb in Hrt. rewrite Hrt.
  (* S5's first call *)
  pose proof (DTop28.br_compress_call28 L src c HL Hb Hn' Hz) as Hs5.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC.zdc_deflate src (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC.zdc_init L) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate.compressBound_m (ZIface.zlength src)) 4)
    as [[[ds' consumed] o] rc] eqn:Ed.
  cbv beta iota in Hs5.
  destruct Hs5 as (-> & -> & Hcons & Htot & _ & Hlen).
  (* S5's loop stops there *)
  pose proof (C2Bound28.c2_first28 L src c ds' consumed HL Hn' Hcons Ed Htot Hlen) as Hfirst.
  change OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC.zinstC with the_zapiC in Hfirst. rewrite <- Hrm in Hfirst.
  rewrite Hfirst in Hc2. injection Hc2 as <- _ <-.
  reflexivity.
Qed.
