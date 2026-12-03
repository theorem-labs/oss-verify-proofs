(* Experiment 9: helpers for the post-call engine states of fuzz_get_buffer2's success path:
   env_s (registers 20 + i, saved words 61..68, values 70..88), regs_ok for sg_regsX, chunk transport. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd EngBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Eng Gb2Eng2.
Import ListNotations.
Open Scope Z_scope.

Definition env_s (regs fr : bvmap 5 word) (sv : nat -> word) (xv : nat -> Z) : env :=
  mkEnv (fun n => if Nat.leb 20 n && Nat.ltb n 52 then getr regs (Z_to_bv 5 (Z.of_nat (n - 20)))
                  else if Nat.leb 61 n && Nat.ltb n 69 then sv (n - 61)%nat
                  else if Nat.leb 70 n && Nat.ltb n 89 then Z_to_bv 64 (xv (n - 70)%nat)
                  else if Nat.leb 100 n && Nat.ltb n 132 then reg_get fr (Z_to_bv 5 (Z.of_nat (n - 100)))
                  else Z_to_bv 64 0)
        (fun _ => []).
Lemma sg_regs_ok : forall regs fr sv xv x19, getr regs 10%bv = Z_to_bv 64 0 ->
  getr regs 19%bv = sv_denot (env_s regs fr sv xv) x19 ->
  regs_ok (env_s regs fr sv xv) (sg_regsX x19) regs.
Proof.
intros regs fr sv xv x19 H10 H19 r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- getr ?rr ?r = _ =>
    let v := eval vm_compute in (sr_get (sg_regsX x19) r) in
    change (getr rr r = sv_denot (env_s regs fr sv xv) v) end;
  first [reflexivity | rewrite denot_off0; reflexivity | exact H10 | exact H19] |]).
lia.
Qed.
Lemma sg_regsXY_ok : forall regs fr sv xv x10 x19, getr regs 10%bv = sv_denot (env_s regs fr sv xv) x10 ->
  getr regs 19%bv = sv_denot (env_s regs fr sv xv) x19 ->
  regs_ok (env_s regs fr sv xv) (sg_regsXY x10 x19) regs.
Proof.
intros regs fr sv xv x10 x19 H10 H19 r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- getr ?rr ?r = _ =>
    let v := eval vm_compute in (sr_get (sg_regsXY x10 x19) r) in
    change (getr rr r = sv_denot (env_s regs fr sv xv) v) end;
  first [reflexivity | rewrite denot_off0; reflexivity | exact H10 | exact H19] |]).
lia.
Qed.
Lemma s_fregs_ok : forall regs fr sv xv, fregs_ok (env_s regs fr sv xv) frs fr.
Proof.
intros regs fr sv xv r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- reg_get ?rr ?r = _ =>
    let v := eval vm_compute in (sfr_get frs r) in change (reg_get rr r = sv_denot (env_s regs fr sv xv) v) end;
  rewrite denot_off0; reflexivity |]).
lia.
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* a chunk stays valid when its bytes are unchanged and its value denotes the same in the new environment *)
Lemma chunk_transport : forall E E' m m' base ch,
  chunk_ok zsegs E m base ch ->
  (forall i, 0 <= i < c_len ch -> mbyte zsegs m' (base + c_off ch + i) = mbyte zsegs m (base + c_off ch + i)) ->
  (forall i, cbyte zsegs E' (base + c_off ch) (c_val ch) i = cbyte zsegs E (base + c_off ch) (c_val ch) i) ->
  chunk_ok zsegs E' m' base ch.
Proof.
intros E E' m m' base ch Hc Hm Hv i Hi. destruct (Hc i Hi) as (b & Hb1 & Hb2). exists b. split.
- rewrite Hv. exact Hb1.
- rewrite Hm by exact Hi. exact Hb2.
Qed.
(* a region stays valid when the bytes of its extent are unchanged (and its window stays writable) and its chunk
   values denote the same in the new environment *)
Lemma region_transport : forall E E' m m' r,
  region_ok zsegs E m r -> region_wf r = true ->
  base_val E' (r_base r) = base_val E (r_base r) ->
  (forall ch, In ch (r_chunks r) -> forall i,
     cbyte zsegs E' (base_val E (r_base r) + c_off ch) (c_val ch) i = cbyte zsegs E (base_val E (r_base r) + c_off ch) (c_val ch) i) ->
  (forall o, r_lo r <= o < r_hi r -> mbyte zsegs m' (base_val E (r_base r) + o) = mbyte zsegs m (base_val E (r_base r) + o) /\
     (writable_at zsegs m (base_val E (r_base r) + o) <-> writable_at zsegs m' (base_val E (r_base r) + o))) ->
  region_ok zsegs E' m' r.
Proof.
intros E E' m m' r (H0 & H1 & Hw & Hc) Hwf Hb Hv Hm. unfold region_ok. rewrite Hb.
unfold region_wf in Hwf. apply andb_prop in Hwf as [Hwf Hci]. apply andb_prop in Hwf as [Hlh Hwin].
apply Z.leb_le in Hlh. rewrite forallb_forall in Hci.
split; [exact H0|]. split; [exact H1|]. split.
- intros o Ho. apply orb_prop in Hwin as [Hx|Hx]; [apply Z.leb_le in Hx; lia|].
  apply andb_prop in Hx as [Hx1 Hx2]. apply Z.leb_le in Hx1. apply Z.leb_le in Hx2.
  apply (proj2 (Hm o ltac:(lia))). apply Hw. exact Ho.
- rewrite Forall_forall in Hc |- *. intros ch Hin.
  pose proof (Hci ch Hin) as Hi. unfold chunk_inside in Hi. apply andb_prop in Hi as [Hi Hn]. apply andb_prop in Hi as [Hi1 Hi2].
  apply Z.leb_le in Hi1. apply Z.leb_le in Hi2.
  apply (chunk_transport E E' m m' _ ch (Hc ch Hin)); [|exact (Hv ch Hin)].
  intros i Hi'. replace (base_val E (r_base r) + c_off ch + i) with (base_val E (r_base r) + (c_off ch + i)) by lia.
  apply (proj1 (Hm (c_off ch + i) ltac:(lia))).
Qed.
End NativeWorldImage.
