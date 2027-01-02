(* SPDX-License-Identifier: MIT *)
(** memset(p, 0, n) as the FnForm2 contract [Gb2SpecN.S_memset0n] with stack bound 0, proved from the root's
    machine-level memset theorem [Mset0.src0_memset] (the routine as compiled at the memset symbol: it touches no
    stack, clobbers a1..a6, and writes exactly the n target bytes).  The allocator invariant is carried over the write
    by [Y216Impl0.MR_after] (the target bytes are not owned).  The bridge has the shape of [Alloc/FreeBridge.v]:
    the machine theorem gives the run, the contract post is read off its final memory. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YH03.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare SeqExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d YN01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Mset0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Spec Gb2SpecN.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma U64m : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a.
Proof. intros a Ha. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.

Theorem memset0n_holds : s_holds API (S_memset0n 0) MEMSET.
Proof.
intros [fx L A regs mem md] [pp n] ((Hfrm & Harg & Hcp) & Hfp & (Hp0 & Hn0 & Hpn & Hw & Hno)).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_memset0n] in *.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
assert (G10 : getr regs 10%bv = Z_to_bv 64 pp) by exact (Harg 0%nat pp eq_refl ltac:(lia)).
assert (G11 : getr regs 11%bv = Z_to_bv 64 0) by exact (Harg 1%nat 0 eq_refl ltac:(lia)).
assert (G12 : getr regs 12%bv = Z_to_bv 64 n) by exact (Harg 2%nat n eq_refl ltac:(lia)).
(* the target, as a word *)
set (d := Z_to_bv 64 pp).
assert (Hd : bv_unsigned d = pp) by (unfold d; apply U64m; lia).
assert (Hnw : bv_unsigned (Z_to_bv 64 n) = Z.of_nat (Z.to_nat n)) by (rewrite Z2Nat.id, U64m by lia; reflexivity).
assert (Hst : store_ok zsegs mem d (Z.to_nat n) = true).
{ unfold d. apply writable_store_ok; [lia | rewrite Z2Nat.id; lia |].
  intros x Hx. rewrite Z2Nat.id in Hx by lia. replace x with (pp + (x - pp)) by lia. apply Hw. lia. }
destruct (@src0_memset native_image_ctx fx d (Z_to_bv 64 0) (Z_to_bv 64 n) (Z.to_nat n) mem (seg_rom zsegs) regs G10 G11 G12
    Hnw Hst ltac:(rewrite Hd, Z2Nat.id by lia; lia)) as (regs' & Hms & Q10 & Qr).
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
replace (Z_to_bv 64 MEMSET) with (Z_to_bv 64 YH03.src0_A_memset) by reflexivity.
apply (SR_msteps zsegs _ _ md _ Hh0 Hlz Hms). apply SR_ret.
rewrite (Hret : v_jalr (getr regs 1) 0 = getr regs 1).
set (mem' := CatExec.wbytes mem d (repeat (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 0) mod 256)) (Z.to_nat n))).
assert (M' : forall x : word, mem' x = if (pp <=? bv_unsigned x) && (bv_unsigned x <? pp + n) then Some (Z_to_bv 8 0) else mem x).
{ intros x. unfold mem'. rewrite wbytes_repeat_spec by (rewrite Hd, Z2Nat.id by lia; lia). rewrite Hd, Z2Nat.id by lia. reflexivity. }
clearbody mem'.
assert (OUT : forall x : word, ~ (pp <= bv_unsigned x < pp + n) -> mem' x = mem x).
{ intros x Hx. rewrite M'. destruct ((pp <=? bv_unsigned x) && (bv_unsigned x <? pp + n)) eqn:E; [|reflexivity].
  apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia. }
assert (IN : forall a, pp <= a < pp + n -> mem' (Z_to_bv 64 a) = Some (Z_to_bv 8 0)).
{ intros a Ha. rewrite M', U64m by lia.
  replace ((pp <=? a) && (a <? pp + n)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  reflexivity. }
assert (Wkeep : forall a, writable_at zsegs mem a -> writable_at zsegs mem' a).
{ intros a Ha. unfold writable_at, wview in *. rewrite M'. destruct (_ && _); [discriminate | exact Ha]. }
assert (MR' : MR L A mem' md).
{ apply (MR_after API AX L A mem mem' md (fun a => pp <= a < pp + n) HMR).
  - intros a. lia.
  - exact OUT.
  - intros a Ha. replace a with (pp + (a - pp)) by lia. apply Hno. lia.
  - intros a Ha _. unfold writable_at, wview. rewrite IN by exact Ha. discriminate. }
assert (NE : forall (r : Z) (k : reg), 0 <= r < 32 -> bv_unsigned k <> r -> Z_to_bv 5 r <> k).
{ intros r k Hr Hk E. apply Hk. rewrite <- E. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. }
exists (FS fx L A regs' mem' md). left. split; [reflexivity|].
split; [|split].
- split; [split; [exact Hfrm | intros r; reflexivity]|]. split; [|exact MR'].
  intros r Hr. unfold callee_saved in Hr. apply Qr; apply NE; try lia; intros Hk; vm_compute in Hk; lia.
- intros x Hx. unfold scratch_k in Hx. cbn [sc_stk S_memset0n] in Hx. destruct Hx as [Hx|Hx]; [lia|]. apply Wkeep. apply Herr. exact Hx.
- exists (HS L A mem' md). split.
  + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros a _ _. split; [reflexivity | tauto].
  + cbn [sc_ret S_memset0n]. split; [|split].
    * split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros a Ha Hn. cbn [h_mem].
      assert (E : mem' (Z_to_bv 64 a) = mem (Z_to_bv 64 a)) by (apply OUT; rewrite U64m by lia; exact Hn).
      split; [unfold mbyte; rewrite E; reflexivity | unfold writable_at, wview; rewrite E; tauto].
    * intros i Hi. unfold bytes_zero, mbyte. cbn [h_mem]. rewrite IN by lia. reflexivity.
    * intros i Hi. cbn [h_mem]. unfold writable_at, wview. rewrite IN by lia. discriminate.
Qed.
End c.
End NativeWorldImage.
Print Assumptions memset0n_holds.
