(* SPDX-License-Identifier: MIT *)
(** memcpy(dst, src, n) for non-overlapping ranges as the FnForm2 contract [LibcSpec.S_memcpy] with stack bound 0,
    proved from the root's machine-level memcpy theorem [YN3b.src0_memcpy] (the routine as compiled at the memcpy
    symbol: it touches no stack, clobbers t0-t3 and a1-a7, and writes exactly the n target bytes with the source
    bytes).  Same bridge shape as [MsetN]: the machine theorem gives the run, the allocator invariant is carried
    over the write by [MRAfter.MR_after] (the target bytes are not owned), the post is read off the final memory. *)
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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK1b.

Import ListNotations.
Open Scope Z_scope.

(* Ported 2026-11-17 from LibcSpec.v and McpyN.v of the contributor's QOI proof (not in this repository): the memcpy contract
   and its proof from this root's YN3b.src0_memcpy; MEMCPY is the root's own symbol address. *)
Definition MEMCPY : Z := YH03.src0_A_memcpy.
Section spec.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
Definition wcells (h : hstate) (a n : Z) : Prop := forall i, 0 <= i < n -> writable_at zsegs (h_mem h) (a + i).
Definition ncells (h : hstate) (a n : Z) : Prop := forall i, 0 <= i < n -> ~ owned B (h_L h) (h_A h) (a + i).
Definition rcells (h : hstate) (a n : Z) : Prop := forall i, 0 <= i < n -> exists b, mbyte zsegs (h_mem h) (a + i) = Some b.
Variables (MCstk : Z).
Definition S_memcpy : scontract (Z * Z * Z) :=
  SC MCstk (fun a => let '(dst, src, n) := a in [dst; src; n]) (fun _ a x => let '(dst, src, n) := a in dst <= x < dst + n \/ src <= x < src + n)
     (fun h a => let '(dst, src, n) := a in 0 <= dst /\ 0 <= src /\ 0 <= n /\ dst + n < 2 ^ 64 /\ src + n < 2 ^ 64 /\
        (dst + n <= src \/ src + n <= dst) /\ wcells h dst n /\ ncells h dst n /\ rcells h src n)
     (fun h a h' _ => let '(dst, src, n) := a in hsame (fun x => dst <= x < dst + n) h h' /\ wcells h' dst n /\
        forall i, 0 <= i < n -> mbyte zsegs (h_mem h') (dst + i) = mbyte zsegs (h_mem h) (src + i))
     s_noexit.
End c.
End spec.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma U64c : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a.
Proof. intros a Ha. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. Qed.

Definition dflt (o : option byte) : byte := match o with Some b => b | None => Z_to_bv 8 0 end.
Fixpoint rdl (m : word -> option byte) (a : Z) (k : nat) : list byte :=
  match k with O => [] | S k' => dflt (mbyte zsegs m a) :: rdl m (a + 1) k' end.
Lemma rdl_len : forall m k a, length (rdl m a k) = k.
Proof. intros m k. induction k as [|k IH]; intros a; cbn [rdl length]; [reflexivity | rewrite IH; reflexivity]. Qed.
Lemma rdl_nth : forall m k a i, (i < k)%nat -> nth_error (rdl m a k) i = Some (dflt (mbyte zsegs m (a + Z.of_nat i))).
Proof.
intros m k. induction k as [|k IH]; intros a i Hi; [lia|]. destruct i as [|i]; cbn [rdl nth_error].
- rewrite Z.add_0_r. reflexivity.
- rewrite IH by lia. replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. reflexivity.
Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.

Theorem memcpy_holds : s_holds API (S_memcpy 0) MEMCPY.
Proof.
intros [fx L A regs mem md] [[dst src] n] ((Hfrm & Harg & Hcp) & Hfp & (Hd0 & Hs0 & Hn0 & Hdn & Hsn & Hdisj & Hw & Hno & Hrd)).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_memcpy] in *.
unfold rcells, wcells, ncells in Hrd, Hw, Hno. cbn [hs h_mem h_L h_A s_mem s_L s_A] in Hrd, Hw, Hno.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
assert (G10 : getr regs 10%bv = Z_to_bv 64 dst) by exact (Harg 0%nat dst eq_refl ltac:(lia)).
assert (G11 : getr regs 11%bv = Z_to_bv 64 src) by exact (Harg 1%nat src eq_refl ltac:(lia)).
assert (G12 : getr regs 12%bv = Z_to_bv 64 n) by exact (Harg 2%nat n eq_refl ltac:(lia)).
set (bs := rdl mem src (Z.to_nat n)).
assert (Hlen : length bs = Z.to_nat n) by apply rdl_len.
assert (Hbs : forall i, 0 <= i < n -> mbyte zsegs mem (src + i) = nth_error bs (Z.to_nat i)).
{ intros i Hi. unfold bs. rewrite rdl_nth by lia. rewrite Z2Nat.id by lia.
  destruct (Hrd i Hi) as (b & Hb). rewrite Hb. reflexivity. }
assert (Hrdn : rdn zsegs mem (Z_to_bv 64 src) (length bs) = Some bs).
{ apply (proj2 (rdn_mbytes zsegs mem (length bs) src bs)). split; [reflexivity|].
  intros i Hi. rewrite Hlen in Hi. rewrite (Hbs (Z.of_nat i)) by lia. rewrite Nat2Z.id. reflexivity. }
assert (Hd : bv_unsigned (Z_to_bv 64 dst) = dst) by (apply U64c; lia).
assert (Hs : bv_unsigned (Z_to_bv 64 src) = src) by (apply U64c; lia).
assert (Hnw : bv_unsigned (Z_to_bv 64 n) = Z.of_nat (length bs)) by (rewrite Hlen, Z2Nat.id, U64c by lia; reflexivity).
assert (Hst : store_ok zsegs mem (Z_to_bv 64 dst) (length bs) = true).
{ apply writable_store_ok; [lia | rewrite Hlen, Z2Nat.id; lia |].
  intros x Hx. rewrite Hlen, Z2Nat.id in Hx by lia. replace x with (dst + (x - dst)) by lia. apply Hw. lia. }
destruct (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3b.src0_memcpy native_image_ctx fx bs (Z_to_bv 64 dst) (Z_to_bv 64 src) (Z_to_bv 64 n)
    mem (seg_rom zsegs) regs G10 G11 G12 Hnw Hrdn Hst ltac:(rewrite Hd, Hlen, Z2Nat.id by lia; lia)
    ltac:(rewrite Hs, Hlen, Z2Nat.id by lia; lia) ltac:(rewrite Hd, Hs, Hlen, Z2Nat.id by lia; lia)) as (regs' & Hms & Q10 & Qr).
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
replace (Z_to_bv 64 MEMCPY) with (Z_to_bv 64 YH03.src0_A_memcpy) by reflexivity.
apply (SR_msteps zsegs _ _ md _ Hh0 Hlz Hms). apply SR_ret.
rewrite (Hret : v_jalr (getr regs 1) 0 = getr regs 1).
set (mem' := wbytes mem (Z_to_bv 64 dst) bs) in *.
assert (MB : forall x, 0 <= x < 2 ^ 64 -> mbyte zsegs mem' x =
    if (dst <=? x) && (x <? dst + n) then nth_error bs (Z.to_nat (x - dst)) else mbyte zsegs mem x).
{ intros x Hx. unfold mem'. rewrite wbytes_mbyte by (rewrite ?Hlen, ?Z2Nat.id by lia; lia). rewrite Hlen, Z2Nat.id by lia. reflexivity. }
assert (RAW : forall x : word, ~ (dst <= bv_unsigned x < dst + n) -> mem' x = mem x).
{ intros x Hx. unfold mem'. destruct (Z_lt_ge_dec (bv_unsigned x) dst) as [Lt|Ge].
  - apply wbytes_below; rewrite Hd; [rewrite Hlen, Z2Nat.id by lia; lia | exact Lt].
  - apply wbytes_above. rewrite Hd, Hlen, Z2Nat.id by lia. lia. }
assert (Wkeep : forall a, writable_at zsegs mem a -> writable_at zsegs mem' a).
{ intros a Ha. exact (wview_grows zsegs mem mem' _ (wbytes_grows bs mem _) Ha). }
clearbody mem'.
assert (IN : forall i, 0 <= i < n -> mbyte zsegs mem' (dst + i) = mbyte zsegs mem (src + i)).
{ intros i Hi. rewrite MB by lia.
  replace ((dst <=? dst + i) && (dst + i <? dst + n)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  rewrite Hbs by exact Hi. f_equal. lia. }
assert (MR' : MR L A mem' md).
{ apply (MR_after API AX L A mem mem' md (fun a => dst <= a < dst + n) HMR).
  - intros a. lia.
  - exact RAW.
  - intros a Ha. replace a with (dst + (a - dst)) by lia. apply Hno. lia.
  - intros a Ha _. apply Wkeep. replace a with (dst + (a - dst)) by lia. apply Hw. lia. }
assert (NE : forall (r : Z) (k : reg), 0 <= r < 32 -> bv_unsigned k <> r -> Z_to_bv 5 r <> k).
{ intros r k Hr Hk E. apply Hk. rewrite <- E. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. }
exists (FS fx L A regs' mem' md). left. split; [reflexivity|].
split; [|split].
- split; [split; [exact Hfrm | intros r; reflexivity]|]. split; [|exact MR'].
  intros r Hr. unfold callee_saved in Hr. apply Qr; apply NE; try lia; intros Hk; vm_compute in Hk; lia.
- intros x Hx. unfold scratch_k in Hx. cbn [sc_stk S_memcpy] in Hx. destruct Hx as [Hx|Hx]; [lia|]. apply Wkeep. apply Herr. exact Hx.
- exists (HS L A mem' md). split.
  + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros a _ _. split; [reflexivity | tauto].
  + cbn [sc_ret S_memcpy]. split; [|split].
    * split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros a Ha Hn. cbn [h_mem].
      assert (E : mem' (Z_to_bv 64 a) = mem (Z_to_bv 64 a)) by (apply RAW; rewrite U64c by lia; exact Hn).
      split; [unfold mbyte; rewrite E; reflexivity | unfold writable_at, wview; rewrite E; tauto].
    * intros i Hi. cbn [h_mem]. apply Wkeep. apply Hw. exact Hi.
    * intros i Hi. cbn [h_mem]. exact (IN i Hi).
Qed.
End c.
End NativeWorldImage.
Print Assumptions memcpy_holds.
