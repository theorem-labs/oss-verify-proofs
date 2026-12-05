(* Experiment 8: the rule of consequence for FnForm2 summary contracts.
   s_holds S pc and S' asking more of the caller / promising less (same arguments, a larger stack area, a larger
   footprint, a stronger precondition, a weaker post) gives s_holds S' pc.  The one non-trivial side condition is
   Hkeep: the extra stack bytes [sp - stk', sp - stk) are outside S's scratch area, so S's post must say they stay
   writable (FnForm2's off_scratch only relates the post view to the final state, not to the entry state). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
Import ListNotations.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Lemma s_holds_conseq {Args} : forall (S S' : scontract Args) pc,
  s_holds API S pc ->
  (forall a, sc_a S' a = sc_a S a) ->
  0 <= sc_stk S <= sc_stk S' ->
  (forall h a x, sc_fp S h a x -> sc_fp S' h a x) ->
  (forall h a, sc_pre S' h a -> sc_pre S h a) ->
  (forall h a h' r, sc_pre S' h a -> sc_ret S h a h' r -> sc_ret S' h a h' r) ->
  (forall h a h' x, sc_pre S' h a -> sc_exit S h a h' x -> sc_exit S' h a h' x) ->
  (* the stack bytes S may not use keep their writability through S's post view *)
  (forall h a h' r x, sc_pre S' h a -> sc_ret S h a h' r -> MR (h_L h) (h_A h) (h_mem h) (h_md h) ->
     (exists m, MR (h_L h') (h_A h') m (h_md h')) ->
     alloc_ceiling <= x < 2 ^ 64 -> ~ sc_fp S' h a x ->
     writable_at zsegs (h_mem h) x -> writable_at zsegs (h_mem h') x) ->
  s_holds API S' pc.
Proof.
intros S S' pc H Ha Hs Hfp Hpre Hret Hexit Hkeep s a ((Hfrm & Harg & Hcp) & Hf & Hp).
destruct Hcp as (HMR & HWF & Hbd & Hra & H16 & Hceil & H63 & Hstk & Htp & Herr & Hinit).
pose proof YM05.alloc_ceiling_val as ACV.
assert (P : fc_pre (to_fc API S) s a).
{ split; [split; [exact Hfrm | split]|split].
  - rewrite <- Ha. exact Harg.
  - refine (conj HMR (conj HWF (conj Hbd (conj Hra (conj H16 (conj _ (conj H63 (conj _ (conj Htp (conj Herr Hinit))))))))));
      [lia | intros x Hx; apply Hstk; lia].
  - intros x Hx Hs'. apply (Hf x (Hfp _ _ _ Hx)). unfold scratch_k in *. lia.
  - apply Hpre. exact Hp. }
apply (SR_mono _ _ _ _ (H s a P)).
intros c [s' [(-> & Hstd & Hscr & (h' & Hoff & Hr)) | (xpc & -> & HM & (h' & Hoff & He))]].
- exists s'. left. split; [reflexivity|]. split; [exact Hstd|]. split.
  + intros x Hx. destruct (Z_lt_le_dec x (spZ (s_regs s) - sc_stk S)) as [Lo|Hi].
    * (* the extra bytes *)
      destruct Hx as [Hx|Hx]; [|apply Hscr; right; exact Hx].
      destruct Hoff as (OL & OA & Omd & Om).
      assert (Hn : ~ scratch_k B (sc_stk S) (s_regs s) x) by (unfold scratch_k; intros [Q|Q]; lia).
      destruct (Om x ltac:(lia) Hn) as [_ W]. apply W.
      destruct Hstd as (_ & _ & HMR').
      apply (Hkeep (hs s) a h' _ x Hp Hr); [exact HMR | exists (s_mem s'); rewrite OL, OA, Omd; exact HMR' | lia | | apply Hstk; lia].
      intros Hx'. apply (Hf x Hx'). unfold scratch_k. left. exact Hx.
    * apply Hscr. destruct Hx as [Hx|Hx]; [left; lia | right; exact Hx].
  + exists h'. split.
    * destruct Hoff as (OL & OA & Omd & Om). split; [exact OL|]. split; [exact OA|]. split; [exact Omd|].
      intros x Hx Hn. apply Om; [exact Hx|]. intros Hs'. apply Hn. unfold scratch_k in *. lia.
    * apply Hret; assumption.
- exists s'. right. exists xpc. split; [reflexivity|]. split; [exact HM|]. exists h'. split.
  + destruct Hoff as (OL & OA & Omd & Om). split; [exact OL|]. split; [exact OA|]. split; [exact Omd|].
    intros x Hx Hn. apply Om; [exact Hx|]. intros Hs'. apply Hn. unfold scratch_k in *. lia.
  + apply Hexit; assumption.
Qed.
End c.
End NativeWorldImage.
