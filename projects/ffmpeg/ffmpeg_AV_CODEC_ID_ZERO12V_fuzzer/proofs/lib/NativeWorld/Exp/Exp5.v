From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation src0tbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl_ok native_image_ctx) (only parsing).
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK14 YK1a YK15 YM05 YM06 YO0i YO0f YP02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
Import ListNotations.
Open Scope Z_scope.

Section a. Context {fx : FPState}.
Variable segs : list Segment.

(* A configuration whose only step is a silent one to [c'] realizes the same traces as [c']. *)
Lemma realizes_silent_inv : forall c c' T,
  node_ok segs c unit (fun _ => []) (fun _ => c') -> realizes segs c T -> realizes segs c' T.
Proof.
intros c c' T Hn H.
destruct (realizes_step segs c T [] c' H (proj1 Hn tt)) as (T' & H').
apply (rz_conseq segs c' T' T H').
intros tr. rewrite <- (realizes_obs_iff segs c T H tr), <- (realizes_obs_iff segs c' T' H' tr).
split.
- intros (tr' & c2 & Hs & Hp). exists ([] ++ tr'), c2.
  split; [eapply star_cfg_step; [exact (proj1 Hn tt) | exact Hs] | exact Hp].
- intros (tr' & c2 & Hs & Hp). inversion Hs; subst.
  + exists [], c'. split; [apply star_cfg_refl | exact Hp].
  + match goal with Hss : sstep_cfg _ _ c _ (SNext ?x) |- _ =>
      destruct (proj2 Hn _ _ Hss) as ([] & E1 & E); injection E as E; subst end.
    cbn in Hp. eexists _, _. split; eassumption.
Qed.

Lemma SR_silent_inv : forall c c' Q,
  node_ok segs c unit (fun _ => []) (fun _ => c') -> SR segs c Q -> SR segs c' Q.
Proof. intros c c' Q Hn H T HK. exact (realizes_silent_inv c c' T Hn (H T HK)). Qed.

Lemma mreal_silent_inv {R} : forall c c' (t : itree astate R) Q,
  node_ok segs c unit (fun _ => []) (fun _ => c') -> mreal segs c t Q -> mreal segs c' t Q.
Proof.
intros c c' t Q Hn H. destruct t as [r | q s k | f]; cbn in *;
  [exact (SR_silent_inv _ _ _ Hn H) | exact (SR_silent_inv _ _ _ Hn H) | exact I].
Qed.
End a.

Section b. Context {fx : FPState} {rc : YM05.RunCeil}.
Lemma fetch_malloc : fetch_word src0segs (Z_to_bv 64 src0_A_malloc) = Some (0x1910006f%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x1910006f%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.

Lemma step_malloc : forall regs mem rom,
  RiscvSemantics.step src0segs (mkst regs (Z_to_bv 64 src0_A_malloc) mem rom) =
  MachineOk (mkst regs (Z_to_bv 64 src0_A_libc_malloc_impl) mem rom).
Proof.
intros regs mem rom.
rewrite (step_jal_link src0segs regs _ mem rom _ 0 (0x990%bv : bv 21) fetch_malloc); [| vm_compute; reflexivity | vm_refl_bv].
reflexivity.
Qed.

(* malloc's contract also holds at __libc_malloc_impl, which aligned_alloc calls directly: malloc is one jump to it. *)
Theorem malloc_impl_realizes : forall MR, malloc_realizes src0_msyms MR ->
  forall L A regs mem md n,
  call_pre src0_msyms MR L A regs mem md -> getr regs 10 = Z_to_bv 64 n -> 0 <= n < 2 ^ 62 ->
  m_halted md = None -> m_vm_lazy md = [] ->
  mreal src0segs (mkCfg (mkst regs (Z_to_bv 64 src0_A_libc_malloc_impl) mem (seg_rom src0segs)) md)
    (malloc n A) (malloc_leaf src0_msyms MR L A regs mem md n).
Proof.
intros MR HM L A regs mem md n Hpre Hn Hr Hh Hl.
eapply mreal_silent_inv; [| exact (HM L A regs mem md n Hpre Hn Hr)].
apply node_instr; [exact Hh | exact Hl | reflexivity | apply step_malloc].
Qed.
End b.
Print Assumptions malloc_impl_realizes.

End NativeWorldImage.
