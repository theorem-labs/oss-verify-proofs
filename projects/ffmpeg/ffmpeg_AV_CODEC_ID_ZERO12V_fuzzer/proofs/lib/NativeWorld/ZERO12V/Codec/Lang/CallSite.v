(* Experiment 8, step 2: calling a callee by its FnForm2 contract from the middle of a caller's run.

   call_site: the caller entered with the ABI precondition call_pre_k stk0 (entry registers regs0, memory mem0); its
   own code has since run to the callee's entry pc with registers regs1 and memory mem1, having changed memory only in
   its own F-byte frame [sp0 - F, sp0) and having set sp = sp0 - F, ra = a valid return address, tp unchanged and the
   argument registers.  If F + sc_stk S <= stk0, the callee's contract S applies: the run reaches whatever the
   continuation K reaches from the return point, where K gets exactly what the contract promises (callee-saved and FP
   registers kept, MR, the callee's scratch writable, the post view h' equal to the final memory outside the
   callee's scratch area, and sc_ret).  The caller's facts about mem1 that the continuation needs (the frame window
   above the ceiling; the allocator invariant MR at the call) are handed over as well.

   It is generic in the callee (any scontract), the caller's frame size and stack budget; nothing about y216. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
Import ListNotations.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Lemma U64c : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a.
Proof. intros a Ha. rewrite unsigned_lit, zcanon_small by exact Ha. reflexivity. Qed.
Lemma wr_of_eq : forall (m m' : word -> option byte) a, m' (Z_to_bv 64 a) = m (Z_to_bv 64 a) ->
  writable_at zsegs m a -> writable_at zsegs m' a.
Proof. intros m m' a H W. unfold writable_at, wview in *. rewrite H. exact W. Qed.

Theorem call_site {Args} (S : scontract Args) (pc : Z) (a : Args) (Q : config -> Prop) :
  forall (fx : FPState) L A md (regs0 regs1 : bvmap 5 word) (mem0 mem1 : word -> option byte) (stk0 F : Z),
  s_holds API S pc ->
  (* the caller's entry: call_pre_k stk0 *)
  call_pre_k B MR stk0 L A regs0 mem0 md ->
  (* the caller's run so far *)
  0 <= F -> F mod 16 = 0 -> F + sc_stk S <= stk0 -> 0 <= sc_stk S ->
  spZ regs1 = spZ regs0 - F ->
  (forall x : word, ~ (spZ regs0 - F <= bv_unsigned x < spZ regs0) -> mem1 x = mem0 x) ->
  (forall x, spZ regs0 - F <= x < spZ regs0 -> writable_at zsegs mem1 x) ->
  ret_ok (getr regs1 1) -> getr regs1 4 = getr regs0 4 -> frm_zero (@fp_csr fx) ->
  arg_regs regs1 (sc_a S a) -> st_init_done A = true ->
  (forall h h' x, ~ sc_exit S h a h' x) ->
  (* the callee's precondition and footprint, on the view at the call *)
  sc_pre S (HS L A mem1 md) a ->
  (forall x, sc_fp S (HS L A mem1 md) a x -> ~ scratch_k B (sc_stk S) regs1 x) ->
  (* the continuation at the return point *)
  (MR L A mem1 md ->
   forall (fx2 : FPState) L2 A2 (regs2 : bvmap 5 word) (mem2 : word -> option byte) md2 (h' : hstate),
     frm_zero (@fp_csr fx2) -> (forall r, reg_get (@fp_regs fx2) r = reg_get (@fp_regs fx) r) ->
     (forall r, callee_saved r -> getr regs2 (Z_to_bv 5 r) = getr regs1 (Z_to_bv 5 r)) ->
     MR L2 A2 mem2 md2 ->
     (forall x, scratch_k B (sc_stk S) regs1 x -> writable_at zsegs mem2 x) ->
     h_L h' = L2 -> h_A h' = A2 -> h_md h' = md2 ->
     (forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B (sc_stk S) regs1 x ->
        mbyte zsegs (h_mem h') x = mbyte zsegs mem2 x /\ (writable_at zsegs (h_mem h') x <-> writable_at zsegs mem2 x)) ->
     sc_ret S (HS L A mem1 md) a h' (bv_unsigned (getr regs2 10)) ->
     SR zsegs (mkCfg (@mkst fx2 regs2 (getr regs1 1) mem2 (seg_rom zsegs)) md2) Q) ->
  SR zsegs (mkCfg (@mkst fx regs1 (Z_to_bv 64 pc) mem1 (seg_rom zsegs)) md) Q.
Proof.
intros fx L A md regs0 regs1 mem0 mem1 stk0 F GS Hcp HF0 HF16 HFs Hs0 Hsp1 F1 Wf Hra G4 Hfrm Harg Hinit1 Hnx Hpre Hfp K.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & Hinit).
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs0) in *.
pose proof (bv_unsigned_in_range 64 (getr regs0 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs0) sp in Rsp.
assert (F1z : forall x, 0 <= x < 2 ^ 64 -> ~ (sp - F <= x < sp) -> mem1 (Z_to_bv 64 x) = mem0 (Z_to_bv 64 x)).
{ intros x Hx Hn. apply F1. rewrite U64c by exact Hx. exact Hn. }
assert (MR1 : MR L A mem1 md).
{ apply (MR_after API AX L A mem0 mem1 md (fun x => sp - F <= x < sp) HMR); [intros x; lia | exact F1 | |].
  - intros x Hx Ho. pose proof (mr_owned_low B MR (aa_laws API) _ _ _ _ x HMR Ho). lia.
  - intros x Hx Hl. lia. }
set (s1 := FS fx L A regs1 mem1 md).
assert (Hpre1 : fc_pre (to_fc API S) s1 a).
{ split; [split; [exact Hfrm | split]|split].
  - exact Harg.
  - cbn [s1 s_L s_A s_regs s_mem s_md]. unfold call_pre_k. rewrite Hsp1.
    refine (conj MR1 (conj HWF (conj Hbd (conj Hra (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))));
      [rewrite Zminus_mod, Hsp16, HF16; reflexivity | lia | lia | | rewrite G4; exact Htp | |].
    + intros x Hx. destruct (Z_le_gt_dec (sp - F) x) as [Hle|Hgt]; [apply Wf; lia|].
      apply (wr_of_eq mem0 mem1 x (F1z x ltac:(lia) ltac:(lia))). apply Hstkw. lia.
    + intros x Hx. apply (wr_of_eq mem0 mem1 x (F1z x ltac:(lia) ltac:(lia))). apply Herr. exact Hx.
    + intros Hf. congruence.
  - exact Hfp.
  - exact Hpre. }
change (mkCfg (@mkst fx regs1 (Z_to_bv 64 pc) mem1 (seg_rom zsegs)) md) with (f_entry pc s1).
eapply SR_bind; [exact (GS s1 a Hpre1)|].
intros c' (s2 & [(-> & (Hstd & Hscr & (h' & Hoff & Hr))) | (xpc & _ & _ & (h' & _ & Hex))]); [|destruct (Hnx _ _ _ Hex)].
destruct s2 as [fx2 L2 A2 regs2 mem2 md2]. destruct Hstd as ((Hfrm2 & Hfx2) & Hpres2 & HMR2).
destruct Hoff as (OL & OA & Omd & Om).
exact (K MR1 fx2 L2 A2 regs2 mem2 md2 h' Hfrm2 Hfx2 Hpres2 HMR2 Hscr OL OA Omd Om Hr).
Qed.
End c.
End NativeWorldImage.
