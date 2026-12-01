(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YN33.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YN33.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YN33.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN09.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0e.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0w.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation M := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.M native_image_ctx) (only parsing).
Local Notation SO := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0k.SO native_image_ctx) (only parsing).
Local Notation src0_free_null := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN09.src0_free_null native_image_ctx) (only parsing).
Local Notation src0_free_realizes := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.src0_free_realizes native_image_ctx) (only parsing).
Local Notation src0_malloc_realizes := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0e.src0_malloc_realizes native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0_ntfree_of_A := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0w.src0_ntfree_of_A native_image_ctx) (only parsing).
Local Notation src0_syms_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_syms_ok native_image_ctx) (only parsing).






From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YP09.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YN2b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0e YN06 YN09.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN25.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0w.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
Unset Lia Cache. Unset Nia Cache.
Section b.
Context {rc : YM05.RunCeil}.
Hypothesis AMH : forall fx : PropExec.FPState, @alloc_meta_hyp fx rc src0_msyms.
Hypothesis MSH : forall fx : PropExec.FPState, @malloc_small_hyp fx rc src0_msyms.
Hypothesis NTA : forall fx : PropExec.FPState, @ntA_hyp fx rc src0_msyms.
Lemma src0_calloc_vacuous {fx : PropExec.FPState} : calloc_realizes src0_msyms (MRx src0_msyms).
Proof. intros pc L A regs mem md m n Hpc. cbn in Hpc. discriminate Hpc. Qed.
Definition src0_API : AllocAPI src0_msyms :=
{| aa_MR := MRx src0_msyms;
aa_laws := MRx_laws src0_msyms;
aa_init := fun mem md sec H Hs => MRx_init src0_msyms mem md sec src0_syms_ok H Hs;
aa_malloc := fun fx => (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0e.src0_malloc_realizes native_image_ctx) fx rc (AMH fx) (MSH fx);
aa_free := fun fx => (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.src0_free_realizes native_image_ctx) fx rc ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0w.src0_ntfree_of_A native_image_ctx) fx rc (NTA fx));
aa_free_null := fun fx => (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN09.src0_free_null native_image_ctx) fx;
aa_calloc := fun fx => @src0_calloc_vacuous fx |}.
End b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL01 YI04.
Section c. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Section d.
Variable B : malloc_syms.
Lemma MRc_owned_img_ctx : forall L A mem md a,
MRc B L A mem md -> in_img B a -> alloc_owned L A a -> ms_ctx B <= a < ms_ctx B + CTX_SIZE.
Proof.
intros L A mem md a M Himg [(rg & Hrg & Hx) _].
destruct (In_footprint_inv A rg Hrg) as [-> | [(ar & Har & ->) | (k & r & Hr & Hk & Hl & ->)]]; cbn [fst snd loc_addr] in Hx.
- rewrite (mc_ctx _ _ _ _ _ M) in Hx. lia.
- exfalso. destruct (inv_areas (mc_wf _ _ _ _ _ M)) as (_ & Hareas & _).
destruct (Hareas ar Har) as (r & o & rg & -> & _ & Ho & Hr & Hl & Hlen & _). cbn [loc_addr] in Hx.
destruct (lg_placed _ _ _ _ (mc_ledger _ _ _ _ _ M) r rg Hr Hl) as (_ & _ & _ & Hoff).
apply (Hoff a); [unfold PGSZ in *; lia | exact Himg].
- exfalso. destruct (lg_placed _ _ _ _ (mc_ledger _ _ _ _ _ M) k r Hr Hl) as (_ & _ & _ & Hoff).
apply (Hoff a); [lia | exact Himg].
Qed.
Lemma MRc_blocks_img : forall L A mem md p n i,
MRc B L A mem md -> In (p, n) (user_blocks A) -> 0 <= i < n -> ~ in_img B (ptr_addr L p + i).
Proof using native_image_ctx.
intros L A mem md p n i M Hin Hi.
destruct (YN03.block_region A p n (mc_wf _ _ _ _ _ M) Hin) as (k & o & rg & -> & Hrg & Hkind & Hlive & Ho & Hn & Hlen & _).
unfold ptr_addr. cbn [loc_addr].
destruct (lg_placed _ _ _ _ (mc_ledger _ _ _ _ _ M) k rg Hrg Hlive) as (_ & _ & _ & Hoff).
apply Hoff. lia.
Qed.
Lemma MRc_statics : forall L A mem md,
MRc B L A mem md ->
word_mem (ms_segs B) mem (ms_got_guard B) (ms_guard B) /\
(exists g, 0 <= g < 2 ^ 64 /\ word_mem (ms_segs B) mem (ms_guard B) g) /\
mbyte (ms_segs B) mem (ms_libc B + 3) = Some (Z_to_bv 8 0).
Proof using native_image_ctx.
intros L A mem md M. pose proof (mc_statics _ _ _ _ _ M) as S.
split; [exact (st_got _ _ S)|]. split; [| exact (st_needlocks _ _ S)].
destruct (st_guard _ _ S) as [g Hg]. exists (g mod 2 ^ 64). split; [apply Z.mod_pos_bound; lia|].
intros k Hk. rewrite (Hg k Hk). f_equal. f_equal.
unfold le_byte. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). rewrite Z.mod_mod by lia. reflexivity.
Qed.
End d.
Section e.
Variable B : malloc_syms.
Theorem MRx_AllocExtra : AllocExtra B (MRx B).
Proof using native_image_ctx.
split.
- intros L A mem md a M. apply (MRc_owned_img_ctx B L A mem md a). apply MRx_MRc. exact M.
- intros L A mem md p n i M. apply (MRc_blocks_img B L A mem md p n i). apply MRx_MRc. exact M.
- intros L A mem md M. apply (MRc_statics B L A mem md). apply MRx_MRc. exact M.
Qed.
Theorem MRx_img_laws : syms_ok B -> img_laws B (MRx B).
Proof using native_image_ctx.
intros SO. split.
- intros a Ha. apply (so_img_hi _ SO a Ha).
- intros L A mem md p n i M. apply (MRc_blocks_img B L A mem md p n i). apply MRx_MRc. exact M.
- intros L A mem md a M. apply (MRc_owned_img_ctx B L A mem md a). apply MRx_MRc. exact M.
- intros L A mem md a M Ha. apply (st_tables _ _ (mc_statics _ _ _ _ _ (MRx_MRc _ _ _ _ _ M))). unfold table_addr. lia.
Qed.
End e.
End c.

End NativeWorldImage.
