(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/omx-clap-core/fuzz_preset/lib/Reusable/Q/YW0a.v, with its module names changed; 15 of its 38 lines of code are new or changed and 50 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/omx-clap-core/fuzz_preset/lib/Reusable/Q/YT01.v, with its module paths changed; 53 of its 75 lines of code are new or changed and 16 lines of the source are left out. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaV00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaV01.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaV10.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaV11.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0c.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY03.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation FP := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.FP native_image_ctx) (only parsing).
Local Notation HL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0l.HL native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation Ha0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Ha0 native_image_ctx) (only parsing).
Local Notation Herr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0d.Herr native_image_ctx) (only parsing).
Local Notation Hgd := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0d.Hgd native_image_ctx) (only parsing).
Local Notation Hin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Hin native_image_ctx) (only parsing).
Local Notation Hn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hn native_image_ctx) (only parsing).
Local Notation Hn62 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.Hn62 native_image_ctx) (only parsing).
Local Notation M := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.M native_image_ctx) (only parsing).
Local Notation MREF_T := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0c.MREF_T native_image_ctx) (only parsing).
Local Notation OBL_entry_n := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW07.OBL_entry_n native_image_ctx) (only parsing).
Local Notation ST := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0l.ST native_image_ctx) (only parsing).
Local Notation arrives := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaV00.arrives native_image_ctx) (only parsing).
Local Notation arrives_fb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaV01.arrives_fb native_image_ctx) (only parsing).
Local Notation cond_split := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaV01.cond_split native_image_ctx) (only parsing).
Local Notation k3b_small_big := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaV11.k3b_small_big native_image_ctx) (only parsing).
Local Notation k3b_small_gt := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaV10.k3b_small_gt native_image_ctx) (only parsing).
Local Notation k3b_small_le157 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaV10.k3b_small_le157 native_image_ctx) (only parsing).
Local Notation rc_last := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.rc_last native_image_ctx) (only parsing).
Local Notation rc_n := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.rc_n native_image_ctx) (only parsing).
Local Notation rc_pre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.rc_pre native_image_ctx) (only parsing).
Local Notation realloc_ctx := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.realloc_ctx native_image_ctx) (only parsing).
Local Notation realloc_ctx_of := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.realloc_ctx_of native_image_ctx) (only parsing).
Local Notation realloc_fb_gen := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY03.realloc_fb_gen native_image_ctx) (only parsing).
Local Notation realloc_small_tree := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaV01.realloc_small_tree native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0_realloc_k3b_big := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0a.src0_realloc_k3b_big native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
(* Rea port: copied from omx-clap-core/fuzz_state/proofs/lib/Reusable/Q/YV02.v for ANULL, module paths changed. *)





From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YP0n YM06 YK0s YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0g YO0w YO0s YO0u YO15 YO10 YO0t YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YN2b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07 YN0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaW0e ReaW06 ReaW07 ReaW09 ReaW0a ReaY00 ReaY03 ReaV00 ReaV01 ReaV10 ReaV11.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaW0c.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Section b.
Variables (L : layout) (A : astate) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model).
Variables (g : sptr) (am : ameta) (fr : frame) (n : Z) (a : sptr) (ka : Z) (rg : YO0i.region).
Hypothesis HC : realloc_ctx L A regs mem md g am fr n a ka rg.
Lemma small_via lo hi cs : lo <= n <= hi -> (forall gd err, conds_ok (Er L regs g am fr n a rg gd err) cs) ->
(forall E, st_ok src0segs E (S0n lo hi cs (rcr am fr)) (mkst regs (Z_to_bv 64 src0_A_realloc) mem (seg_rom src0segs)) ->
SR src0segs (mkCfg (mkst regs (Z_to_bv 64 src0_A_realloc) mem (seg_rom src0segs)) md) (arrives E (rcr am fr) mem md)) ->
mreal src0segs (mkCfg (mkst regs (Z_to_bv 64 src0_A_realloc) mem (seg_rom src0segs)) md) (realloc_move (pp am fr) n A)
(realloc_leaf src0_msyms (MRx src0_msyms) L A regs mem md (pp am fr) (fr_n fr) n).
Proof using native_image_ctx HC.
intros Hlh Hcs RUN.
destruct (OBL_entry_n L A regs mem md g am fr n a ka rg HC (rcr am fr) (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.FP L A regs mem md g am fr n a ka rg HC) lo hi cs Hlh Hcs)
as (gd & err & Hgd & Herr & HS).
eapply mreal_SR_pre; [exact (RUN _ HS)|].
intros c Hc. exact (arrives_fb L A regs mem md g am fr n a ka rg HC gd err Hgd Herr c Hc).
Qed.
Lemma k3b_small_mreal : n < MMAP_THRESHOLD ->
mreal src0segs (mkCfg (mkst regs (Z_to_bv 64 src0_A_realloc) mem (seg_rom src0segs)) md) (realloc_move (pp am fr) n A)
(realloc_leaf src0_msyms (MRx src0_msyms) L A regs mem md (pp am fr) (fr_n fr) n).
Proof using native_image_ctx HC.
intros Hs. pose proof (rc_n _ _ _ _ _ _ _ _ _ _ _ _ HC) as Hn. unfold MMAP_THRESHOLD in Hs.
pose proof (MRx_MRc _ _ _ _ _ (proj1 (rc_pre _ _ _ _ _ _ _ _ _ _ _ _ HC))) as M.
destruct (mc_md _ _ _ _ _ M) as (Hh & Hlz & _).
pose proof (mc_statics _ _ _ _ _ M) as ST.
destruct (cond_split L regs g am fr n a rg) as [HL | HG].
- apply (small_via 0 131051 [condLT]); [lia | exact HL |].
intros E HS. exact (k3b_small_gt E (rcr am fr) _ md HS Hh Hlz).
- destruct (Z_lt_le_dec n 157) as [H157 | H157].
+ apply (small_via 0 156 [condGE]); [lia | exact HG |].
intros E HS. exact (k3b_small_le157 E (rcr am fr) _ md HS Hh Hlz).
+ apply (small_via 157 131051 [condGE]); [lia | exact HG |].
intros E HS. exact (k3b_small_big E (rcr am fr) _ md HS ST Hh Hlz).
Qed.
End b.
Theorem realloc_k3b : MREF_T ->
forall pc L A regs mem md p nold n g am idx fr,
rea_ms_realloc = Some pc ->
call_pre_k src0_msyms (MRx src0_msyms) REALLOC_STACK L A regs mem md ->
In (p, nold) (user_blocks A) ->
getr regs 10 = Z_to_bv 64 (ptr_addr L p) -> getr regs 11 = Z_to_bv 64 n ->
0 <= n < 2 ^ 62 ->
usedX [] A g am -> 0 <= idx <= am_last am -> ss_fr (nth_slot am idx) = Some fr -> fr_kind fr = FUser ->
fr_n fr = nold -> p = frame_ptr am idx fr -> am_sc am = 63 ->
mreal (ms_segs src0_msyms) (mkCfg (mkst regs (Z_to_bv 64 pc) mem (seg_rom (ms_segs src0_msyms))) md)
(realloc (Some p) n A)
(realloc_leaf src0_msyms (MRx src0_msyms) L A regs mem md p nold n).
Proof using native_image_ctx.
intros MREF pc L A regs mem md p nold n g am idx fr Hpc PRE Hin Ha0 Ha1 Hn Hu Hidx Hfr Hk Hno Hp H63.
destruct (Z_lt_le_dec n MMAP_THRESHOLD) as [Hs | Hb].
2:{ exact (src0_realloc_k3b_big MREF realloc_fb_gen pc L A regs mem md p nold n g am idx fr Hpc PRE Hin Ha0 Ha1
(conj Hb (proj2 Hn)) Hu Hidx Hfr Hk Hno Hp H63). }
unfold rea_ms_realloc in Hpc. injection Hpc as <-.
destruct (realloc_ctx_of L A regs mem md p nold n g am idx fr PRE Hin Ha0 Ha1 Hn Hu Hidx Hfr Hk Hno Hp H63)
as (-> & a & ka & rg & HC).
subst p nold. change (ms_segs src0_msyms) with src0segs.
pose proof (mc_wf _ _ _ _ _ (MRx_MRc _ _ _ _ _ (proj1 PRE))) as HW.
rewrite (realloc_small_tree A g am fr n HW Hu Hfr H63 (rc_last _ _ _ _ _ _ _ _ _ _ _ _ HC) ltac:(lia)).
exact (k3b_small_mreal L A regs mem md g am fr n a ka rg HC Hs).
Qed.
Theorem realloc_k3b_lt :
forall pc L A regs mem md p nold n g am idx fr,
rea_ms_realloc = Some pc ->
call_pre_k src0_msyms (MRx src0_msyms) REALLOC_STACK L A regs mem md ->
In (p, nold) (user_blocks A) ->
getr regs 10 = Z_to_bv 64 (ptr_addr L p) -> getr regs 11 = Z_to_bv 64 n ->
0 <= n < MMAP_THRESHOLD ->
usedX [] A g am -> 0 <= idx <= am_last am -> ss_fr (nth_slot am idx) = Some fr -> fr_kind fr = FUser ->
fr_n fr = nold -> p = frame_ptr am idx fr -> am_sc am = 63 ->
mreal (ms_segs src0_msyms) (mkCfg (mkst regs (Z_to_bv 64 pc) mem (seg_rom (ms_segs src0_msyms))) md)
(realloc (Some p) n A)
(realloc_leaf src0_msyms (MRx src0_msyms) L A regs mem md p nold n).
Proof using native_image_ctx.
intros pc L A regs mem md p nold n g am idx fr Hpc PRE Hin Ha0 Ha1 Hn Hu Hidx Hfr Hk Hno Hp H63.
assert (Hs : n < MMAP_THRESHOLD) by lia.
assert (Hn62 : 0 <= n < 2 ^ 62) by (unfold MMAP_THRESHOLD in *; lia). clear Hn. rename Hn62 into Hn.
unfold rea_ms_realloc in Hpc. injection Hpc as <-.
destruct (realloc_ctx_of L A regs mem md p nold n g am idx fr PRE Hin Ha0 Ha1 Hn Hu Hidx Hfr Hk Hno Hp H63)
as (-> & a & ka & rg & HC).
subst p nold. change (ms_segs src0_msyms) with src0segs.
pose proof (mc_wf _ _ _ _ _ (MRx_MRc _ _ _ _ _ (proj1 PRE))) as HW.
rewrite (realloc_small_tree A g am fr n HW Hu Hfr H63 (rc_last _ _ _ _ _ _ _ _ _ _ _ _ HC) ltac:(lia)).
exact (k3b_small_mreal L A regs mem md g am fr n a ka rg HC Hs).
Qed.
End a.

End NativeWorldImage.
