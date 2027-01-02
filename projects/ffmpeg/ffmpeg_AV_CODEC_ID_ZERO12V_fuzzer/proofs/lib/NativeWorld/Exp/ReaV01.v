From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaV00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.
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
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation Herr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0d.Herr native_image_ctx) (only parsing).
Local Notation Hgd := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0d.Hgd native_image_ctx) (only parsing).
Local Notation Hn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hn native_image_ctx) (only parsing).
Local Notation Mg := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0l.Mg native_image_ctx) (only parsing).
Local Notation arrives := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaV00.arrives native_image_ctx) (only parsing).
Local Notation fb_of_arr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.fb_of_arr native_image_ctx) (only parsing).
Local Notation realloc_ctx := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.realloc_ctx native_image_ctx) (only parsing).
Local Notation realloc_fb_gen := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY03.realloc_fb_gen native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
(* Rea port: copied from omx-clap-core/fuzz_state/proofs/lib/Reusable/Q/YV01.v for ANULL, module paths changed. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaW0e ReaW06 ReaW07 ReaW09 ReaY00 ReaY03 ReaV00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma realloc_small_tree A g am fr n :
WF A -> usedX [] A g am -> ss_fr (nth_slot am 0) = Some fr -> am_sc am = 63 -> am_last am = 0 -> 0 <= n < MMAP_THRESHOLD ->
realloc (Some (frame_ptr am 0 fr)) n A = realloc_move (frame_ptr am 0 fr) n A.
Proof using native_image_ctx.
intros HW Hu Hfr H63 Hlast Hn.
assert (Hff : find_frame_in (st_metas A) (frame_ptr am 0 fr) = Some (g, 0))
by (apply (find_frame_in_spec [] None U0 A HW g am 0 fr Hu); [rewrite Hlast; lia | exact Hfr]).
assert (Mg : mlookup (st_metas A) g = Some (MUsed am)) by exact (proj1 (usedX_MT _ _ _ _ Hu)).
unfold realloc.
replace (size_overflows n) with false by (symmetry; unfold size_overflows; apply Z.leb_gt; unfold MMAP_THRESHOLD in Hn; lia).
unfold bind at 1. unfold find_frame. unfold bind at 1. unfold get. cbn [ibind]. rewrite Hff.
unfold ret at 1. cbn [ibind fst snd].
unfold bind at 1. unfold getm at 1. unfold bind at 1. unfold get. cbn [ibind]. rewrite Mg. unfold ret at 1. cbn [ibind].
rewrite Hfr.
replace (am_sc am <=? size_to_class n + 1) with false
by (rewrite H63; symmetry; apply Z.leb_gt; pose proof (size_to_class_range n Hn); lia).
rewrite andb_false_r.
replace (MMAP_THRESHOLD <=? n) with false by (symmetry; apply Z.leb_gt; lia).
rewrite andb_false_r. reflexivity.
Qed.
Definition condLT : acond := mkAC BC_LTU (SOff aEP 0) (SOff aN 0).
Definition condGE : acond := mkAC BC_GEU (SOff aEP 0) (SOff aN 0).
Section b.
Variables (L : layout) (A : astate) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model).
Variables (g : sptr) (am : ameta) (fr : frame) (n : Z) (a : sptr) (ka : Z) (rg : YO0i.region).
Hypothesis HC : realloc_ctx L A regs mem md g am fr n a ka rg.
Local Notation VV := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.vv L regs g am fr a rg).
Lemma den_lo gd err k : (k < 96)%nat ->
sv_denot (Er L regs g am fr n a rg gd err) (SOff k 0) = sv_denot (EV (xvf VV)) (SOff k 0).
Proof using native_image_ctx.
intros Hk. cbn [sv_denot]. unfold Er, EV. cbn [ew]. unfold xvr.
replace (k <? 96)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hk). reflexivity.
Qed.
Lemma cond_split :
(forall gd err, conds_ok (Er L regs g am fr n a rg gd err) [condLT]) \/
(forall gd err, conds_ok (Er L regs g am fr n a rg gd err) [condGE]).
Proof using native_image_ctx.
destruct (branch_taken BC_LTU (sv_denot (EV (xvf VV)) (SOff aEP 0)) (sv_denot (EV (xvf VV)) (SOff aN 0))) eqn:Eb.
- left. intros gd err. split; [| exact I]. unfold acond_ok, condLT. cbn [ac_c ac_a ac_b].
rewrite !den_lo by (unfold aEP, aN; lia). exact Eb.
- right. intros gd err. split; [| exact I]. unfold acond_ok, condGE. cbn [ac_c ac_a ac_b].
rewrite !den_lo by (unfold aEP, aN; lia). cbn [branch_taken] in Eb |- *. rewrite Eb. reflexivity.
Qed.
Lemma arrives_fb gd err : 0 <= gd < 2 ^ 64 -> 0 <= err < 2 ^ 32 -> forall c,
arrives (Er L regs g am fr n a rg gd err) (rcr am fr) mem md c ->
mreal src0segs c (realloc_move (pp am fr) n A)
(realloc_leaf src0_msyms (MRx src0_msyms) L A regs mem md (pp am fr) (fr_n fr) n).
Proof using native_image_ctx HC.
intros Hgd Herr c (regs4 & mem4 & -> & AR).
exact (realloc_fb_gen L A regs mem md (pp am fr) (fr_n fr) n regs4 mem4
(fb_of_arr L A regs mem md g am fr n a ka rg HC gd err Hgd Herr regs4 mem4 AR)).
Qed.
End b.
End a.

End NativeWorldImage.
