(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YN0a.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YN0a.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values; musl's vmlock, which this binary's __vm_wait reads and zlib's binary does not link, added to the static memory the proofs track, and the proofs extended to it. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YN0a.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YN0a.v: its slot_arith, followed in al_st_ok0; its rok_end5w follows rok_end5 of Reusable/YN07.v. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation M := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.M native_image_ctx) (only parsing).
Local Notation U_off0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.U_off0 native_image_ctx) (only parsing).
Local Notation alias_common := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.alias_common native_image_ctx) (only parsing).
Local Notation alias_k := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.alias_k native_image_ctx) (only parsing).
Local Notation alias_ok_app := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.alias_ok_app native_image_ctx) (only parsing).
Local Notation alias_r := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.alias_r native_image_ctx) (only parsing).
Local Notation atoms_common := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.atoms_common native_image_ctx) (only parsing).
Local Notation atoms_k := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.atoms_k native_image_ctx) (only parsing).
Local Notation atoms_ok_app := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.atoms_ok_app native_image_ctx) (only parsing).
Local Notation atoms_r := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.atoms_r native_image_ctx) (only parsing).
Local Notation bytes_are := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are native_image_ctx) (only parsing).
Local Notation bytes_are_at := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are_at native_image_ctx) (only parsing).
Local Notation chunk_ok_val := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.chunk_ok_val native_image_ctx) (only parsing).
Local Notation conds_common := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.conds_common native_image_ctx) (only parsing).
Local Notation conds_k := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.conds_k native_image_ctx) (only parsing).
Local Notation conds_ok_app := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.conds_ok_app native_image_ctx) (only parsing).
Local Notation conds_r := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.conds_r native_image_ctx) (only parsing).
Local Notation ew_EV := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.ew_EV native_image_ctx) (only parsing).
Local Notation fp_ar := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.fp_ar native_image_ctx) (only parsing).
Local Notation fp_c_end := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.fp_c_end native_image_ctx) (only parsing).
Local Notation fp_c_end5 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.fp_c_end5 native_image_ctx) (only parsing).
Local Notation fp_c_pn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.fp_c_pn native_image_ctx) (only parsing).
Local Notation fp_grp := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.fp_grp native_image_ctx) (only parsing).
Local Notation fp_idx := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.fp_idx native_image_ctx) (only parsing).
Local Notation fp_k := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.fp_k native_image_ctx) (only parsing).
Local Notation fp_pn6 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.fp_pn6 native_image_ctx) (only parsing).
Local Notation fp_r := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.fp_r native_image_ctx) (only parsing).
Local Notation fp_vals := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.fp_vals native_image_ctx) (only parsing).
Local Notation free_pre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.free_pre native_image_ctx) (only parsing).
Local Notation free_pre_intro := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0a.free_pre_intro native_image_ctx) (only parsing).
Local Notation free_regs_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.free_regs_ok native_image_ctx) (only parsing).
Local Notation lin_facts := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.lin_facts native_image_ctx) (only parsing).
Local Notation region_ok_intro := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.region_ok_intro native_image_ctx) (only parsing).
Local Notation rok_area := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.rok_area native_image_ctx) (only parsing).
Local Notation rok_ctx := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.rok_ctx native_image_ctx) (only parsing).
Local Notation rok_end1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.rok_end1 native_image_ctx) (only parsing).
Local Notation rok_grp := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.rok_grp native_image_ctx) (only parsing).
Local Notation rok_hdr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.rok_hdr native_image_ctx) (only parsing).
Local Notation rok_meta := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.rok_meta native_image_ctx) (only parsing).
Local Notation rok_nl := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.rok_nl native_image_ctx) (only parsing).
Local Notation rok_tq := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.rok_tq native_image_ctx) (only parsing).
Local Notation run_al := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlDefs.run_al native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation src0tbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl_ok native_image_ctx) (only parsing).
Local Notation st_ok_mkst := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.st_ok_mkst native_image_ctx) (only parsing).
Local Notation writable_off_img_present := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.writable_off_img_present native_image_ctx) (only parsing).
Local Notation xvf_range := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.xvf_range native_image_ctx) (only parsing).
(* aligned_alloc(16, n) after malloc returned p, for a block (p, n) of the model with n below the mmap threshold:
   it returns p to its caller with memory unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YP0n YM06 YK0s YM02 YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YO0a YO0b YO0c YO0i YO0f YO0g YO0w YO0s YO0u YO15 YO10 YO0t YO0x YK1a YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YN03 YN02 YN2b YN25 YN26.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07 YN0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN2j.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN08 YN1d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import MemSame.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Notation B1 := src0_msyms.

Lemma u64_lit x : 0 <= x < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 x) = x.
Proof. intros H. rewrite Z_to_bv_unsigned. apply bv_wrap_small. exact H. Qed.

Section g. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variables (k : kcase) (r : rcase) (v : fvals) (m : word -> option byte).
Hypothesis FP : free_pre k r v m.
Hypothesis HK : k <> K3b.
Hypothesis HEP : fv_end v - fv_p v = fv_rsv v + xvf v 9.
Hypothesis HR6 : r = R6 -> fv_rsv v <= 2 ^ 20.
Hypothesis HGW : forall x, fv_glo v <= x < fv_ghi v -> writable_at src0segs m x.
Hypothesis H8 : getr (fv_regs v) 8 = Z_to_bv 64 16.
Hypothesis H9 : 0 <= xvf v 9.
Hypothesis HRC : rcase_of (fv_rsv v) = r.

Lemma regs_al_set : regs_al = sr_set regs_init 8 (SLit 16).
Proof. reflexivity. Qed.
Lemma al_regs_ok : regs_ok (EV (xvf v)) regs_al (fv_regs v).
Proof.
rewrite regs_al_set. intros r'.
destruct (decide (r' = 8%bv)) as [->|Hne].
- rewrite sr_get_set_same by reflexivity. rewrite H8. reflexivity.
- rewrite sr_get_set_other by exact Hne. apply free_regs_ok.
Qed.
Lemma n_val : sv_denot (EV (xvf v)) (SOff aN 0) = Z_to_bv 64 (xvf v 9).
Proof. cbn [sv_denot]. rewrite (ew_EV (xvf v) (xvf_range _ _ _ _ FP)), Z.add_0_r. reflexivity. Qed.

Lemma al_atoms_extra : atoms_ok (EV (xvf v)) (rsv_bound r).
Proof.
pose proof (fp_r _ _ _ _ FP) as R. pose proof HR6 as H6.
destruct r; cbn [rsv_bound atoms_ok]; try exact I.
destruct R as (_ & R6lo & _). specialize (H6 eq_refl). atom_prep; first [lin | apply Z.mod_1_r].
Qed.
Lemma end_alias_cl : fv_end v = fv_mem v + 12 + 16 * fv_scl v * (fv_idx v + 1) ->
  sv_denot (EV (xvf v)) (SAlu ALU_ADD (SOff aMEM 16) (SMd M_MUL STR16 (SOff aIDX 1))) = sv_denot (EV (xvf v)) (SOff aEND 4).
Proof.
intros E. weq. den.
pose proof (lin_facts _ _ _ _ FP) as LF; cbn zeta in LF.
assert (Hscl : 1 <= fv_scl v <= 8191) by lia. assert (Hidx : 0 <= fv_idx v <= 31) by lia.
rewrite alu64_add, mul64_unsigned, alu64_sll.
rewrite (lit64_small (fv_mem v + 16)) by lia. rewrite (lit64_small (fv_scl v)) by lia.
rewrite (lit64_small 4) by lia. rewrite (lit64_small (fv_idx v + 1)) by lia. rewrite (lit64_small (fv_end v + 4)) by lia.
change (4 mod 64) with 4. unfold sll64, mul64, add64. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 4) with 16.
rewrite (Z.mod_small (fv_scl v * 16)) by lia.
assert (HX : 0 <= fv_scl v * 16 * (fv_idx v + 1) <= 8191 * 16 * 32) by (clear -Hscl Hidx; nia).
rewrite (Z.mod_small (fv_scl v * 16 * (fv_idx v + 1))) by lia.
rewrite Z.mod_small; [clear -E; lia | clear -E HX LF; lia].
Qed.
Lemma end_alias_pg : fv_idx v = 0 -> fv_end v = fv_mem v + 4096 * fv_ml v - 4 ->
  sv_denot (EV (xvf v)) (SAlu ALU_ADD (SOff aMEM 16) (SMd M_MUL (SOff aMP (-16)) (SOff aIDX 1))) = sv_denot (EV (xvf v)) (SOff aEND 4).
Proof.
intros I0 E. weq. den.
pose proof (lin_facts _ _ _ _ FP) as LF; cbn zeta in LF.
rewrite I0. change (0 + 1) with 1.
rewrite alu64_add, mul64_unsigned.
rewrite (lit64_small (fv_mem v + 16)) by lia. rewrite (lit64_small (4096 * fv_ml v + -16)) by lia.
rewrite (lit64_small 1) by lia. rewrite (lit64_small (fv_end v + 4)) by lia.
unfold mul64, add64. rewrite Z.mul_1_r. rewrite (Z.mod_small (4096 * fv_ml v + -16)) by lia.
rewrite Z.mod_small; [clear -E; lia | clear -E LF; lia].
Qed.
Lemma al_end_alias : alias_ok (EV (xvf v)) (end_alias k).
Proof.
pose proof (fp_k _ _ _ _ FP) as K. pose proof end_alias_cl as C1. pose proof end_alias_pg as C2. pose proof HK as HK'.
destruct k; unfold end_alias; cbn [alias_ok]; try (exfalso; apply HK'; reflexivity).
- destruct K as (_ & _ & _ & _ & E). split; [apply C1; exact E | exact I].
- destruct K as (_ & _ & _ & _ & _ & _ & E). split; [apply C1; exact E | exact I].
- destruct K as (_ & _ & _ & _ & _ & I0 & _ & E). split; [apply C2; assumption | exact I].
Qed.
Lemma pn_val t : fv_p v + xvf v 9 = t ->
  sv_denot (EV (xvf v)) (SAlu ALU_ADD (SOff aP 0) (SOff aN 0)) = Z_to_bv 64 t.
Proof.
intros Ht. pose proof (lin_facts _ _ _ _ FP) as LF; cbn zeta in LF.
assert (Hn9 : xvf v 9 <= fv_end v) by (pose proof (fp_vals _ _ _ _ FP); lia).
apply bv_eq. den.
change (xvf v aN) with (xvf v 9). change (bv_unsigned (getr (fv_regs v) 10)) with (fv_p v).
unfold fv_p in *.
rewrite alu64_add. rewrite !lit64_small by lia. unfold add64.
rewrite Z.mod_small; lia.
Qed.
Lemma rcase_R0 x : rcase_of x = R0 -> x = 0.
Proof. unfold rcase_of. destruct (x =? 0) eqn:E; [apply Z.eqb_eq in E; auto|]. destruct (x <? 5), (x =? 5); discriminate. Qed.
Lemma rcase_R5 x : rcase_of x = R5 -> x = 5.
Proof. unfold rcase_of. destruct (x =? 0); [discriminate|]. destruct (x <? 5); [discriminate|]. destruct (x =? 5) eqn:E; [apply Z.eqb_eq in E; auto | discriminate]. Qed.
Lemma d_end z : 0 <= fv_end v + z < 2 ^ 64 -> sv_denot (EV (xvf v)) (SOff aEND z) = Z_to_bv 64 (fv_end v + z).
Proof. intros H. cbn [sv_denot]. rewrite (ew_EV (xvf v) (xvf_range _ _ _ _ FP)). reflexivity. Qed.
Lemma d_pn : sv_denot (EV (xvf v)) (SOff aPN 0) = Z_to_bv 64 (fv_pn v).
Proof. cbn [sv_denot]. rewrite (ew_EV (xvf v) (xvf_range _ _ _ _ FP)), Z.add_0_r. reflexivity. Qed.
Lemma d_sub : fv_pn v = fv_end v - fv_rsv v -> fv_rsv v <= fv_end v - fv_p v ->
  sv_denot (EV (xvf v)) (SAlu ALU_SUB (SOff aEND 0) (SOff aPN 0)) = sv_denot (EV (xvf v)) (SOff aRSV 0).
Proof.
intros HP HR. pose proof (fp_vals _ _ _ _ FP). weq. den. rewrite alu64_sub, !lit64_small by lin. unfold sub64. rewrite Z.mod_small by lin. lin.
Qed.
Lemma al_n_alias : alias_ok (EV (xvf v)) (n_alias r).
Proof.
pose proof (fp_r _ _ _ _ FP) as R. pose proof HRC as HR. pose proof pn_val as PV.
pose proof (lin_facts _ _ _ _ FP) as LF; cbn zeta in LF.
pose proof (fp_vals _ _ _ _ FP) as V. pose proof d_end as DE. pose proof d_pn as DP. pose proof d_sub as DS.
destruct r; unfold n_alias; cbn [alias_ok].
- apply rcase_R0 in HR. split; [|exact I]. rewrite (PV (fv_end v)) by lia. rewrite DE by lia. rewrite Z.add_0_r. reflexivity.
- destruct R as (_ & B & P & Q). split; [rewrite (PV (fv_pn v)) by lia; rewrite DP; reflexivity|].
  split; [apply DS; assumption | exact I].
- destruct R as (_ & B & Q). apply rcase_R5 in HR. split; [|exact I].
  rewrite (PV (fv_end v + -5)) by lia. rewrite DE by lia. reflexivity.
- destruct R as (_ & B & P & Q). split; [rewrite (PV (fv_pn v)) by lia; rewrite DP; reflexivity|].
  split; [apply DS; assumption | exact I].
Qed.
Lemma lor_shift5 x y : 0 <= x -> 0 <= y < 32 -> Z.lor (Z.shiftl x 5) y = x * 32 + y.
Proof.
intros Hx Hy.
assert (H0 : Z.land (Z.shiftl x 5) y = 0).
{ apply Z.bits_inj'. intros j Hj. rewrite Z.land_spec, Z.shiftl_spec, Z.bits_0 by lia.
  destruct (Z.lt_ge_cases j 5) as [Hl|Hl].
  - rewrite Z.testbit_neg_r by lia. reflexivity.
  - destruct (Z.eq_dec y 0) as [->|Hy0]; [rewrite Z.bits_0; apply andb_false_r|].
    assert (Hp : y < 2 ^ j) by (apply (Z.lt_le_trans _ (2 ^ 5)); [change (2 ^ 5) with 32; lia | apply Z.pow_le_mono_r; lia]).
    assert (Hlog : Z.log2 y < j) by (apply (proj1 (Z.log2_lt_pow2 y j ltac:(lia))); exact Hp).
    rewrite (Z.bits_above_log2 y j) by lia.
    apply andb_false_r. }
rewrite <- Z.lxor_lor by exact H0. rewrite <- Z.add_nocarry_lxor by exact H0.
rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.
Lemma al_hdr_alias : alias_ok (EV (xvf v)) (hdr_alias r).
Proof.
pose proof (fp_r _ _ _ _ FP) as R. pose proof (fp_vals _ _ _ _ FP) as V. pose proof (fp_idx _ _ _ _ FP) as HI.
pose proof (lin_facts _ _ _ _ FP) as LF; cbn zeta in LF.
assert (DH : sv_denot (EV (xvf v)) (SOff aH3 0) = Z_to_bv 64 (fv_h3 v))
  by (cbn [sv_denot]; rewrite (ew_EV (xvf v) (xvf_range _ _ _ _ FP)), Z.add_0_r; reflexivity).
assert (DI : sv_denot (EV (xvf v)) (SOff aIDX 0) = Z_to_bv 64 (fv_idx v))
  by (cbn [sv_denot]; rewrite (ew_EV (xvf v) (xvf_range _ _ _ _ FP)), Z.add_0_r; reflexivity).
assert (DR : sv_denot (EV (xvf v)) (SOff aRSV 0) = Z_to_bv 64 (fv_rsv v))
  by (cbn [sv_denot]; rewrite (ew_EV (xvf v) (xvf_range _ _ _ _ FP)), Z.add_0_r; reflexivity).
assert (Hi32 : 0 <= fv_idx v < 32) by lia.
destruct r; unfold hdr_alias; cbn [alias_ok]; (split; [|exact I]); rewrite DH; apply bv_eq.
- den. rewrite alu64_or, !u64_lit by lia. rewrite Z.lor_0_l. lia.
- destruct R as (H & B & _). den. rewrite alu64_or, alu64_sll, !u64_lit by lia.
  change (5 mod 64) with 5. unfold sll64. rewrite (Z.mod_small (Z.shiftl _ 5)) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  rewrite lor_shift5 by lia. lia.
- destruct R as (H & B & _). den. rewrite alu64_or, !u64_lit by lia.
  replace 160 with (Z.shiftl 5 5) by reflexivity. rewrite lor_shift5 by lia. lia.
- destruct R as (H & B & _). den. rewrite alu64_or, !u64_lit by lia.
  replace 160 with (Z.shiftl 5 5) by reflexivity. rewrite lor_shift5 by lia. lia.
Qed.
End g.
Ltac reg_num2 := unfold reg_end1w, reg_pnw, reg_end5w, reg_end5w5; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks]; reg_num.
Section h. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma rok_pnw k r v m (FP : free_pre k r v m) (HGW : forall x, fv_glo v <= x < fv_ghi v -> writable_at src0segs m x) :
  match r with R14 | R6 => region_ok src0segs (EV (xvf v)) m reg_pnw | _ => True end.
Proof.
pose proof (fp_c_pn _ _ _ _ FP) as C. pose proof (fp_pn6 _ _ _ _ FP) as P6. destruct r; try exact I;
(apply region_ok_intro; reg_num2; [lin | lin | intros o Ho; apply HGW; lin |]);
repeat (apply Forall_cons || apply Forall_nil); chunk0_from C.
Qed.
Lemma rok_end5w k r v m (FP : free_pre k r v m) (HGW : forall x, fv_glo v <= x < fv_ghi v -> writable_at src0segs m x) :
  match r with R5 | R6 => region_ok src0segs (EV (xvf v)) m reg_end5w | _ => True end.
Proof.
pose proof (fp_c_end5 _ _ _ _ FP) as C. destruct r; try exact I; destruct C as (C4 & C5 & LE);
(apply region_ok_intro; reg_num2; [lin | lin | intros o Ho; apply HGW; lin |]);
repeat (apply Forall_cons || apply Forall_nil);
first [chunk0_from C5 | chunk_from C4 | chunk0_from (fp_c_end _ _ _ _ FP)].
Qed.
Lemma rok_end5w5 k r v m (FP : free_pre k r v m) (HGW : forall x, fv_glo v <= x < fv_ghi v -> writable_at src0segs m x) :
  r = R5 -> region_ok src0segs (EV (xvf v)) m reg_end5w5.
Proof.
intros ->. pose proof (fp_c_end5 _ _ _ _ FP) as C. pose proof (fp_r _ _ _ _ FP) as R. cbn in C, R. destruct C as (C4 & C5 & LE).
destruct R as (_ & R5 & _).
apply region_ok_intro; reg_num2; [lin | lin | intros o Ho; apply HGW; lin |].
repeat (apply Forall_cons || apply Forall_nil).
- chunk0_from C5.
- rewrite R5 in C4. apply (chunk_ok_val _ _ _ _ _ _ 5); [reflexivity | lia | eapply (bytes_are_at _ _ _ _ _ C4); lin].
- chunk0_from (fp_c_end _ _ _ _ FP).
Qed.
Lemma al_regions_ok k r v m (FP : free_pre k r v m) (HK : k <> K3b)
  (HGW : forall x, fv_glo v <= x < fv_ghi v -> writable_at src0segs m x) :
  Forall (region_ok src0segs (EV (xvf v)) m) (al_rest k r).
Proof.
pose proof (rok_hdr _ _ _ _ FP). pose proof (rok_grp _ _ _ _ FP). pose proof (rok_meta _ _ _ _ FP). pose proof (rok_area _ _ _ _ FP).
pose proof (rok_ctx _ _ _ _ FP). pose proof (rok_nl _ _ _ _ FP). pose proof (rok_tq _ _ _ _ FP HK) as T.
pose proof (rok_end1 _ _ _ _ FP) as E1. pose proof (rok_end5w _ _ _ _ FP HGW) as E5. pose proof (rok_pnw _ _ _ _ FP HGW) as PN.
pose proof (rok_end5w5 _ _ _ _ FP HGW) as E55.
unfold al_rest, al_common. destruct k, r; try (exfalso; apply HK; reflexivity); cbn [k_mem w_end app] in *;
repeat (apply Forall_cons || apply Forall_nil); try assumption; first [exact E1 | apply E55; reflexivity].
Qed.
Lemma al_pd k r v m (FP : free_pre k r v m) (HK : k <> K3b) : pairwise_disjoint (EV (xvf v)) (al_rest k r).
Proof.
pose proof (fp_pn6 _ _ _ _ FP) as P6. pose proof (fp_c_end5 _ _ _ _ FP) as E5.
unfold al_rest, al_common. destruct k, r; try (exfalso; apply HK; reflexivity);
cbn [k_mem w_end app pairwise_disjoint all_disjoint];
repeat match goal with |- _ /\ _ => split | |- True => exact I end; try (destruct E5 as (_ & _ & E5)); reg_num2; lin.
Qed.
Lemma al_mem_ok k r v m (FP : free_pre k r v m) (HK : k <> K3b)
  (HGW : forall x, fv_glo v <= x < fv_ghi v -> writable_at src0segs m x) :
  mem_ok src0segs (EV (xvf v)) m (al_rest k r).
Proof.
split; [destruct k, r; try (exfalso; apply HK; reflexivity); vm_compute; reflexivity|].
split; [exact (al_regions_ok k r v m FP HK HGW) | exact (al_pd k r v m FP HK)].
Qed.
Lemma frame_disj k r v m (FP : free_pre k r v m) (HK : k <> K3b) : Forall (extent_disjoint (EV (xvf v)) reg_frame) (al_rest k r).
Proof.
pose proof (fp_pn6 _ _ _ _ FP) as P6. pose proof (fp_c_end5 _ _ _ _ FP) as E5.
unfold al_rest, al_common. destruct k, r; try (exfalso; apply HK; reflexivity); cbn [k_mem w_end app];
repeat (apply Forall_cons || apply Forall_nil); try (destruct E5 as (_ & _ & E5)); unfold reg_frame; reg_num2; lin.
Qed.
Lemma al_atoms_lt k r : ss_atoms_lt 64 (ss_al0 k r) = true.
Proof. destruct k, r; vm_compute; reflexivity. Qed.
Lemma al_rest_bases k r E E' : env_agree 64 E E' ->
  forall x, In x (al_rest k r) -> base_val E' (r_base x) = base_val E (r_base x).
Proof.
intros [HA _] x Hx.
assert (HB : forall n, (n < 64)%nat -> base_val E' (Some n) = base_val E (Some n)) by (intros n Hn; cbn; rewrite (HA n Hn); reflexivity).
unfold al_rest, al_common in Hx. destruct k, r; cbn [k_mem w_end app In] in Hx;
repeat (destruct Hx as [<- | Hx]; [first [reflexivity | apply HB; unfold aP, aMEM, aG, aAREA, aTQ, aEND, aPN; lia] |]); destruct Hx.
Qed.
Lemma al_windows_not_img k r v m (FP : free_pre k r v m) (HK : k <> K3b) :
  forall a, in_wrange (EV (xvf v)) (al_mem k r) a -> ~ in_img1 a.
Proof.
pose proof (fp_grp _ _ _ _ FP) as (_ & _ & _ & _ & _ & _ & _ & _ & GN).
pose proof (fp_ar _ _ _ _ FP) as (_ & _ & _ & _ & _ & AN & _).
pose proof (fp_c_end5 _ _ _ _ FP) as E5. pose proof (fp_pn6 _ _ _ _ FP) as P6.
intros a (x & Hx & Ha). revert Ha.
unfold al_mem, al_rest, al_common in Hx. destruct k, r; try (exfalso; apply HK; reflexivity); cbn [k_mem w_end app In] in Hx;
repeat (destruct Hx as [<- | Hx]; [unfold reg_frame; reg_num2; intros Ha; first [lia | apply GN; lin | apply AN; lin | (destruct E5 as (_ & _ & E5); apply GN; lin)] |]);
destruct Hx.
Qed.
Definition final_ok (ss : sstate) (k : kcase) (r : rcase) : bool :=
  (ss_pc ss =? AL_END) && match ss_resv ss with None => true | Some _ => false end &&
  sv_eqb (sr_get (ss_regs ss) 1) (SOff aRA0 0) && sv_eqb (sr_get (ss_regs ss) 2) (SOff 2 32) &&
  sv_eqb (sr_get (ss_regs ss) 8) (SOff aS00 0) && sv_eqb (sr_get (ss_regs ss) 9) (SOff aS10 0) &&
  sv_eqb (sr_get (ss_regs ss) 10) (SOff 10 0) &&
  forallb (fun i => sv_eqb (sr_get (ss_regs ss) (nat_to_reg i)) (SOff i 0)) [3; 4; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat &&
  mem_same (al_mem k r) (ss_mem ss).
Lemma run_al_ok k r : k <> K3b -> snd (run_al k r) = RS_running /\ final_ok (fst (run_al k r)) k r = true.
Proof. intros HK. destruct k, r; try (exfalso; apply HK; reflexivity); vm_compute; split; reflexivity. Qed.
End h.

Section g2. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma al_st_ok0 k r v m (FP : free_pre k r v m) (HK : k <> K3b)
  (HEP : fv_end v - fv_p v = fv_rsv v + xvf v 9) (HR6 : r = R6 -> fv_rsv v <= 2 ^ 20)
  (HGW : forall x, fv_glo v <= x < fv_ghi v -> writable_at src0segs m x)
  (H8 : getr (fv_regs v) 8 = Z_to_bv 64 16) (H9 : 0 <= xvf v 9) (HRC : rcase_of (fv_rsv v) = r) :
  st_ok src0segs (EV (xvf v)) (ss_al0 k r) (mkst (fv_regs v) (Z_to_bv 64 AL_RET) m (seg_rom src0segs)).
Proof.
unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_al0 resv_denot].
repeat (split; [reflexivity|]). split; [eapply al_regs_ok; eassumption|]. split; [exact (al_mem_ok k r v m FP HK HGW)|].
unfold al_facts, free_facts. cbn [f_atoms f_conds f_alias]. split; [| split].
- apply atoms_ok_app; [eapply al_atoms_extra; eassumption|].
  apply atoms_ok_app; [apply (atoms_common _ _ _ _ FP) | apply atoms_ok_app; [apply (atoms_k _ _ _ _ FP) | apply (atoms_r _ _ _ _ FP)]].
- apply conds_ok_app; [apply (conds_common _ _ _ _ FP) | apply conds_ok_app; [apply (conds_k _ _ _ _ FP) | apply (conds_r _ _ _ _ FP)]].
- apply alias_ok_app.
  + apply alias_ok_app; [apply (alias_common _ _ _ _ FP) | apply alias_ok_app; [apply (alias_k _ _ _ _ FP) | apply (alias_r _ _ _ _ FP)]].
  + apply alias_ok_app; [eapply al_end_alias; eassumption | apply alias_ok_app; [eapply al_n_alias; eassumption | eapply al_hdr_alias; eassumption]].
Qed.
End g2.

Section d. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variables (L : layout) (A : astate) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model).
Variables (g : sptr) (am : ameta) (idx : Z) (fr : frame) (a : sptr) (ka : Z) (rg : YO0i.region).
Hypothesis MR : MRc B1 L A mem md.
Hypothesis RSV : rsv_ok A.
Hypothesis Hu : usedX [] A g am.
Hypothesis Hidx : 0 <= idx <= am_last am.
Hypothesis Hfr : ss_fr (nth_slot am idx) = Some fr.
Hypothesis Hk : fr_kind fr = FUser.
Hypothesis Hin : In (frame_ptr am idx fr, fr_n fr) (user_blocks A).
Hypothesis Ha0 : getr regs 10 = Z_to_bv 64 (ptr_addr L (frame_ptr am idx fr)).
Hypothesis Hsp : spZ regs mod 16 = 0 /\ alloc_ceiling + ALLOC_STACK <= spZ regs /\ spZ regs < 2 ^ 63.
Hypothesis Hstk : forall x, spZ regs - ALLOC_STACK <= x < spZ regs -> writable_at src0segs mem x.
Hypothesis Harea : In a (st_areas A) /\ 0 <= ka < METAS_PER_AREA /\ g = padd a (AREA_HDR + META_SIZE * ka).
Hypothesis Hrg : region_of A (prid (am_mem am)) = Some rg /\ rg_kind rg = RkMap /\ rg_live rg = true /\
0 <= poff (am_mem am) /\ poff (am_mem am) + group_extent am + IB <= rg_len rg.
Hypothesis Hn : fr_n fr < MMAP_THRESHOLD.
Hypothesis H8 : getr regs 8 = Z_to_bv 64 16.
Hypothesis H9 : getr regs 9 = Z_to_bv 64 (fr_n fr).
Variables (s1v s0v rav : Z).
Hypothesis Hvals : 0 <= s1v < 2 ^ 64 /\ 0 <= s0v < 2 ^ 64 /\ 0 <= rav < 2 ^ 64.
Hypothesis Hb8 : bytes_are mem (spZ regs + 8) 8 s1v.
Hypothesis Hb16 : bytes_are mem (spZ regs + 16) 8 s0v.
Hypothesis Hb24 : bytes_are mem (spZ regs + 24) 8 rav.
Hypothesis Hret : Hoare.ret_ok (Z_to_bv 64 rav).

Definition kc : kcase := kcase_of am.
Definition rcv : rcase := rcase_of (reserved_of am fr).
Definition vv : fvals := fv_of regs L g am idx fr a (rg_len rg).

Lemma FP : free_pre kc rcv vv mem.
Proof.
unfold kc, rcv, vv. eapply free_pre_intro; eassumption.
Qed.
Lemma HW : WF A. Proof using native_image_ctx MR. exact (mc_wf _ _ _ _ _ MR). Qed.

(* below the mmap threshold the slot is in a size-class group: not K3b, and its stride is under 2^20 *)
Lemma small_group : 0 <= am_sc am < 48 /\ stride_of am * (am_last am + 1) < 2 ^ 20.
Proof.
pose proof (inv_groups HW g am Hu) as G.
destruct G as (_ & _ & Gsl & Gcl & _).
destruct Gcl as [(Hsc & Hl0 & _ & _ & _ & [D | (fr0 & Hfr0 & Hk0 & Hn0)]) | (Hsc & _ & _ & Hst)].
- discriminate D.
- exfalso. assert (idx = 0) by lia. subst idx. rewrite Hfr in Hfr0. injection Hfr0 as <-. lia.
- split; [exact Hsc | exact Hst].
Qed.
Lemma kc_not_K3b : kc <> K3b.
Proof.
pose proof small_group as [Hsc _]. unfold kc, kcase_of.
destruct (am_sc am =? 63) eqn:E; [apply Z.eqb_eq in E; lia|].
destruct (am_maplen am =? 0); [discriminate|]. destruct (am_last am =? 0); discriminate.
Qed.
Lemma rsv_small : reserved_of am fr <= 2 ^ 20.
Proof.
pose proof small_group as [_ Hst].
pose proof (inv_groups HW g am Hu) as G. destruct G as (_ & _ & Gsl & _).
pose proof (Gsl idx Hidx) as (_ & _ & S3). rewrite Hfr in S3. destruct S3 as (_ & _ & (Nf & Of & Bf & _) & _).
unfold reserved_of, UNIT, IB in *. nia.
Qed.
(* every byte of the slot's group region is present, so writable *)
Lemma group_writable : forall x, fv_glo vv <= x < fv_ghi vv -> writable_at src0segs mem x.
Proof.
intros x Hx. apply present_writable.
destruct Hrg as (Hrg1 & Hrgk & Hrgl & _).
pose proof (proj1 (Forall_forall _ _) (mc_foot _ _ _ _ _ MR) _ (footprint_region_In A (prid (am_mem am)) rg Hrg1 Hrgk Hrgl)) as F.
cbn [foot_ok fst snd loc_addr] in F. apply F. unfold vv, fv_glo, fv_ghi, fv_of in Hx. cbn in Hx. lia.
Qed.
Lemma P_range : 4096 <= ptr_addr L (frame_ptr am idx fr) /\ ptr_addr L (frame_ptr am idx fr) + fr_n fr <= alloc_ceiling /\ 0 <= fr_n fr.
Proof.
destruct (block_region A (frame_ptr am idx fr) (fr_n fr) HW Hin) as (kr & o & rg0 & Ep & Hrg0 & _ & Hl0 & Ho & Hn0 & Hon & _).
destruct (lg_placed _ _ _ _ (mc_ledger _ _ _ _ _ MR) kr rg0 Hrg0 Hl0) as (_ & H1 & H2 & _).
unfold ptr_addr. rewrite Ep. cbn [loc_addr]. lia.
Qed.
Lemma u64_small x : 0 <= x < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 x) = x.
Proof. intros H. rewrite Z_to_bv_unsigned. apply bv_wrap_small. exact H. Qed.
Lemma xvf9 : xvf vv 9 = fr_n fr.
Proof.
pose proof P_range. pose proof alloc_ceiling_lt.
unfold vv, xvf. cbn [Nat.ltb Nat.leb fv_regs fv_of]. change (nat_to_reg 9) with (9%bv : bv 5). rewrite H9. apply u64_small. lia.
Qed.
Lemma fvp : fv_p vv = ptr_addr L (frame_ptr am idx fr).
Proof.
pose proof P_range. pose proof alloc_ceiling_lt.
unfold vv, fv_p. cbn [fv_regs fv_of]. rewrite Ha0. apply u64_small. lia.
Qed.
Lemma HEPv : fv_end vv - fv_p vv = fv_rsv vv + xvf vv 9.
Proof.
rewrite xvf9, fvp. unfold vv, fv_of. cbn [fv_end fv_rsv].
unfold slot_end, frame_ptr, slot_start, reserved_of, ptr_addr. destruct (am_mem am). cbn [padd loc_addr]. unfold UNIT, IB. lia.
Qed.
Lemma suffix_st_ok0 :
  st_ok src0segs (EV (xvf vv)) (ss_al0 kc rcv) (mkst regs (Z_to_bv 64 AL_RET) mem (seg_rom src0segs)).
Proof.
change regs with (fv_regs vv).
apply al_st_ok0.
- exact FP.
- exact kc_not_K3b.
- exact HEPv.
- intros _. exact rsv_small.
- exact group_writable.
- exact H8.
- rewrite xvf9. pose proof P_range. lia.
- reflexivity.
Qed.
Definition xv' (i : nat) : Z :=
  if Nat.eqb i aRA0 then rav else if Nat.eqb i aS00 then s0v else if Nat.eqb i aS10 then s1v else xvf vv i.
Definition E' : env := EV xv'.
Lemma xv'_range : forall i, 0 <= xv' i < 2 ^ 64.
Proof.
pose proof FP as F. intros i. unfold xv'.
destruct (Nat.eqb i aRA0); [lia|]. destruct (Nat.eqb i aS00); [lia|]. destruct (Nat.eqb i aS10); [lia|].
exact (xvf_range _ _ _ _ F i).
Qed.
Lemma agree' : env_agree 64 (EV (xvf vv)) E'.
Proof.
split; [|reflexivity]. intros i Hi. unfold E', EV. cbn [ew]. unfold xv'.
destruct (Nat.eqb_spec i aRA0); [unfold aRA0 in *; lia|]. destruct (Nat.eqb_spec i aS00); [unfold aS00 in *; lia|].
destruct (Nat.eqb_spec i aS10); [unfold aS10 in *; lia|]. reflexivity.
Qed.
Lemma U'_off0 i : bv_unsigned (sv_denot E' (SOff i 0)) = xv' i.
Proof. exact (U_off0 xv' xv'_range i). Qed.
Lemma sp_val : xv' 2 = spZ regs.
Proof.
pose proof Hsp. pose proof alloc_ceiling_lt. unfold xv'. cbn [Nat.eqb aRA0 aS00 aS10].
unfold vv, xvf. cbn [Nat.ltb Nat.leb fv_regs fv_of]. reflexivity.
Qed.
Lemma frame_region_ok : region_ok src0segs E' mem reg_frame.
Proof.
pose proof Hsp as HS. pose proof alloc_ceiling_lt.
assert (HSP0 : 0 <= spZ regs) by (unfold spZ; apply bv_unsigned_in_range).
assert (HB : base_val E' (Some aSP) = spZ regs) by (cbn [base_val]; unfold E', EV; cbn [ew]; rewrite u64_small by (apply xv'_range); exact sp_val).
apply region_ok_intro; cbn [reg_frame r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB.
- lia. - lia. - intros o Ho; lia.
- repeat (apply Forall_cons || apply Forall_nil); (eapply chunk_ok_val; [apply U'_off0 | | ]).
  + cbn. unfold xv'. cbn. lia.
  + exact Hb8.
  + cbn. unfold xv'. cbn. lia.
  + exact Hb16.
  + cbn. unfold xv'. cbn. lia.
  + exact Hb24.
Qed.
Lemma suffix_st_ok :
  st_ok src0segs E' (ss_al kc rcv) (mkst regs (Z_to_bv 64 AL_RET) mem (seg_rom src0segs)).
Proof.
pose proof (st_ok_agree src0segs 64 _ _ _ _ suffix_st_ok0 agree' (al_atoms_lt kc rcv)) as S.
apply (st_ok_add_region src0segs E' _ _ reg_frame S); [reflexivity | exact frame_region_ok |].
pose proof (frame_disj kc rcv vv mem FP kc_not_K3b) as D.
pose proof (al_rest_bases kc rcv _ _ agree') as BB.
assert (HB2 : base_val E' (r_base reg_frame) = base_val (EV (xvf vv)) (r_base reg_frame))
  by (unfold reg_frame; cbn [r_base]; unfold base_val; rewrite (proj1 agree' aSP) by (unfold aSP; lia); reflexivity).
cbn [ss_mem ss_al0]. rewrite Forall_forall in D |- *. intros x Hx. specialize (D x Hx).
unfold extent_disjoint in *. rewrite HB2, (BB x Hx). exact D.
Qed.
Definition callee_rest : list nat := [3; 4; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat.
Definition Qsuf (c : config) : Prop :=
  exists regs' mem', c = mkCfg (mkst regs' (Z_to_bv 64 rav) mem' (seg_rom src0segs)) md /\
  getr regs' 10 = getr regs 10 /\ getr regs' 2 = Z_to_bv 64 (spZ regs + 32) /\
  getr regs' 8 = Z_to_bv 64 s0v /\ getr regs' 9 = Z_to_bv 64 s1v /\
  (forall i, In i callee_rest -> getr regs' (nat_to_reg i) = getr regs (nat_to_reg i)) /\
  (forall z, mbyte src0segs mem' z = mbyte src0segs mem z) /\
  (forall z, present mem z -> present mem' z) /\
  (forall z, writable_at src0segs mem z <-> writable_at src0segs mem' z).
Lemma fetch_end : fetch_word src0segs (Z_to_bv 64 AL_END) = Some (0x00008067%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
Lemma decode_ret' : decode_any (0x00008067%bv : bv 32) = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl_bv. Qed.
Lemma den' i z : 0 <= xv' i + z < 2 ^ 64 -> sv_denot E' (SOff i z) = Z_to_bv 64 (xv' i + z).
Proof. intros H. cbn [sv_denot]. unfold E'. rewrite (ew_EV xv' xv'_range). reflexivity. Qed.
Lemma den_reg i : (i < 32)%nat -> i <> aRA0 -> i <> aS00 -> i <> aS10 -> sv_denot E' (SOff i 0) = getr regs (nat_to_reg i).
Proof.
intros Hi H1 H2 H3. rewrite den' by (pose proof (xv'_range i); lia). rewrite Z.add_0_r.
unfold xv'. apply Nat.eqb_neq in H1, H2, H3. rewrite H1, H2, H3.
unfold vv, xvf. apply Nat.ltb_lt in Hi. rewrite Hi. cbn [fv_regs fv_of]. apply Z_to_bv_bv_unsigned.
Qed.
Lemma wrange_E' : forall z, in_wrange E' (al_mem kc rcv) z -> in_wrange (EV (xvf vv)) (al_mem kc rcv) z.
Proof.
intros z (x & Hx & Ha). exists x. split; [exact Hx|].
assert (HB : base_val E' (r_base x) = base_val (EV (xvf vv)) (r_base x)).
{ destruct Hx as [<- | Hx]; [| exact (al_rest_bases kc rcv _ _ agree' x Hx)].
  unfold reg_frame; cbn [r_base]; unfold base_val; rewrite (proj1 agree' aSP) by (unfold aSP; lia); reflexivity. }
rewrite <- HB. exact Ha.
Qed.
Theorem suffix_SR : m_halted md = None -> m_vm_lazy md = [] ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 AL_RET) mem (seg_rom src0segs)) md) Qsuf.
Proof.
intros Hh Hl.
destruct (run_al_ok kc rcv kc_not_K3b) as [Hst Hfin].
destruct (run_al kc rcv) as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin. subst st.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlDefs.run_al in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 2000 AL_END E' _ _ _ _ suffix_st_ok Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
unfold final_ok in Hfin.
repeat match type of Hfin with _ && _ = true => apply andb_prop in Hfin as [Hfin ?X] end.
rename Hfin into Hpc. apply Z.eqb_eq in Hpc.
destruct (ss_resv ssf) eqn:Hrv; [discriminate|].
match goal with H : sv_eqb (sr_get _ 1) _ = true |- _ => apply sv_eqb_eq in H; rename H into R1 end.
match goal with H : sv_eqb (sr_get _ 2) _ = true |- _ => apply sv_eqb_eq in H; rename H into R2 end.
match goal with H : sv_eqb (sr_get _ 8) _ = true |- _ => apply sv_eqb_eq in H; rename H into R8 end.
match goal with H : sv_eqb (sr_get _ 9) _ = true |- _ => apply sv_eqb_eq in H; rename H into R9 end.
match goal with H : sv_eqb (sr_get _ 10) _ = true |- _ => apply sv_eqb_eq in H; rename H into R10 end.
match goal with H : forallb _ _ = true |- _ => rename H into RC end.
match goal with H : mem_same _ _ = true |- _ => rename H into MS end.
pose proof HSf as HSf'. rewrite (st_ok_mkst E' ssf msf HSf Hrv), Hpc.
pose proof (st_ok_reg src0segs E' ssf msf 1 HSf) as G1. rewrite R1, den' in G1 by (unfold xv'; cbn; lia).
eapply SR_step; [exact Hh | exact Hl | reflexivity | eapply step_jalr_x0; [exact fetch_end | reflexivity | exact decode_ret' | exact G1] |].
cbn [ms_regs ms_mem mkst]. change (bv_signed (0%bv : bv 12)) with 0.
unfold xv' in *. cbn [Nat.eqb aRA0] in *. rewrite Z.add_0_r. unfold Hoare.ret_ok in Hret. rewrite Hret.
apply SR_ret. exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
assert (MOi : Forall (region_ok src0segs E' mem) (al_mem kc rcv)) by (destruct suffix_st_ok as (_ & _ & _ & _ & _ & _ & _ & (_ & M & _) & _); exact M).
assert (MOf : Forall (region_ok src0segs E' (ms_mem msf)) (ss_mem ssf)) by (destruct HSf' as (_ & _ & _ & _ & _ & _ & _ & (_ & M & _) & _); exact M).
cbn [ss_mem ss_al] in Hsk, Hfo.
repeat split.
- rewrite (st_ok_reg src0segs E' ssf msf 10 HSf'), R10. apply den_reg; unfold aRA0, aS00, aS10; lia.
- rewrite (st_ok_reg src0segs E' ssf msf 2 HSf'), R2, den' by (rewrite sp_val; pose proof Hsp; assert (0 <= spZ regs) by (unfold spZ; apply bv_unsigned_in_range); lia). rewrite sp_val. reflexivity.
- rewrite (st_ok_reg src0segs E' ssf msf 8 HSf'), R8, den' by (unfold xv'; cbn; lia). unfold xv'; cbn. rewrite Z.add_0_r. reflexivity.
- rewrite (st_ok_reg src0segs E' ssf msf 9 HSf'), R9, den' by (unfold xv'; cbn; lia). unfold xv'; cbn. rewrite Z.add_0_r. reflexivity.
- intros i Hi. rewrite forallb_forall in RC. pose proof (RC i Hi) as Ri. apply sv_eqb_eq in Ri.
  rewrite (st_ok_reg src0segs E' ssf msf _ HSf'), Ri. apply den_reg; unfold callee_rest in Hi; cbn in Hi; unfold aRA0, aS00, aS10; lia.
- intros z. set (a' := bv_unsigned (Z_to_bv 64 z)).
  assert (Ea : forall m0, mbyte src0segs m0 z = mbyte src0segs m0 a') by (intros m0; unfold mbyte, a'; rewrite Z_to_bv_bv_unsigned; reflexivity).
  rewrite !Ea. destruct (in_wrange_dec E' (al_mem kc rcv) a') as [Hw|Hw].
  + exact (mem_same_sound src0segs E' mem (ms_mem msf) _ _ MOi MOf Hsk MS a' Hw).
  + assert (Ez : Z_to_bv 64 a' = Z_to_bv 64 z) by (unfold a'; apply Z_to_bv_bv_unsigned).
    unfold mbyte. rewrite Ez. rewrite (Hfo (Z_to_bv 64 z) Hw). reflexivity.
- intros z (b & Hb). set (a' := bv_unsigned (Z_to_bv 64 z)).
  destruct (in_wrange_dec E' (al_mem kc rcv) a') as [Hw|Hw].
  + assert (W : writable_at src0segs (ms_mem msf) a') by exact (wrange_writable src0segs E' _ _ _ a' MOf Hsk Hw).
    pose proof (al_windows_not_img kc rcv vv mem FP kc_not_K3b a' (wrange_E' a' Hw)) as NI.
    destruct (writable_off_img_present (ms_mem msf) a' (bv_unsigned_in_range _ _) NI W) as (b' & Hb').
    exists b'. unfold a' in Hb'. rewrite Z_to_bv_bv_unsigned in Hb'. exact Hb'.
  + exists b. rewrite (Hfo (Z_to_bv 64 z) Hw). exact Hb.
- intros HW0. set (a' := bv_unsigned (Z_to_bv 64 z)).
  assert (Ea : forall m0, writable_at src0segs m0 z <-> writable_at src0segs m0 a')
    by (intros m0; unfold writable_at, a'; rewrite Z_to_bv_bv_unsigned; reflexivity).
  apply Ea. apply Ea in HW0. destruct (in_wrange_dec E' (al_mem kc rcv) a') as [Hw|Hw].
  + exact (wrange_writable src0segs E' _ _ _ a' MOf Hsk Hw).
  + assert (Ez : Z_to_bv 64 a' = Z_to_bv 64 z) by (unfold a'; apply Z_to_bv_bv_unsigned).
    revert HW0. unfold writable_at, wview. rewrite Ez. rewrite (Hfo (Z_to_bv 64 z) Hw). exact (fun h => h).
- intros HW0. set (a' := bv_unsigned (Z_to_bv 64 z)).
  assert (Ea : forall m0, writable_at src0segs m0 z <-> writable_at src0segs m0 a')
    by (intros m0; unfold writable_at, a'; rewrite Z_to_bv_bv_unsigned; reflexivity).
  apply Ea. apply Ea in HW0. destruct (in_wrange_dec E' (al_mem kc rcv) a') as [Hw|Hw].
  + exact (wrange_writable src0segs E' _ _ _ a' MOi eq_refl Hw).
  + assert (Ez : Z_to_bv 64 a' = Z_to_bv 64 z) by (unfold a'; apply Z_to_bv_bv_unsigned).
    revert HW0. unfold writable_at, wview. rewrite Ez. rewrite (Hfo (Z_to_bv 64 z) Hw). exact (fun h => h).
Qed.
End d.
Print Assumptions suffix_SR.

End NativeWorldImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YP0n YM06 YK0s YM02 YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YO0a YO0b YO0c YO0i YO0f YO0g YO0w YO0s YO0u YO15 YO10 YO0t YO0x YK1a YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YN03 YN02 YN2b YN25 YN26.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07 YN0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN2j.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN08 YN1d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import MemSame.
Import ListNotations.
Open Scope Z_scope.
Notation B1 := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms.
Ltac reg_num2 := unfold reg_end1w, reg_pnw, reg_end5w, reg_end5w5; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks]; reg_num.
