(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require LinFML NativeZERO12VRulesBaseL NativeZERO12VRulesL NativeDrv6DefsL NativeLinkLibL NativePatFactsL NativeSiteZeroL SupportYL01L YP06L YP09L YP0eL YP0mL.

Definition img_chkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.img_chk)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma img_chkL_eq : @img_chkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.img_chk.
Proof. unfold img_chkL.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.

Definition log_chkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.log_chk)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.in_blk_chk), '(@NativeLinkLibL.in_blk_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.cval_at), '(@NativeLinkLibL.cval_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.val_at4z), '(@NativeZERO12VRulesL.val_at4zL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.img_chk), '(@img_chkL))]).
Lemma log_chkL_eq : @log_chkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.log_chk.
Proof. unfold log_chkL.
  try rewrite NativeLinkLibL.in_blk_chkL_eq.
  try rewrite NativeLinkLibL.cval_atL_eq.
  try rewrite NativeZERO12VRulesL.val_at4zL_eq.
  try rewrite img_chkL_eq.
  reflexivity. Qed.

Definition N_cinvalL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.N_cinval)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.log_chk), '(@log_chkL))]).
Lemma N_cinvalL_eq : @N_cinvalL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.N_cinval.
Proof. unfold N_cinvalL.
  try rewrite log_chkL_eq.
  reflexivity. Qed.

Definition CR_cleanL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.CR_clean)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteZero.zrule), '(@NativeSiteZeroL.zruleL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.N_cinval), '(@N_cinvalL))]).
Lemma CR_cleanL_eq : @CR_cleanL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.CR_clean.
Proof. unfold CR_cleanL.
  try rewrite NativeSiteZeroL.zruleL_eq.
  try rewrite N_cinvalL_eq.
  reflexivity. Qed.

Definition precutL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.precut)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.havoc), '(@NativeZERO12VRulesBaseL.havocL))]).
Lemma precutL_eq : @precutL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.precut.
Proof. unfold precutL.
  try rewrite NativeZERO12VRulesBaseL.havocL_eq.
  reflexivity. Qed.

Definition patsKL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.patsK)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.PatFacts.pats), '(@NativePatFactsL.patsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.precut), '(@precutL))]).
Lemma patsKL_eq : @patsKL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.patsK.
Proof. unfold patsKL.
  try rewrite NativePatFactsL.patsL_eq.
  try rewrite precutL_eq.
  reflexivity. Qed.

Definition fail_patKL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.fail_patK)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.patsK), '(@patsKL))]).
Lemma fail_patKL_eq : @fail_patKL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.fail_patK.
Proof. unfold fail_patKL.
  try rewrite patsKL_eq.
  reflexivity. Qed.

Definition fail_chkKL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.fail_chkK)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.in_blk_chk), '(@NativeLinkLibL.in_blk_chkL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.PatFacts.pcell_wf), '(@NativePatFactsL.pcell_wfL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.fail_patK), '(@fail_patKL))]).
Lemma fail_chkKL_eq : @fail_chkKL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.fail_chkK.
Proof. unfold fail_chkKL.
  try rewrite NativeLinkLibL.in_blk_chkL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite NativePatFactsL.pcell_wfL_eq.
  try rewrite fail_patKL_eq.
  reflexivity. Qed.

Definition N_tfail2KL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.N_tfail2K)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.fail_chkK), '(@fail_chkKL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.fail_patK), '(@fail_patKL))]).
Lemma N_tfail2KL_eq : @N_tfail2KL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.N_tfail2K.
Proof. unfold N_tfail2KL.
  try rewrite fail_chkKL_eq.
  try rewrite fail_patKL_eq.
  reflexivity. Qed.

Definition CR_bufL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.CR_buf)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteZero.zrule), '(@NativeSiteZeroL.zruleL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.N_tfail2K), '(@N_tfail2KL))]).
Lemma CR_bufL_eq : @CR_bufL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.CR_buf.
Proof. unfold CR_bufL.
  try rewrite NativeSiteZeroL.zruleL_eq.
  try rewrite N_tfail2KL_eq.
  reflexivity. Qed.

Definition dimg_chkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_chk)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.cval_at), '(@NativeLinkLibL.cval_atL))]).
Lemma dimg_chkL_eq : @dimg_chkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_chk.
Proof. unfold dimg_chkL.
  try rewrite NativeLinkLibL.cval_atL_eq.
  reflexivity. Qed.

Definition cok_P1KL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_P1K)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteZero.z_l1), '(@NativeSiteZeroL.z_l1L))]).
Lemma cok_P1KL_eq : @cok_P1KL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_P1K.
Proof. unfold cok_P1KL.
  try rewrite NativeSiteZeroL.z_l1L_eq.
  reflexivity. Qed.

Definition osv_eqbL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.osv_eqb)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@YP0mL.sv_eqbL))]).
Lemma osv_eqbL_eq : @osv_eqbL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.osv_eqb.
Proof. unfold osv_eqbL.
  try rewrite YP0mL.sv_eqbL_eq.
  reflexivity. Qed.

Definition cok_ptrL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_ptr)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.val_at), '(@NativeZERO12VRulesBaseL.val_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.osv_eqb), '(@osv_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.val_atn), '(@NativeZERO12VRulesL.val_atnL))]).
Lemma cok_ptrL_eq : @cok_ptrL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_ptr.
Proof. unfold cok_ptrL.
  try rewrite NativeZERO12VRulesBaseL.val_atL_eq.
  try rewrite osv_eqbL_eq.
  try rewrite NativeZERO12VRulesL.val_atnL_eq.
  reflexivity. Qed.

Definition cok_extraKL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_extraK)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.ss_atoms_lt), '(@YP06L.ss_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.mem_atoms_lt), '(@YP06L.mem_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_P1K), '(@cok_P1KL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_ptr), '(@cok_ptrL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.block_sep_check), '(@SupportYL01L.block_sep_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.gbL), '(@NativeDrv6DefsL.gbLL))]).
Lemma cok_extraKL_eq : @cok_extraKL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_extraK.
Proof. unfold cok_extraKL.
  try rewrite YP06L.ss_atoms_ltL_eq.
  try rewrite YP06L.mem_atoms_ltL_eq.
  try rewrite cok_P1KL_eq.
  try rewrite cok_ptrL_eq.
  try rewrite SupportYL01L.block_sep_checkL_eq.
  try rewrite NativeDrv6DefsL.gbLL_eq.
  reflexivity. Qed.

Definition wrap_extraKL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.wrap_extraK)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_extraK), '(@cok_extraKL))]).
Lemma wrap_extraKL_eq : @wrap_extraKL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.wrap_extraK.
Proof. unfold wrap_extraKL.
  try rewrite cok_extraKL_eq.
  reflexivity. Qed.

Definition sar_chkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.sar_chk)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.val_atn), '(@NativeZERO12VRulesL.val_atnL))]).
Lemma sar_chkL_eq : @sar_chkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.sar_chk.
Proof. unfold sar_chkL.
  try rewrite NativeZERO12VRulesL.val_atnL_eq.
  reflexivity. Qed.

Definition cok_readsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_reads)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.val_at), '(@NativeZERO12VRulesBaseL.val_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.lookups), '(@NativeZERO12VRulesL.lookupsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.val_atn), '(@NativeZERO12VRulesL.val_atnL))]).
Lemma cok_readsL_eq : @cok_readsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_reads.
Proof. unfold cok_readsL.
  try rewrite NativeZERO12VRulesBaseL.val_atL_eq.
  try rewrite NativeZERO12VRulesL.lookupsL_eq.
  try rewrite NativeZERO12VRulesL.val_atnL_eq.
  reflexivity. Qed.

Definition ok_resL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ok_res)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.val_at), '(@NativeZERO12VRulesBaseL.val_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.s_ext2), '(@YP0eL.s_ext2L))]).
Lemma ok_resL_eq : @ok_resL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ok_res.
Proof. unfold ok_resL.
  try rewrite NativeZERO12VRulesBaseL.val_atL_eq.
  try rewrite YP0eL.s_ext2L_eq.
  reflexivity. Qed.

Definition cok_chkKL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_chkK)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.y216_adapter_ok), '(@NativeZERO12VRulesL.y216_adapter_okL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.sar_chk), '(@sar_chkL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.PatFacts.pcell_wf), '(@NativePatFactsL.pcell_wfL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_reads), '(@cok_readsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ok_res), '(@ok_resL))]).
Lemma cok_chkKL_eq : @cok_chkKL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_chkK.
Proof. unfold cok_chkKL.
  try rewrite NativeZERO12VRulesL.y216_adapter_okL_eq.
  try rewrite sar_chkL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite NativePatFactsL.pcell_wfL_eq.
  try rewrite cok_readsL_eq.
  try rewrite ok_resL_eq.
  reflexivity. Qed.

Definition got_cellL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.got_cell)
  []).
Lemma got_cellL_eq : @got_cellL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.got_cell.
Proof. reflexivity. Qed.

Definition ok_cellsHL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ok_cellsH)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.got_cell), '(@got_cellL))]).
Lemma ok_cellsHL_eq : @ok_cellsHL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ok_cellsH.
Proof. unfold ok_cellsHL.
  try rewrite got_cellL_eq.
  reflexivity. Qed.

Definition ok_patHL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ok_patH)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.patsK), '(@patsKL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ok_cellsH), '(@ok_cellsHL))]).
Lemma ok_patHL_eq : @ok_patHL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ok_patH.
Proof. unfold ok_patHL.
  try rewrite patsKL_eq.
  try rewrite ok_cellsHL_eq.
  reflexivity. Qed.

Definition cok_finL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_fin)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.val_at), '(@NativeZERO12VRulesBaseL.val_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.val_atn), '(@NativeZERO12VRulesL.val_atnL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.lookups), '(@NativeZERO12VRulesL.lookupsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.sstore), '(@YP09L.sstoreL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.stores), '(@NativeZERO12VRulesBaseL.storesL))]).
Lemma cok_finL_eq : @cok_finL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_fin.
Proof. unfold cok_finL.
  try rewrite NativeZERO12VRulesBaseL.val_atL_eq.
  try rewrite NativeZERO12VRulesL.val_atnL_eq.
  try rewrite NativeZERO12VRulesL.lookupsL_eq.
  try rewrite YP09L.sstoreL_eq.
  try rewrite NativeZERO12VRulesBaseL.storesL_eq.
  reflexivity. Qed.

Definition NC_huge0KL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.NC_huge0K)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_chkK), '(@cok_chkKL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ok_patH), '(@ok_patHL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_fin), '(@cok_finL))]).
Lemma NC_huge0KL_eq : @NC_huge0KL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.NC_huge0K.
Proof. unfold NC_huge0KL.
  try rewrite cok_chkKL_eq.
  try rewrite ok_patHL_eq.
  try rewrite cok_finL_eq.
  reflexivity. Qed.

Definition NC_hugeKL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.NC_hugeK)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.wrap_extraK), '(@wrap_extraKL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.NC_huge0K), '(@NC_huge0KL))]).
Lemma NC_hugeKL_eq : @NC_hugeKL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.NC_hugeK.
Proof. unfold NC_hugeKL.
  try rewrite wrap_extraKL_eq.
  try rewrite NC_huge0KL_eq.
  reflexivity. Qed.

Definition ok_patKL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ok_patK)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.patsK), '(@patsKL))]).
Lemma ok_patKL_eq : @ok_patKL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ok_patK.
Proof. unfold ok_patKL.
  try rewrite patsKL_eq.
  reflexivity. Qed.

Definition NC_tok0KL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.NC_tok0K)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_chkK), '(@cok_chkKL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ok_patK), '(@ok_patKL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ok_res), '(@ok_resL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cok_fin), '(@cok_finL))]).
Lemma NC_tok0KL_eq : @NC_tok0KL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.NC_tok0K.
Proof. unfold NC_tok0KL.
  try rewrite cok_chkKL_eq.
  try rewrite ok_patKL_eq.
  try rewrite ok_resL_eq.
  try rewrite cok_finL_eq.
  reflexivity. Qed.

Definition NC_tokKL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.NC_tokK)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.wrap_extraK), '(@wrap_extraKL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.NC_tok0K), '(@NC_tok0KL))]).
Lemma NC_tokKL_eq : @NC_tokKL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.NC_tokK.
Proof. unfold NC_tokKL.
  try rewrite wrap_extraKL_eq.
  try rewrite NC_tok0KL_eq.
  reflexivity. Qed.

Definition wchk2L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.wchk2)
  []).
Lemma wchk2L_eq : @wchk2L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.wchk2.
Proof. reflexivity. Qed.

Definition lit_atL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.lit_at)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma lit_atL_eq : @lit_atL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.lit_at.
Proof. unfold lit_atL.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.

Definition eqv4L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.eqv4)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@YP0mL.sv_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.decide_cond2), '(@YP0eL.decide_cond2L))]).
Lemma eqv4L_eq : @eqv4L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.eqv4.
Proof. unfold eqv4L.
  try rewrite YP0mL.sv_eqbL_eq.
  try rewrite YP0eL.decide_cond2L_eq.
  reflexivity. Qed.

Definition leuL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.leu)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.decide_cond2), '(@YP0eL.decide_cond2L))]).
Lemma leuL_eq : @leuL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.leu.
Proof. unfold leuL.
  try rewrite YP0eL.decide_cond2L_eq.
  reflexivity. Qed.

Definition ltuL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ltu)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.decide_cond2), '(@YP0eL.decide_cond2L))]).
Lemma ltuL_eq : @ltuL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ltu.
Proof. unfold ltuL.
  try rewrite YP0eL.decide_cond2L_eq.
  reflexivity. Qed.

Definition exact4L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.exact4)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.cval_at), '(@NativeLinkLibL.cval_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ltu), '(@ltuL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.lit_at), '(@lit_atL))]).
Lemma exact4L_eq : @exact4L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.exact4.
Proof. unfold exact4L.
  try rewrite NativeLinkLibL.cval_atL_eq.
  try rewrite ltuL_eq.
  try rewrite lit_atL_eq.
  reflexivity. Qed.

Definition ptr_atL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ptr_at)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.cval_at), '(@NativeLinkLibL.cval_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.in_blk_chk), '(@NativeLinkLibL.in_blk_chkL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL))]).
Lemma ptr_atL_eq : @ptr_atL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ptr_at.
Proof. unfold ptr_atL.
  try rewrite NativeLinkLibL.cval_atL_eq.
  try rewrite NativeLinkLibL.in_blk_chkL_eq.
  try rewrite LazyBody.forallbL_eq.
  reflexivity. Qed.

Definition p4_ctxL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_ctx)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.in_blk_chk), '(@NativeLinkLibL.in_blk_chkL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.lit_at), '(@lit_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.cval_at), '(@NativeLinkLibL.cval_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.eqv4), '(@eqv4L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.leu), '(@leuL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.exact4), '(@exact4L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ptr_at), '(@ptr_atL))]).
Lemma p4_ctxL_eq : @p4_ctxL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_ctx.
Proof. unfold p4_ctxL.
  try rewrite NativeLinkLibL.in_blk_chkL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite lit_atL_eq.
  try rewrite NativeLinkLibL.cval_atL_eq.
  try rewrite eqv4L_eq.
  try rewrite leuL_eq.
  try rewrite exact4L_eq.
  try rewrite ptr_atL_eq.
  reflexivity. Qed.

Definition fdx_chunksL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.fdx_chunks)
  []).
Lemma fdx_chunksL_eq : @fdx_chunksL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.fdx_chunks.
Proof. reflexivity. Qed.

Definition chunk_byteL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.chunk_byte)
  []).
Lemma chunk_byteL_eq : @chunk_byteL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.chunk_byte.
Proof. reflexivity. Qed.

Definition byte_litL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.byte_lit)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.chunk_byte), '(@chunk_byteL))]).
Lemma byte_litL_eq : @byte_litL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.byte_lit.
Proof. unfold byte_litL.
  try rewrite LazyBody.existsbL_eq.
  try rewrite chunk_byteL_eq.
  reflexivity. Qed.

Definition chunk_litL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.chunk_lit)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.chunk_byte), '(@chunk_byteL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.byte_lit), '(@byte_litL))]).
Lemma chunk_litL_eq : @chunk_litL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.chunk_lit.
Proof. unfold chunk_litL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite chunk_byteL_eq.
  try rewrite byte_litL_eq.
  reflexivity. Qed.

Definition p4_frameL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_frame)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.in_blk_chk), '(@NativeLinkLibL.in_blk_chkL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.fdx_chunks), '(@fdx_chunksL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.chunk_lit), '(@chunk_litL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.cval_at), '(@NativeLinkLibL.cval_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@YP0mL.sv_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.exact4), '(@exact4L))]).
Lemma p4_frameL_eq : @p4_frameL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_frame.
Proof. unfold p4_frameL.
  try rewrite NativeLinkLibL.in_blk_chkL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite fdx_chunksL_eq.
  try rewrite chunk_litL_eq.
  try rewrite NativeLinkLibL.cval_atL_eq.
  try rewrite YP0mL.sv_eqbL_eq.
  try rewrite exact4L_eq.
  reflexivity. Qed.

Definition lin_decL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.lin_dec)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.decideL), '(@LinFML.decideLL))]).
Lemma lin_decL_eq : @lin_decL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.lin_dec.
Proof. unfold lin_decL.
  try rewrite LinFML.decideLL_eq.
  reflexivity. Qed.

Definition ltuLL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ltuL)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ltu), '(@ltuL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.lin_dec), '(@lin_decL))]).
Lemma ltuLL_eq : @ltuLL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ltuL.
Proof. unfold ltuLL.
  try rewrite ltuL_eq.
  try rewrite lin_decL_eq.
  reflexivity. Qed.

Definition geuLL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.geuL)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.decide_cond2), '(@YP0eL.decide_cond2L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.lin_dec), '(@lin_decL))]).
Lemma geuLL_eq : @geuLL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.geuL.
Proof. unfold geuLL.
  try rewrite YP0eL.decide_cond2L_eq.
  try rewrite lin_decL_eq.
  reflexivity. Qed.

Definition p4_pktL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_pkt)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.in_blk_chk), '(@NativeLinkLibL.in_blk_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.cval_at), '(@NativeLinkLibL.cval_atL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ltuL), '(@ltuLL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.geuL), '(@geuLL))]).
Lemma p4_pktL_eq : @p4_pktL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_pkt.
Proof. unfold p4_pktL.
  try rewrite NativeLinkLibL.in_blk_chkL_eq.
  try rewrite NativeLinkLibL.cval_atL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite ltuLL_eq.
  try rewrite geuLL_eq.
  reflexivity. Qed.

Definition wr_atL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.wr_at)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma wr_atL_eq : @wr_atL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.wr_at.
Proof. unfold wr_atL.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.

Definition p4_gotL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_got)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.wr_at), '(@wr_atL))]).
Lemma p4_gotL_eq : @p4_gotL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_got.
Proof. unfold p4_gotL.
  try rewrite wr_atL_eq.
  reflexivity. Qed.

Definition p4_imgL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_img)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.img_chk), '(@img_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.lit_at), '(@lit_atL))]).
Lemma p4_imgL_eq : @p4_imgL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_img.
Proof. unfold p4_imgL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite img_chkL_eq.
  try rewrite lit_atL_eq.
  reflexivity. Qed.

Definition prec_chkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.prec_chk)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_ctx), '(@p4_ctxL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_frame), '(@p4_frameL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_pkt), '(@p4_pktL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_got), '(@p4_gotL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.p4_img), '(@p4_imgL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.log_chk), '(@log_chkL))]).
Lemma prec_chkL_eq : @prec_chkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.prec_chk.
Proof. unfold prec_chkL.
  try rewrite p4_ctxL_eq.
  try rewrite p4_frameL_eq.
  try rewrite p4_pktL_eq.
  try rewrite p4_gotL_eq.
  try rewrite p4_imgL_eq.
  try rewrite log_chkL_eq.
  reflexivity. Qed.

Definition cdec_chkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cdec_chk)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_chk), '(@dimg_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.prec_chk), '(@prec_chkL))]).
Lemma cdec_chkL_eq : @cdec_chkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cdec_chk.
Proof. unfold cdec_chkL.
  try rewrite dimg_chkL_eq.
  try rewrite prec_chkL_eq.
  reflexivity. Qed.

Definition dimg_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.ltu), '(@ltuL))]).
Lemma dimg_okL_eq : @dimg_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_ok.
Proof. unfold dimg_okL.
  try rewrite ltuL_eq.
  reflexivity. Qed.
