(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/cgif/cgif_rgb_fuzzer/proofs/lib/YQ07.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and the modules it requires renamed to this library's (the same definitions under other file names). *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/FStep.v: its sym_run_toF_sound, renamed run_stopsU_sound, for a run that stops at a predicate on the state; the driver's proof, driveW_sound, is new. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig4.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig7.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Site.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Sound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S0.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S3.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S4.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6SDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvCoal.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvMR.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPostS.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWLin.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LinDrv.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset0.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaTop.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RnBig0.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation FNULL_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.FNULL_ok native_image_ctx) (only parsing).
Local Notation FREE_POST_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.FREE_POST_ok native_image_ctx) (only parsing).
Local Notation G10 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY01.G10 native_image_ctx) (only parsing).
Local Notation HA1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1f.HA1 native_image_ctx) (only parsing).
Local Notation HI := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1u.HI native_image_ctx) (only parsing).
Local Notation HI1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HI1 native_image_ctx) (only parsing).
Local Notation HL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0l.HL native_image_ctx) (only parsing).
Local Notation HL1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0n.HL1 native_image_ctx) (only parsing).
Local Notation HS0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HS0 native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation HW' := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HW' native_image_ctx) (only parsing).
Local Notation Ha0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Ha0 native_image_ctx) (only parsing).
Local Notation Hbs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hbs native_image_ctx) (only parsing).
Local Notation Hin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Hin native_image_ctx) (only parsing).
Local Notation Hmd := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hmd native_image_ctx) (only parsing).
Local Notation Hn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hn native_image_ctx) (only parsing).
Local Notation Inv2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.Inv2 native_image_ctx) (only parsing).
Local Notation Inv_add_cond := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv_add_cond native_image_ctx) (only parsing).
Local Notation Inv_coalesce := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv_coalesce native_image_ctx) (only parsing).
Local Notation Inv_shrink := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S4.Inv_shrink native_image_ctx) (only parsing).
Local Notation MC0_site := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S3.MC0_site native_image_ctx) (only parsing).
Local Notation MCV_site := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWSite.MCV_site native_image_ctx) (only parsing).
Local Notation MR_RUN_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvMR.MR_RUN_ok native_image_ctx) (only parsing).
Local Notation MSV_site := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWSite.MSV_site native_image_ctx) (only parsing).
Local Notation PM6_SOME_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.PM6_SOME_ok native_image_ctx) (only parsing).
Local Notation REA6_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.REA6_ok native_image_ctx) (only parsing).
Local Notation block_sep_check_mono := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.block_sep_check_mono native_image_ctx) (only parsing).
Local Notation driveW_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.driveW_ok native_image_ctx) (only parsing).
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_check_mono := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.free_check_mono native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation free_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.free_hints_spec native_image_ctx) (only parsing).
Local Notation free_site_hw := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.free_site_hw native_image_ctx) (only parsing).
Local Notation pm6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_check native_image_ctx) (only parsing).
Local Notation pmV_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.pmV_hints native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation pm_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.pm_hints_spec native_image_ctx) (only parsing).
Local Notation pm_hints_tabs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.pm_hints_tabs native_image_ctx) (only parsing).
Local Notation pm_site04_all := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig7.pm_site04_all native_image_ctx) (only parsing).
Local Notation rn6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_check native_image_ctx) (only parsing).
Local Notation rnV_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rnV_hints native_image_ctx) (only parsing).
Local Notation rn_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints native_image_ctx) (only parsing).
Local Notation rn_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRSound.rn_hints_spec native_image_ctx) (only parsing).
Local Notation run_stopsU := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.run_stopsU native_image_ctx) (only parsing).
Local Notation scan_preV := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.scan_preV native_image_ctx) (only parsing).
Local Notation site_check_k_mono := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.site_check_k_mono native_image_ctx) (only parsing).
Local Notation site_check_ks_mono := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.site_check_ks_mono native_image_ctx) (only parsing).
Local Notation site_check_ks_sound := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.site_check_ks_sound native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation stepU := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.stepU native_image_ctx) (only parsing).
Local Notation sv_denot_agree := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1y.sv_denot_agree native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation wr_checkb_mono := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.wr_checkb_mono native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok native_image_ctx) (only parsing).
(* DrvWSound: soundness of DrvWDefs.driveW_ok: DrvVSound's proof, with the goto by Inv2_gotoW (the regions put in
   the target's order: Inv2_reord, DrvCoal.mem_ok_perm; the covers by DrvWLin.ss_covers3W_sound).  DrvVSound's header:
   soundness of DrvVDefs.driveV_ok, DrvUSound's proof with
   - pm / realloc(NULL) sizes by rngV (DrvVLin.rngV_sound), memset / memcpy by DrvVSite.MSV_site / MCV_site;
   - the scan's head check scan_preV: S0 with the extra extent facts (add_lf_ok, scan_fx_ok) before bcovers_sound;
   - the loop: a back edge lowers the rank by at least d or to 0 (meas_decD_sound); the loop case's induction is on
     r with rank <= r * d, so a loop of rank bound mb runs at most ceil(mb / d) + 1 bodies (certV_allocs);
   - the run's stop predicate stopV (any stop predicate is sound: run_stopsU_sound). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound DrvPost DrvPostS DrvCoal DrvMR.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2PmSite Drv2Defs Drv2Sound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaRes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require ReaTop.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YN2b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvRDefs DrvRSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Mset0 Mset1 RnBig0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import RnBig1.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlBig4 AlBig7 Drv5Defs Drv5Lem Drv5Site Drv5Sound DrvLSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN3v YL0c YL0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov LoopX JoinCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import JoinSound DrvLDefs DrvLSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtD0 DrvSFr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvSDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require JoinDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LinFM LinCov LinExit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import LinDrv.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv6Defs Drv6S0 Drv6S1 Drv6S2 Drv6S3 Drv6SDefs Drv6S4.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require EngY LinStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs DrvWDefs DrvWLin DrvWSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require DrvCoal.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

(* ---------- the run over sym_stepY / sym_stepL ---------- *)
Section r. Context {fx : FPState}.
Lemma stepU_sound : forall lin E ss ss' ms, st_okF zsegs E ss ms -> stepU lin ss = SRun ss' ->
  exists ms', RiscvSemantics.step zsegs ms = MachineOk ms' /\ st_okF zsegs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros [|] E ss ss' ms HS H; unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.stepU in H.
- exact (LinStep.sym_stepL_sound zsegs ztbl ztbl_ok E ss ss' ms HS H).
- exact (EngY.sym_stepY_sound zsegs ztbl ztbl_ok E ss ss' ms HS H).
Qed.
Lemma stepU_ecall : forall lin E ss ss' ms, st_okF zsegs E ss ms -> stepU lin ss = SEcall ss' ->
  exists ms', RiscvSemantics.step zsegs ms = MachineOk ms' /\ st_okF_ecall zsegs E ss' ms'
  /\ ms_mem ms' = ms_mem ms /\ skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros [|] E ss ss' ms HS H; unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.stepU in H.
- exact (LinStep.sym_stepL_ecall zsegs ztbl ztbl_ok E ss ss' ms HS H).
- exact (EngY.sym_stepY_ecall zsegs ztbl ztbl_ok E ss ss' ms HS H).
Qed.
Lemma stepU_skeleton : forall lin ss ss', stepU lin ss = SRun ss' -> skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros [|] ss ss' H; unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.stepU in H.
- exact (LinStep.sym_stepL_skeleton zsegs ztbl ss ss' H).
- exact (EngY.sym_stepY_skeleton zsegs ztbl ss ss' H).
Qed.

Theorem run_stopsU_sound : forall lin fuel stop E ss ss' st ms,
st_okF zsegs E ss ms -> run_stopsU lin fuel stop ss = (ss', st) ->
exists ms', msteps zsegs ms ms' /\
match st with
| RS_ecall => st_okF_ecall zsegs E ss' ms'
| _ => st_okF zsegs E ss' ms'
end /\ skeleton (ss_mem ss') = skeleton (ss_mem ss) /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros lin. induction fuel as [|fuel IH]; intros stop E ss ss' st ms HS H; cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.run_stopsU] in H.
- injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
- destruct (stop ss).
{ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl]. }
destruct (stepU lin ss) as [ss1|ss1|why] eqn:Hs.
+ destruct (stepU_sound lin E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hfr1).
pose proof (stepU_skeleton lin ss ss1 Hs) as Hsk1.
destruct (IH stop E ss1 ss' st ms1 HS1 H) as (ms' & Hms & HS' & Hsk & Hfr).
exists ms'. split.
{ eapply mst_step; [| exact Hstep | exact Hms]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS'|]. split; [congruence|].
eapply frame_of_trans; [symmetry; exact Hsk1 | exact Hfr1 | exact Hfr].
+ injection H as <- <-.
destruct (stepU_ecall lin E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hm & Hsk).
exists ms1. split.
{ eapply mst_step; [| exact Hstep | apply mst_refl]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS1|]. split; [exact Hsk|]. rewrite Hm. apply frame_of_refl.
+ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS| split; [reflexivity| apply frame_of_refl]].
Qed.
End r.

(* ---------- targets, ghost heap ---------- *)
Lemma tfzU_skipn : forall i ts a, In a (tfzU (skipn i ts)) -> In a (tfzU ts).
Proof.
induction i as [|i IH]; intros ts a H; [exact H|]. destruct ts as [|t ts]; [exact H|].
cbn [skipn] in H. unfold tfzU in *. cbn [flat_map]. apply in_or_app. right. exact (IH ts a H).
Qed.
Lemma tfzU_nth : forall i ts t a, nth_error ts i = Some t -> In a (tfz1U t) -> In a (tfzU (skipn i ts)).
Proof.
induction i as [|i IH]; intros ts t a Hn Ha; destruct ts as [|t' ts]; try discriminate.
- injection Hn as ->. cbn [skipn]. unfold tfzU. cbn [flat_map]. apply in_or_app. left. exact Ha.
- cbn [skipn]. exact (IH ts t a Hn Ha).
Qed.

Lemma gs_eqb_eq : forall a b, gs_eqb a b = true -> a = b.
Proof.
unfold gs_eqb. induction a as [|[n v] a IH]; intros [|[m w] b] H; cbn [all2] in H; try discriminate; [reflexivity|].
apply andb_prop in H as [H1 H2]. apply andb_prop in H1 as [Hn Hv]. cbn [fst snd] in Hn, Hv.
apply Nat.eqb_eq in Hn. apply sv_eqb_eq in Hv. subst. rewrite (IH b H2). reflexivity.
Qed.

Lemma map_fst_gbx : forall E gs, map fst (gbx E gs) = map fst gs.
Proof. intros E gs. induction gs as [|[a s] gs IH]; cbn; [reflexivity | f_equal; exact IH]. Qed.

(* the exact sizes depend only on the size terms' atoms *)
Lemma gbx_ren : forall E E' gs, (forall a, In a (gs_offs gs) -> ew E' a = ew E a) -> ed E' = ed E -> gbx E' gs = gbx E gs.
Proof.
intros E E' gs HA HD. induction gs as [|[a s] gs IH]; [reflexivity|]. cbn [gbx map fst snd].
unfold gs_offs in HA. cbn [flat_map snd] in HA.
f_equal.
- f_equal. unfold U. rewrite (sv_offs_denot E E' s); [reflexivity | | exact HD].
  intros x Hx. apply HA. apply in_or_app. left. exact Hx.
- apply IH. intros x Hx. apply HA. apply in_or_app. right. exact Hx.
Qed.

Lemma meas_bndU_sound : forall E G m mb, facts_ok E G -> meas_bndU G m mb = true -> (rank E m <= mb)%nat.
Proof.
intros E G m mb HG H. unfold meas_bndU in H. apply orb_prop in H as [H|H]; [exact (meas_bnd_sound E G m mb HG H)|].
destruct m as [v|v b]; cbn [rank].
- pose proof (lin_ub_sound E G v _ HG H) as Hu. unfold U in Hu. lia.
- pose proof (lin_lb_sound E G v _ HG H) as Hl. unfold U in Hl. lia.
Qed.

(* the scan's head check passes at a lower ghost heap, so at the exact one too *)
Lemma scan_preV_mono {fx : FPState} : forall sc ss k l x EX, le_gb l x -> scan_preV sc ss k l = Some EX -> scan_preV sc ss k x = Some EX.
Proof.
intros sc ss k l x EX Hle H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.scan_preV in *. cbv zeta in H |- *.
destruct (ext_enterF (sc_a sc) 0 ss) as [S0|]; [|discriminate].
match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
repeat rewrite andb_true_iff in Hc. destruct Hc as ((((((((Hcov & Hk) & Hnf) & Hat) & Han) & Hwr) & Hsk) & Hxn) & Hbl).
rewrite Hcov, Hk, Hnf, Hat, Han, (wr_checkb_mono l x Hle _ _ _ Hwr), Hsk, Hxn, Hbl. exact H.
Qed.

Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis PMRA : forall fx' : FPState, @pm16_realizes_all fx' rc B MR PM_ENTRY REPL.
Hypothesis TABS : forall L A m md E, MR L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN)).
Hypothesis RN : forall fx' : FPState, @realloc_null_realizes fx' rc B MR.
Variable lin : bool.
Variable thr thrc N : Z.
Variable xs : list Z.
Variable d : nat.
Variable Fin : astate -> Prop.
(* the resource invariant: any run of at most j allocations of at most N bytes meets side_okRB and ends in Fin *)
Definition RIU (j : nat) (A : astate) : Prop :=
forall evs, sizes_leRB N evs -> (nmalR evs <= j)%nat -> side_okRB A evs Fin.
Lemma RIU_mono : forall j j' A, (j' <= j)%nat -> RIU j A -> RIU j' A.
Proof. intros j j' A Hle H evs Hs Hn. apply H; [exact Hs | lia]. Qed.

Variable T : TSet.
Variable leaf_chk : nat -> list (nat * sv) -> sstate -> bool.
Hypothesis LEAFU : forall k gs ss E ms md L A, leaf_chk k gs ss = true -> Inv2 API E ss ms md L A (gbx E gs) k -> Fin A ->
  realizes zsegs (mkCfg ms md) T.

(* ---------- the targets' continuations ---------- *)
Definition tcompU (t : targetU) (fz : list nat) (g : nat) (Ef : env) : Prop :=
match t with
| TJU J kJ gsJ => forall E ms md L A, Inv2 API E J ms md L A (gbx E gsJ) kJ -> fagree fz Ef E -> RIU g A ->
    realizes zsegs (mkCfg ms md) T
| TLU P kI gsI m => forall E ms md L A, Inv2 API E P ms md L A (gbx E gsI) kI -> fagree fz Ef E ->
    (rank E m + d <= rank Ef m \/ (rank E m = 0 /\ rank E m < rank Ef m))%nat -> RIU g A -> realizes zsegs (mkCfg ms md) T
end.
Fixpoint tsemU (ts : list targetU) (bs : list nat) (Ef : env) : Prop :=
match ts, bs with
| [], _ => True
| t :: ts', g :: bs' => tcompU t (tfzU ts') g Ef /\ tsemU ts' bs' Ef
| _ :: _, [] => False
end.

Lemma tcompU_agree : forall t fz g Ef Ef', tcompU t fz g Ef -> fagree (tfz1U t ++ fz) Ef Ef' -> tcompU t fz g Ef'.
Proof.
intros [J kJ gsJ | P kI gsI m] fz g Ef Ef' H Ha0;
pose proof (fagree_sub _ fz _ _ (fun a Hin => in_or_app _ _ a (or_intror Hin)) Ha0) as Ha; cbn [tcompU] in *.
- intros E ms md L A HI Hf HR. exact (H E ms md L A HI (fagree_trans fz _ _ _ Ha Hf) HR).
- intros E ms md L A HI Hf Hr HR. apply (H E ms md L A HI (fagree_trans fz _ _ _ Ha Hf)); [|exact HR].
  rewrite <- (rank_fagree _ Ef Ef' m Ha0 (fun a Hin => in_or_app _ _ a (or_introl Hin))). exact Hr.
Qed.
Lemma tsemU_agree : forall ts bs Ef Ef', tsemU ts bs Ef -> fagree (tfzU ts) Ef Ef' -> tsemU ts bs Ef'.
Proof.
induction ts as [|t ts IH]; intros bs Ef Ef' H Ha; [exact I|]. destruct bs as [|g bs]; [destruct H|].
destruct H as [Ht Hs]. split.
- exact (tcompU_agree t _ g Ef Ef' Ht Ha).
- apply (IH bs Ef Ef' Hs). apply (fagree_sub _ _ _ _ (fun a Hin => in_or_app _ _ a (or_intror Hin)) Ha).
Qed.
Lemma tsemU_nth : forall i ts bs Ef t, tsemU ts bs Ef -> nth_error ts i = Some t ->
  tcompU t (tfzU (skipn (S i) ts)) (nth i bs 0%nat) Ef.
Proof.
induction i as [|i IH]; intros ts bs Ef t H Hn; destruct ts as [|t' ts]; try discriminate;
destruct bs as [|g bs]; try (destruct H; fail).
- injection Hn as ->. exact (proj1 H).
- exact (IH ts bs Ef t (proj2 H) Hn).
Qed.

(* a goto: the invariant moves to the target state; the renaming fixes the frozen atoms and the ghost heap *)
Lemma Inv2_gotoU : forall s J L E ms md Ly A gs k fz, gotoU_ok s J L gs fz = true ->
  Inv2 API E L ms md Ly A (gbx E gs) k ->
  Inv2 API (renv E s) J ms md Ly A (gbx (renv E s) gs) k /\ (forall n, In n fz -> ew (renv E s) n = ew E n).
Proof.
intros s J L E ms md Ly A gs k fz Hg ((HS & HSA & HMR & HW & HB & HH) & Hid).
unfold gotoU_ok in Hg. apply andb_prop in Hg as [Hc Ha].
destruct (ss_covers3L_sound zsegs _ s J L E ms Hc HS) as (HS' & Hfix & Hed).
split; [|intros n Hn; apply Hfix; rewrite !in_app_iff; tauto].
rewrite (gbx_ren E (renv E s) gs); [| intros n Hn; apply Hfix; rewrite !in_app_iff; tauto | exact Hed].
split; [| exact Hid]. split; [exact HS'|]. split.
- apply (anch_sub_sound E _ (ss_facts L) _ HSA Ha). intros n Hn. apply Hfix. rewrite !in_app_iff. tauto.
- split; [exact HMR|]. split; [exact HW|]. split; [exact HB|].
  apply (HeapInv_fix E _ Ly A _ k HH). intros n Hn. apply Hfix. rewrite map_fst_gbx in Hn. rewrite !in_app_iff. tauto.
Qed.

Lemma Inv2_reord : forall J E ss ms md L A gb k, Inv2 API E ss ms md L A gb k -> Inv2 API E (reord J ss) ms md L A gb k.
Proof.
intros J E ss ms md L A gb k ((HS & HSA & R) & Hid). split; [|exact Hid]. split; [| exact (conj HSA R)].
destruct HS as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
unfold st_okF, reord, with_mem; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts].
repeat (split; [assumption|]). split; [| exact H9].
eapply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvCoal.mem_ok_perm; [apply reord_perm | exact H8].
Qed.
Lemma Inv2_gotoW : forall s J L E ms md Ly A gs k fz, gotoW_ok s J L gs fz = true ->
  Inv2 API E L ms md Ly A (gbx E gs) k ->
  Inv2 API (renv E s) J ms md Ly A (gbx (renv E s) gs) k /\ (forall n, In n fz -> ew (renv E s) n = ew E n).
Proof.
intros s J L E ms md Ly A gs k fz Hg HI0.
pose proof (Inv2_reord J _ _ _ _ _ _ _ _ HI0) as ((HS & HSA & HMR & HW & HB & HH) & Hid).
unfold gotoW_ok in Hg. apply andb_prop in Hg as [Hc Ha].
destruct (ss_covers3W_sound zsegs _ s J (reord J L) E ms Hc HS) as (HS' & Hfix & Hed).
split; [|intros n Hn; apply Hfix; rewrite !in_app_iff; tauto].
rewrite (gbx_ren E (renv E s) gs); [| intros n Hn; apply Hfix; rewrite !in_app_iff; tauto | exact Hed].
split; [| exact Hid]. split; [exact HS'|]. split.
- apply (anch_sub_sound E _ (ss_facts L) _ HSA Ha). intros n Hn. apply Hfix. rewrite !in_app_iff. tauto.
- split; [exact HMR|]. split; [exact HW|]. split; [exact HB|].
  apply (HeapInv_fix E _ Ly A _ k HH). intros n Hn. apply Hfix. rewrite map_fst_gbx in Hn. rewrite !in_app_iff. tauto.
Qed.

Lemma node_runU : forall fuel stop E ss ms md L A gb k s1 st,
Inv2 API E ss ms md L A gb k -> wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) = true ->
anch_eqb (ss_facts ss) (ss_facts s1) = true -> run_stopsU lin fuel stop ss = (s1, st) -> st <> RS_ecall ->
(forall ms1, Inv2 API E s1 ms1 md L A gb k -> realizes zsegs (mkCfg ms1 md) T) -> realizes zsegs (mkCfg ms md) T.
Proof.
intros fuel stop E ss ms md L A gb k s1 st ((HS & HSA & HMR & HW & HB & HH) & Hid) Hwr Han Hrun Hne HK.
destruct (run_stopsU_sound lin fuel stop E ss s1 st ms HS Hrun) as (ms1 & Hms & HS1 & Hsk & Hfr).
assert (HS1' : st_okF zsegs E s1 ms1) by (destruct st; [exact HS1 | exfalso; apply Hne; reflexivity | exact HS1]).
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh & Hlz & _).
apply (rz_msteps zsegs ms ms1 md T Hh Hlz Hms). apply HK.
split; [| exact Hid]. split; [exact HS1'|]. split; [exact (anch_eqb_sound E _ _ Han HSA)|].
split; [| exact (conj HW (conj HB HH))].
destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG). destruct HS1' as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
exact (MR_RUN_ok MR LAWS AX E (ss_facts ss) gb k L A (ms_mem ms) (ms_mem ms1) md (ss_mem ss) (ss_mem s1) HH HMR HG HSA Hwr Hfr Hsk HM1).
Qed.

Lemma Inv2_coalU : forall E ss0 ms md L A gb k, Inv2 API E ss0 ms md L A gb k -> Inv2 API E (coalesce_ss ss0) ms md L A gb k.
Proof.
intros E ss0 ms md L A gb k (HI0 & Hid). split; [| exact Hid].
exact (Inv_coalesce API (fun E m rs H => mem_ok_coalesce zsegs E m rs H) E ss0 ms md L A gb k HI0).
Qed.
Lemma Inv2_factsU : forall E ss ms md L A gb k, Inv2 API E ss ms md L A gb k -> facts_ok E (ss_facts ss).
Proof. intros E ss ms md L A gb k ((HS & _) & _). destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG). exact HG. Qed.

(* ---------- the scan as one step (LinDrv.scan_step8, the head check at a lower ghost heap) ---------- *)
Lemma scan_stepU : forall sc ss k gbl gb EX E ms md Ly A, le_gb gbl gb -> scan_preV sc ss k gbl = Some EX ->
  Inv2 API E ss ms md Ly A gb k ->
  exists Lx ms' E', In Lx EX /\ msteps zsegs ms ms' /\ env_agree k E E' /\
   (forall L', scan_exit sc ss Lx = Some L' -> exit_ok ss L' = true -> forall k', (k <= k')%nat ->
      Inv2 API E' (exit_stateU L') ms' md Ly A gb k').
Proof.
intros sc ss k gbl gb EX E ms md Ly A Hle H0 ((HS & HSA & HMR & HW & HB & HH) & Hid).
pose proof (scan_preV_mono sc ss k gbl gb EX Hle H0) as H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.scan_preV in H.
destruct (ext_enterF (sc_a sc) 0 ss) as [S0|] eqn:He; [|discriminate].
set (P := sc_inv sc) in *. set (np := sc_np sc) in *. set (ps := seq 0 np) in *.
set (RW := mk_ren ps (bss P) (bss S0)) in *.
match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
repeat rewrite andb_true_iff in Hc. destruct Hc as ((((((((Hcov & Hk) & Hnf) & Hat) & Han) & Hwr) & Hsk) & Hxn) & Hbl).
apply Nat.leb_le in Hk, Hnf. apply skl_eqb_eq in Hsk.
assert (Hxs : xs_rs (bxx P) = []) by (unfold xs_nil in Hxn; destruct (xs_rs (bxx P)); [reflexivity | discriminate]).
pose proof (ext_enterF_ok zsegs E ss ms (sc_a sc) 0 S0 HS He) as HB0.
pose proof HB0 as ((HS0 & _) & _). pose proof HS0 as (_ & _ & _ & _ & _ & _ & _ & _ & HG0).
pose proof (add_lf_ok zsegs E S0 ms _ HB0 (scan_fx_ok E RW P S0 HG0)) as HB0'.
destruct (bcovers_sound zsegs ps RW P _ E ms Hcov HB0') as (HI & Hp1 & He1).
destruct (loop_sound_bf zsegs ztbl ztbl_ok (sc_ls sc) EX np H eq_refl Hxs Hbl Hnf (renv E RW) ms HI)
  as (Lx & ms' & E' & HL & Hm & HSx & HA & Fr & _).
assert (HA1 : env_agree np E (renv E RW)).
{ split; [|exact He1]. intros n Hn. apply Hp1. unfold ps. apply in_seq. lia. }
pose proof (env_agree_trans _ _ _ _ HA1 HA) as HAE.
assert (HAk : env_agree k E E') by (destruct HAE as [Q1 Q2]; split; [intros n Hn; apply Q1; lia | exact Q2]).
exists Lx, ms', E'. split; [exact HL|]. split; [exact Hm|]. split; [exact HAk|].
intros L' Hex Hok k' Hkk. unfold exit_ok in Hok. apply andb_prop in Hok as [Hanx Hskx]. apply skl_eqb_eq in Hskx.
pose proof (ext_exit_okF zsegs E' Lx ms' _ (sc_a sc) L' HSx Hex) as HSL0.
pose proof (ext_exit_ok zsegs E' Lx ms' _ (sc_a sc) L' HSx Hex) as ((_ & (HF & _)) & _).
pose proof (st_okF_push zsegs E' (bss L') ms' _ HSL0
  (xconds_ok E' _ _ (st_okF_facts zsegs E' _ ms' HSL0) HF)) as HSL.
pose proof (st_okF_agree zsegs np E E' ss ms HS HAE Hat) as HS'.
pose proof (stack_anch_agree np E E' _ HAE Han HSA) as HSA'.
pose proof (HeapInv_agree k k E E' Ly A gb HAk HH (le_n _)) as HH'.
assert (Fr' : frame_of E' (ss_mem ss) (ms_mem ms) (ms_mem ms')).
{ intros x Hx. apply Fr. intros Hw. apply Hx.
  assert (HbS : bases_lt np (ss_mem (bss S0)) = true) by exact (bases_lt_skel np _ _ (eq_sym Hsk) Hbl).
  apply (enter_wr (sc_a sc) 0 ss S0 E' _ He).
  exact (wr_back np E' (renv E RW) (ss_mem (bss S0)) (ss_mem (bss P)) _ HbS (ea_sym _ _ _ HA) Hsk Hw). }
pose proof HS' as (_ & _ & _ & _ & _ & _ & _ & _ & HG').
pose proof HSL as (_ & _ & _ & _ & _ & _ & _ & HM' & _).
split; [|exact Hid]. split; [exact HSL|]. split; [exact (anch_eqb_sound E' _ _ Hanx HSA')|].
split; [exact (MR_RUN_ok MR LAWS AX E' (ss_facts ss) gb k Ly A (ms_mem ms) (ms_mem ms') md (ss_mem ss) (ss_mem (bss L'))
  HH' HMR HG' HSA' Hwr Fr' Hskx HM')|].
split; [exact HW|]. split; [exact HB|]. exact (HeapInv_agree k k' E E' Ly A gb HAk HH Hkk).
Qed.

Lemma gs_lt_gbx : forall k E gs, gs_lt k gs = true -> forall a z, In (a, z) (gbx E gs) -> (a < k)%nat.
Proof.
intros k E gs H a z Hin. unfold gbx in Hin. apply in_map_iff in Hin as ([a' s'] & Heq & Hin). cbn [fst snd] in Heq.
injection Heq as <- _. unfold gs_lt in H. rewrite forallb_forall in H. apply Nat.ltb_lt. exact (H _ Hin).
Qed.
Lemma Inv2_k : forall E ss ms md L A gb k k', Inv2 API E ss ms md L A gb k -> (forall a z, In (a, z) gb -> (a < k')%nat) ->
  Inv2 API E ss ms md L A gb k'.
Proof.
intros E ss ms md L A gb k k' ((HS & HSA & HMR & HW & HB & (H1 & H2 & H3)) & Hid) Hk.
refine (conj (conj HS (conj HSA (conj HMR (conj HW (conj HB (conj _ (conj H2 H3))))))) Hid).
intros a z Hin. destruct (H1 a z Hin) as (_ & R). split; [exact (Hk a z Hin) | exact R].
Qed.

(* ---------- the soundness ---------- *)
Theorem driveW_sound : forall c ts bs Ef ss0 k gs E ms md L A j,
driveW_ok lin leaf_chk thr thrc N xs d ts c ss0 k gs = true -> Inv2 API E ss0 ms md L A (gbx E gs) k ->
fagree (tfzU ts) Ef E -> fz_lt (tfzU ts) k = true ->
(certV_allocs d bs c <= j)%nat -> RIU j A -> tsemU ts bs Ef ->
realizes zsegs (mkCfg ms md) T.
Proof.
induction c as [| t f IHt IHf | cs IHs | c' IH | c' IH | cs IHr | c' IHm | c' IHc | z nz IHz IHnz | c' IH0
  | J kJ gsJ sub rest IHsub IHrest | m mb body IHb | i s | sc cs IHcs] using certU_ind';
intros ts bs Ef ss0 k gs E ms md L A j Hd HI0 Hfa Hfl Hm HR HT.
(* the join: rest once from J, then sub with J as the innermost target *)
11:{ cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.driveW_ok certV_allocs] in Hd, Hm. apply andb_prop in Hd as [Hd Hs]. apply andb_prop in Hd as [Hkj Hr].
  apply (IHsub (TJU J kJ gsJ :: ts) (certV_allocs d bs rest :: bs) Ef ss0 k gs E ms md L A j Hs HI0 Hfa Hfl Hm HR).
  split; [| exact HT]. cbn [tcompU]. intros E' ms' md' L' A' HI' Hfa' HR'.
  exact (IHrest ts bs Ef J kJ gsJ E' ms' md' L' A' (certV_allocs d bs rest) Hr HI' Hfa' Hkj (le_n _) HR' HT). }
(* the loop: induction on a bound r * d of the head's rank *)
11:{ cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.driveW_ok certV_allocs] in Hd, Hm.
  revert Hd. destruct (run_stopsU lin 1 (fun _ => false) (coalesce_ss ss0)) as [s1 st] eqn:Hrun. intros Hd.
  apply andb_prop in Hd as [Hd Hb]. apply andb_prop in Hd as [Hd Han]. apply andb_prop in Hd as [Hd Hwr0].
  apply andb_prop in Hd as [Hd Hml]. apply andb_prop in Hd as [Hd0 Hmb]. apply Nat.ltb_lt in Hd0.
  destruct st as [| |why]; [| discriminate Hb | discriminate Hb].
  set (f := fun x => certV_allocs d (x :: bs) body) in *.
  assert (Hfl' : fz_lt (tfzU (TLU ss0 k gs m :: ts)) k = true) by exact (fz_lt_app _ _ k Hml Hfl).
  assert (CL : forall r E1 ms1 md1 L1 A1, Inv2 API E1 ss0 ms1 md1 L1 A1 (gbx E1 gs) k -> fagree (tfzU ts) Ef E1 ->
    (rank E1 m <= r * d)%nat -> RIU (Nat.iter (S r) f 0%nat) A1 -> realizes zsegs (mkCfg ms1 md1) T).
  { induction r as [|r IHr]; intros E1 ms1 md1 L1 A1 HI1 Hfa1 Hr1 HR1;
    pose proof (Inv2_coalU E1 ss0 ms1 md1 L1 A1 _ k HI1) as HI1c;
    pose proof (wr_checkb_mono _ _ (gbL_le E1 _ gs (Inv2_factsU _ _ _ _ _ _ _ _ HI1c)) _ _ _ Hwr0) as Hwr;
    apply (node_runU 1 (fun _ => false) E1 _ ms1 md1 L1 A1 _ k s1 RS_running HI1c Hwr Han Hrun ltac:(discriminate));
    intros ms2 HI2.
    - apply (IHb (TLU ss0 k gs m :: ts) (0%nat :: bs) E1 s1 k gs E1 ms2 md1 L1 A1 _ Hb HI2 (fagree_refl _ _) Hfl'
        (le_n _) HR1).
      split; [| exact (tsemU_agree ts bs Ef E1 HT Hfa1)].
      cbn [tcompU]. intros E' ms' md' L' A' _ _ Hrk _. cbn in Hr1. lia.
    - apply (IHb (TLU ss0 k gs m :: ts) (Nat.iter (S r) f 0%nat :: bs) E1 s1 k gs E1 ms2 md1 L1 A1 _ Hb HI2
        (fagree_refl _ _) Hfl' (le_n _) HR1).
      split; [| exact (tsemU_agree ts bs Ef E1 HT Hfa1)].
      cbn [tcompU]. intros E' ms' md' L' A' HI' Hfa' Hrk HR'.
      apply (IHr E' ms' md' L' A' HI' (fagree_trans _ _ E1 _ Hfa1 Hfa')); [|exact HR'].
      rewrite Nat.mul_succ_l in Hr1. destruct Hrk as [Hrk|[Hrk _]]; [lia|]. rewrite Hrk. apply Nat.le_0_l. }
  apply (CL ((mb + d - 1) / d)%nat E ms md L A HI0 Hfa).
  - pose proof (meas_bndU_sound E _ m mb (Inv2_factsU _ _ _ _ _ _ _ _ HI0) Hmb) as Hb'.
    pose proof (Nat.div_mod (mb + d - 1)%nat d ltac:(lia)) as Hdm. pose proof (Nat.mod_upper_bound (mb + d - 1)%nat d ltac:(lia)) as Hmu.
    rewrite Nat.mul_comm. lia.
  - exact (RIU_mono j _ A Hm HR). }
all: cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.driveW_ok certV_allocs] in Hd, Hm;
pose proof (Inv2_coalU E ss0 ms md L A _ k HI0) as HI;
revert Hd; destruct (run_stopsU lin FUEL (stopV thr thrc xs ts) (coalesce_ss ss0)) as [s1 st] eqn:Hrun; intros Hd;
apply andb_prop in Hd as [Hd Hc]; apply andb_prop in Hd as [Hd Hga]; apply andb_prop in Hd as [Hwr0 Han];
pose proof (wr_checkb_mono _ _ (gbL_le E _ gs (Inv2_factsU _ _ _ _ _ _ _ _ HI)) _ _ _ Hwr0) as Hwr;
(destruct st as [| |why]; [| cbv beta iota in Hc; discriminate Hc | destruct why]); try (cbv beta iota in Hc; discriminate Hc).
- (* leaf *)
apply (node_runU _ _ E _ ms md L A _ k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. apply (LEAFU k gs s1 E ms1 md L A Hc HI1).
exact (HR [] (sizes_leRB_nil N) ltac:(cbn; lia)).
- (* branch *)
apply andb_prop in Hc as [Ht Hf].
apply (node_runU _ _ E _ ms md L A _ k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid). pose proof HI1 as (HS1 & _).
apply (st_okF_branch zsegs E s1 ms1 _ c a b HS1); intros _ HSc.
+ apply (IHt ts bs Ef _ k gs E ms1 md L A j Ht (conj (Inv_add_cond API E s1 ms1 md L A _ k _ HI1 HSc) Hid) Hfa Hfl);
    [lia | exact HR | exact HT].
+ apply (IHf ts bs Ef _ k gs E ms1 md L A j Hf (conj (Inv_add_cond API E s1 ms1 md L A _ k _ HI1 HSc) Hid) Hfa Hfl);
    [lia | exact HR | exact HT].
- (* posix_memalign(n), n a term *)
destruct (pmV_hints N s1 k) as [[[pi v] hi]|] eqn:Hpi; [|discriminate Hc].
apply andb_prop in Hc as [Hpc Hs].
destruct j as [|j]; [lia|].
apply (node_runU _ _ E _ ms md L A _ k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid).
pose proof (Inv2_factsU _ _ _ _ _ _ _ _ HI1) as HG.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.pmV_hints in Hpi.
destruct (rngV N (ss_facts s1) (sr_get (ss_regs s1) 12)) as [[lo hi']|] eqn:Hr; [|discriminate].
destruct (pm_hints (set_reg s1 12%bv (SLit lo)) k) as [pi'|] eqn:Hpm; [|discriminate].
injection Hpi as -> <- ->.
destruct (pm_hints_spec _ k pi Hpm) as (H12 & Hst0 & Hst2).
destruct (pm_hints_tabs _ k pi Hpm) as (_ & Ht2).
unfold set_reg in H12. cbn [ss_regs sr_sets] in H12. rewrite sr_get_set_same in H12 by reflexivity.
injection H12 as Hlo.
pose proof Hpc as Hpc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_check in Hpc'. repeat rewrite andb_true_iff in Hpc'.
destruct Hpc' as ((((((((Hck & Hat) & Hn0) & Hhi) & HN) & Hz) & Hfr) & HK) & Hsep).
apply Z.ltb_lt in Hn0. apply Z.ltb_lt in Hhi. apply Z.leb_le in HN.
set (v := sr_get (ss_regs s1) 12) in *.
pose proof (rngV_sound E N _ v _ _ HG Hr) as Hv.
set (n := U E v) in *.
pose proof (gbL_le E _ gs HG) as Hle.
pose proof (site_check_ks_mono _ _ Hle _ _ _ _ _ _ _ _ _ Hck) as Hck'.
pose proof (block_sep_check_mono _ _ Hle _ _ Hsep) as Hsep'.
assert (HRm : side_okRB A [RMalloc n] Fin)
  by (apply HR; [apply sizes_leRB_mal; [lia | apply sizes_leRB_nil] | cbn; lia]).
destruct HRm as (Hok & _ & _ & _ & _ & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
assert (Hva : sv_atoms_lt k v = true).
{ destruct (site_check_ks_sound B _ _ _ _ _ _ _ _ _ _ Hck) as (Hck0 & _).
  destruct (site_check_k_sound B PM_STACK _ _ _ _ _ _ _ _ Hck0) as (_ & _ & _ & _ & _ & _ & _ & Hat0 & _).
  unfold ss_atoms_lt in Hat0. repeat rewrite andb_true_iff in Hat0. destruct Hat0 as (((Hrg & _) & _) & _).
  exact (sr_get_atoms k _ 12%bv Hrg). }
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig7.pm_site04_all native_image_ctx) (fp_of ms1) rc B MR LAWS AX PM_ENTRY REPL (PMRA (fp_of ms1)) E s1 ms1 md L A n (pi_sp pi)
  (pi_slot pi) DKEEP (gbx E gs) k (pi_l0 pi) (pi_l1 pi) (pi_rs0 pi) (pi_rs2 pi) (pi_ra pi) T HL1 HSA1 Hck' Hst0 Hst2 Hat
  HMR1 HW HB).
+ intros Hf. rewrite Hid in Hf. discriminate.
+ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 12%bv). unfold n, U. symmetry. apply lit_of_unsigned.
+ lia.
+ intros i Hi. destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & HM & _).
  pose proof (zero_check_sound src0segs E (ms_mem ms1) (ss_mem s1) (SLit REPL) 4 HM Hz i ltac:(lia)) as Hb.
  cbn [sv_denot] in Hb. rewrite u64_id in Hb by (unfold REPL; lia). exact Hb.
+ intros kb sz Hin. destruct HH as (HH1 & _). destruct (HH1 kb sz Hin) as (_ & _ & p & Hp & Ha). exists p. auto.
+ exact Hok.
+ intros q A' L' ms' md' g tr HS' HSA' HMR' HW' HB' _ Hpath Hkeep _ _ Ha0 Hnz Hsplit _.
  assert (Hqin : In (q, n) (user_blocks A'))
    by (destruct Hsplit as (b1 & b2 & Hb1 & _); rewrite Hb1; apply in_or_app; right; left; reflexivity).
  set (E2 := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.pm_env E k (ms_regs ms') g (ptr_addr L' q)).
  assert (HA2 : env_agree k E E2) by apply pm_env_agree.
  pose proof (PM6_SOME_ok API AX TABS E s1 ms1 md L A (gbx E gs) k pi n q A' L' ms' md' g (proj1 HI1) Ht2 Hfr Hsep' ltac:(lia)
    HS' HSA' HMR' HW' HB' Hkeep Ha0 Hnz Hsplit) as HP.
  apply (Inv_shrink API _ _ _ _ (pi_n pi) _ _ _ _ _ _ _ _) in HP; [| lia | reflexivity].
  eapply (IHs ts bs Ef _ _ (((k + 17)%nat, v) :: gs) E2 ms' md' L' A' j Hs).
  * split; [| exact (init_done_of_block A' _ HW' Hqin)].
    replace (gbx E2 (((k + 17)%nat, v) :: gs)) with (((k + 17)%nat, n) :: gbx E gs).
    { exact HP. }
    cbn [gbx map fst snd]. f_equal.
    -- f_equal. unfold n, U. rewrite (sv_denot_agree k E E2 v HA2 Hva). reflexivity.
    -- symmetry. exact (gbx_agree k E E2 gs HA2 Hga).
  * exact (fagree_step _ Ef E _ k Hfa Hfl HA2).
  * apply (fz_lt_mono _ k _ Hfl). lia.
  * lia.
  * intros evs Hse Hne.
    destruct (HR (RMalloc n :: evs) (sizes_leRB_mal N n evs ltac:(lia) Hse) ltac:(cbn; lia)) as (_ & _ & _ & _ & _ & Hnext).
    exact (Hnext tr (Some q) A' (cpath04_cpath _ _ _ Hpath) HW').
  * exact HT.
- (* free(p) *)
destruct (free_hints s1 k) as [fi|] eqn:Hfi; [|discriminate Hc].
apply andb_prop in Hc as [Hfc0 Hc].
apply (node_runU _ _ E _ ms md L A _ k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid).
pose proof (Inv2_factsU _ _ _ _ _ _ _ _ HI1) as HG.
pose proof (free_check_mono _ _ s1 fi k (gbL_le E _ gs HG) Hfc0) as Hfc.
set (gb := gbx E gs) in *.
destruct (free_hints_spec s1 k fi Hfi) as (Hfold & Hst2).
pose proof Hfc as Hfc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check in Hfc'.
apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hbs Hck].
destruct (blk_size gb (fi_kb fi)) as [n|] eqn:Hbsz; [|discriminate Hbs].
destruct HH as (HH1 & HND & HDA).
destruct (HH1 (fi_kb fi) n (blk_size_In _ _ _ Hbsz)) as (_ & _ & p & Hp & Hpa).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.free_site_hw native_image_ctx) (fp_of ms1) rc B API AX E s1 ms1 md L A p n (fi_sp fi) DKEEP (drop_gb (fi_kb fi) gb) k (fi_l1 fi)
  (fi_rs2 fi) (fi_ra fi) T HL1 HSA1 Hck Hst2 HMR1 HW HB Hid Hp).
+ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Hfold, denot_off0, Hpa. symmetry. apply lit_of_unsigned.
+ intros kb' sz Hin. unfold drop_gb in Hin. apply filter_In in Hin as [Hin Hne]. cbn [fst] in Hne.
  apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
  destruct (HH1 kb' sz Hin) as (_ & _ & q & Hq & Hqa). exists q. split; [exact Hq|]. split; [exact Hqa|].
  intros ->. apply (HDA kb' sz (fi_kb fi) n Hin (blk_size_In _ _ _ Hbsz) Hne). rewrite <- Hqa, <- Hpa. reflexivity.
+ intros A' L' ms' md' g tr HS' HSA' HMR' HW' HB' _ Hpath Hsplit Hkeep _ _.
  eapply (IH ts bs Ef _ _ _ (post_env E k (ms_regs ms') g) ms' md' L' A' j Hc).
  * split; [|exact (free_keeps_init_done (Some p) A tr tt A' Hid (cpath_yields _ _ _ Hpath))].
    rewrite gbx_drop, (gbx_agree k E _ gs (post_env_agree E k _ g) Hga). fold gb.
    exact (FREE_POST_ok API TABS E s1 ms1 md L A gb k fi p n A' L' ms' md' g (proj1 HI1) Hfi Hfc Hbsz Hp Hpa HS' HSA' HMR' HW' HB' Hsplit Hkeep).
  * exact (fagree_step _ Ef E _ k Hfa Hfl (post_env_agree E k _ _)).
  * apply (fz_lt_mono _ k _ Hfl). lia.
  * lia.
  * intros evs Hse Hne.
    destruct (HR (RFree p :: evs) (sizes_leRB_free N p evs Hse) ltac:(cbn; lia) n Hp) as (_ & _ & _ & _ & Hnext).
    exact (Hnext tr tt A' Hpath HW').
  * exact HT.
- (* free(NULL) *)
apply andb_prop in Hc as [Hfn Hc].
apply (node_runU _ _ E _ ms md L A _ k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid). pose proof HI1 as (HS1 & HSA1 & HMR1 & HW & HB & HH).
pose proof Hfn as Hfn'. unfold fnull_check in Hfn'.
destruct (lit_of (sr_get (ss_regs s1) 1)) as [ra|] eqn:Hra; [|rewrite andb_false_r in Hfn'; discriminate].
assert (Hra' : sr_get (ss_regs s1) 1 = SLit ra) by (destruct (sr_get (ss_regs s1) 1); try discriminate; injection Hra as ->; reflexivity).
apply andb_prop in Hfn' as [Hfn' Hj]. apply andb_prop in Hj as [Hj Hra2]. apply andb_prop in Hj as [Hj Hra1].
apply andb_prop in Hfn' as [Hfn' Hrv]. apply andb_prop in Hfn' as [Hpc Ha0].
apply Z.eqb_eq in Hpc. apply sv_eqb_eq in Ha0.
destruct (mr_model B MR LAWS _ _ _ _ HMR1) as (Hh & Hlz & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 0).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv).
  destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Ha0. reflexivity. }
assert (G1 : getr (ms_regs ms1) 1%bv = Z_to_bv 64 ra).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 1%bv). change (sr_get (ss_regs s1) 1%bv) with (sr_get (ss_regs s1) 1).
  rewrite Hra'. reflexivity. }
assert (Gr : Hoare.ret_ok (Z_to_bv 64 ra)) by (unfold Hoare.ret_ok; apply bv_eqb_eq; exact Hj).
apply (SR_realizes zsegs _ _ _ (@jfree_null (fp_of ms1) B (@aa_free_null _ _ API (fp_of ms1)) E s1 ms1 md (Z_to_bv 64 ra) HL1
  ltac:(rewrite Hpc; reflexivity) ltac:(destruct (ss_resv s1); [discriminate | reflexivity]) Hh Hlz G10 G1 Gr)).
intros cc ->. apply (IH ts bs Ef _ k gs E _ md L A j Hc (conj (FNULL_ok API E s1 ms1 md L A _ k ra HI1 Hfn Hra') Hid)
  Hfa Hfl Hm HR HT).
- (* realloc(NULL, n), n a term *)
destruct (rnV_hints N s1 k) as [[[ri v] hi]|] eqn:Hri; [|discriminate Hc].
apply andb_prop in Hc as [Hrc Hs].
destruct j as [|j]; [lia|].
apply (node_runU _ _ E _ ms md L A _ k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid).
pose proof (Inv2_factsU _ _ _ _ _ _ _ _ HI1) as HG.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rnV_hints in Hri.
destruct (rngV N (ss_facts s1) (sr_get (ss_regs s1) 11)) as [[lo hi']|] eqn:Hr; [|discriminate].
destruct (rn_hints (set_reg s1 11%bv (SLit lo)) k) as [ri'|] eqn:Hrn; [|discriminate].
injection Hri as -> <- ->.
destruct (rn_hints_spec _ k ri Hrn) as (Hf0 & H11 & Hst2 & Ht2).
rewrite sr_get_set_reg_other in Hf0 by discriminate. cbn [ss_facts set_reg] in Hf0.
unfold set_reg in H11. cbn [ss_regs sr_sets] in H11. rewrite sr_get_set_same in H11 by reflexivity.
injection H11 as Hlo.
pose proof Hrc as Hrc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_check in Hrc'. repeat rewrite andb_true_iff in Hrc'.
destruct Hrc' as ((((((Hck & Hn0) & Hhi) & HN) & Hfr) & HK) & Hsep).
apply Z.ltb_lt in Hn0. apply Z.ltb_lt in Hhi. apply Z.leb_le in HN.
set (v := sr_get (ss_regs s1) 11) in *.
pose proof (rngV_sound E N _ v _ _ HG Hr) as Hv.
set (n := U E v) in *.
pose proof (gbL_le E _ gs HG) as Hle.
pose proof (site_check_k_mono _ _ Hle _ _ _ _ _ _ _ _ Hck) as Hck'.
pose proof (block_sep_check_mono _ _ Hle _ _ Hsep) as Hsep'.
assert (HRm : side_okRB A [AReallocNull n] Fin)
  by (apply HR; [apply sizes_leRB_rnull; [lia | apply sizes_leRB_nil] | cbn; lia]).
destruct HRm as (Hok & _ & _ & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
assert (Hva : sv_atoms_lt k v = true).
{ destruct (site_check_k_sound B REALLOC_STACK _ _ _ _ _ _ _ _ Hck) as (_ & _ & _ & _ & _ & _ & _ & Hat0 & _).
  unfold ss_atoms_lt in Hat0. repeat rewrite andb_true_iff in Hat0. destruct Hat0 as (((Hrg & _) & _) & _).
  exact (sr_get_atoms k _ 11%bv Hrg). }
assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 0).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Hf0. reflexivity. }
assert (G11 : getr (ms_regs ms1) 11%bv = Z_to_bv 64 n).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 11%bv). unfold n, U. symmetry. apply lit_of_unsigned. }
apply (@realloc_null_site04_big (fp_of ms1) rc B MR LAWS AX REA_PC eq_refl (RN (fp_of ms1)) E s1 ms1 md L A n
  (ri_sp ri) DKEEP (gbx E gs) k (ri_l1 ri) (ri_rs2 ri) (ri_ra ri) T HL1 HSA1 Hck' Hst2 HMR1 HW HB
  ltac:(intros Hf; rewrite Hid in Hf; discriminate) G10 G11 ltac:(lia)).
+ intros kb sz Hin. destruct HH as (HH1 & _). destruct (HH1 kb sz Hin) as (_ & _ & p & Hp & Ha). exists p. auto.
+ exact Hok.
+ intros q A' L' ms' md' g tr HS' HSA' HMR' HW' HB' _ Hpath Hkeep _ _ Ha0 Hnz Hsplit.
  assert (Hqin : In (q, n) (user_blocks A'))
    by (destruct Hsplit as (b1 & b2 & Hb1 & _); rewrite Hb1; apply in_or_app; right; left; reflexivity).
  set (E2 := post_env E k (ms_regs ms') g).
  assert (HA2 : env_agree k E E2) by apply post_env_agree.
  pose proof (REA6_ok API AX TABS E s1 ms1 md L A (gbx E gs) k ri n q A' L' ms' md' g (proj1 HI1) Ht2 Hfr Hsep' ltac:(lia)
    HS' HSA' HMR' HW' HB' Hkeep Ha0 Hsplit) as HP.
  apply (Inv_shrink API _ _ _ _ (ri_n ri) _ _ _ _ _ _ _ _) in HP; [| lia | reflexivity].
  eapply (IHr ts bs Ef _ _ (((k + 4)%nat, v) :: gs) E2 ms' md' L' A' j Hs).
  * split; [| exact (init_done_of_block A' _ HW' Hqin)].
    replace (gbx E2 (((k + 4)%nat, v) :: gs)) with (((k + 4)%nat, n) :: gbx E gs).
    { exact HP. }
    cbn [gbx map fst snd]. f_equal.
    -- f_equal. unfold n, U. rewrite (sv_denot_agree k E E2 v HA2 Hva). reflexivity.
    -- symmetry. exact (gbx_agree k E E2 gs HA2 Hga).
  * exact (fagree_step _ Ef E _ k Hfa Hfl HA2).
  * apply (fz_lt_mono _ k _ Hfl). lia.
  * lia.
  * intros evs Hse Hne.
    destruct (HR (AReallocNull n :: evs) (sizes_leRB_rnull N n evs ltac:(lia) Hse) ltac:(cbn; lia))
      as (_ & _ & _ & Hnext).
    exact (Hnext tr (Some q) A' (cpath04_cpath _ _ _ Hpath) HW').
  * exact HT.
- (* memset *)
destruct (msV_hints N s1 gs) as [mm|] eqn:Hmi; [|discriminate Hc].
apply andb_prop in Hc as [Hmc Hs].
apply (node_runU _ _ E _ ms md L A _ k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid).
apply (MSV_site API AX N E s1 ms1 md L A gs k mm T HI1 Hmi Hmc).
intros E' ms' HA HI'. rewrite <- (gbx_agree k E E' gs HA Hga) in HI'.
exact (IHm ts bs Ef _ (k + KSTEP)%nat gs E' ms' md L A j Hs (conj HI' Hid)
  (fagree_step _ Ef E E' k Hfa Hfl HA) (fz_lt_mono _ k _ Hfl (Nat.le_add_r k KSTEP)) Hm HR HT).
- (* memcpy *)
destruct (mcV_hints N s1 gs) as [mm|] eqn:Hci; [|discriminate Hc].
apply andb_prop in Hc as [Hcc Hs].
apply (node_runU _ _ E _ ms md L A _ k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid).
apply (MCV_site API AX N E s1 ms1 md L A gs k mm T HI1 Hci Hcc).
intros E' ms' HA HI'. rewrite <- (gbx_agree k E E' gs HA Hga) in HI'.
exact (IHc ts bs Ef _ (k + KSTEP)%nat gs E' ms' md L A j Hs (conj HI' Hid)
  (fagree_step _ Ef E E' k Hfa Hfl HA) (fz_lt_mono _ k _ Hfl (Nat.le_add_r k KSTEP)) Hm HR HT).
- (* split on a2 = 0 *)
apply andb_prop in Hc as [Hz Hnz].
apply (node_runU _ _ E _ ms md L A _ k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid). pose proof HI1 as (HS1 & _).
apply (st_okF_branch zsegs E s1 ms1 _ BC_EQ (sr_get (ss_regs s1) 12) (SLit 0) HS1); intros _ HSc.
+ apply (IHz ts bs Ef _ k gs E ms1 md L A j Hz (conj (Inv_add_cond API E s1 ms1 md L A _ k _ HI1 HSc) Hid) Hfa Hfl);
    [lia | exact HR | exact HT].
+ apply (IHnz ts bs Ef _ k gs E ms1 md L A j Hnz (conj (Inv_add_cond API E s1 ms1 md L A _ k _ HI1 HSc) Hid) Hfa Hfl);
    [lia | exact HR | exact HT].
- (* memcpy of 0 bytes *)
destruct (lit_of (sr_get (ss_regs s1) 1)) as [ra|] eqn:Hra; [|discriminate Hc].
repeat rewrite andb_true_iff in Hc. destruct Hc as (((Hm0 & Hz) & Hfr) & Hs).
apply (node_runU _ _ E _ ms md L A _ k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid).
apply (MC0_site API E s1 ms1 md L A _ k ra T HI1 Hm0 Hz Hfr).
intros E' ms' HA HI'. rewrite <- (gbx_agree k E E' gs HA Hga) in HI'.
exact (IH0 ts bs Ef _ (k + KSTEP)%nat gs E' ms' md L A j Hs (conj HI' Hid)
  (fagree_step _ Ef E E' k Hfa Hfl HA) (fz_lt_mono _ k _ Hfl (Nat.le_add_r k KSTEP)) Hm HR HT).
- (* goto: the i-th target covers the state *)
unfold goto_chkW in Hc. destruct (nth_error ts i) as [tg|] eqn:Hnth; [|discriminate Hc].
pose proof (tsemU_nth i ts bs Ef tg HT Hnth) as Hcomp.
apply (node_runU _ _ E _ ms md L A _ k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof (Inv2_factsU _ _ _ _ _ _ _ _ HI1) as HG.
assert (HRg : RIU (nth i bs 0%nat) A) by exact (RIU_mono j _ A Hm HR).
destruct tg as [J kJ gsJ | P kI gsI mm]; cbn [tcompU] in Hcomp.
+ apply andb_prop in Hc as [Hc Hg]. apply andb_prop in Hc as [Hk Hgs].
  apply gs_eqb_eq in Hgs. subst gsJ.
  destruct (Inv2_gotoW s J s1 E ms1 md L A gs k _ Hg HI1) as (HI' & Hfix).
  apply (Hcomp _ ms1 md L A (Inv2_k _ _ _ _ _ _ _ k kJ HI' (gs_lt_gbx kJ _ gs Hk))); [| exact HRg].
  exact (fagree_ren _ Ef E s (fagree_sub _ _ _ _ (tfzU_skipn (S i) ts) Hfa) Hfix).
+ apply andb_prop in Hc as [Hc Hmd]. apply andb_prop in Hc as [Hc Hg]. apply andb_prop in Hc as [Hk Hgs].
  apply gs_eqb_eq in Hgs. subst gsI.
  destruct (Inv2_gotoW s P s1 E ms1 md L A gs k _ Hg HI1) as (HI' & Hfix).
  apply (Hcomp _ ms1 md L A (Inv2_k _ _ _ _ _ _ _ k kI HI' (gs_lt_gbx kI _ gs Hk))); [| | exact HRg].
  * exact (fagree_ren _ Ef E s (fagree_sub _ _ _ _ (tfzU_skipn (S i) ts) Hfa) Hfix).
  * pose proof (meas_decD_sound E (ss_facts s1) s mm d HG Hmd) as Hlt.
    rewrite (rank_fagree (tfzU ts) Ef E mm Hfa) in Hlt; [exact Hlt|].
    intros a Ha. apply (tfzU_skipn i ts). exact (tfzU_nth i ts (TLU P kI gs mm) a Hnth Ha).
- (* scan: the node's run stops at the scan head; the loop runs as one step; each exit continues *)
destruct (scan_preV sc s1 k (gbL (ss_facts s1) gs)) as [EX|] eqn:Hsp; [|discriminate Hc].
apply (node_runU _ _ E _ ms md L A _ k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof (Inv2_factsU _ _ _ _ _ _ _ _ HI1) as HG.
destruct (scan_stepU sc s1 k _ _ EX E ms1 md L A (gbL_le E _ gs HG) Hsp HI1) as (Lx & ms2 & E2 & HLx & Hm2 & HA2 & Hex).
destruct (all2_In _ _ _ Hc Lx HLx) as (c' & Hc' & Hf). cbv beta in Hf.
destruct (scan_exit sc s1 Lx) as [L'|] eqn:HL'; [|discriminate Hf].
apply andb_prop in Hf as [Hok Hd'].
pose proof (Hex L' eq_refl Hok (Nat.max k (fresh L')) (Nat.le_max_l _ _)) as HI2.
rewrite <- (gbx_agree k E E2 gs HA2 Hga) in HI2.
pose proof HI1 as ((_ & _ & HMR1 & _) & _). destruct (mr_model B MR LAWS _ _ _ _ HMR1) as (Hh & Hlz & _).
apply (rz_msteps zsegs ms1 ms2 md T Hh Hlz Hm2).
rewrite Forall_forall in IHcs.
apply (IHcs c' Hc' ts bs Ef (exit_stateU L') (Nat.max k (fresh L')) gs E2 ms2 md L A j Hd' HI2).
+ exact (fagree_step _ Ef E _ k Hfa Hfl HA2).
+ exact (fz_lt_mono _ k _ Hfl (Nat.le_max_l _ _)).
+ apply (Nat.le_trans _ (list_max (map (certV_allocs d bs) cs))); [|exact Hm].
  apply In_list_max. apply in_map. exact Hc'.
+ exact HR.
+ exact HT.
Qed.
End m.

(* at the entry: no targets *)
Corollary driveW_top {fx : FPState} {rc : RunCeil} : forall (API : AllocAPI B),
AllocExtra B (aa_MR API) -> (forall fx' : FPState, @pm16_realizes_all fx' rc B (aa_MR API) PM_ENTRY REPL) ->
(forall L A m md E, aa_MR API L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN))) ->
(forall fx' : FPState, @realloc_null_realizes fx' rc B (aa_MR API)) ->
forall lin thr thrc N xs d Fin (T : TSet) leaf_chk,
(forall k gs ss E ms md L A, leaf_chk k gs ss = true -> Inv2 API E ss ms md L A (gbx E gs) k -> Fin A ->
   realizes zsegs (mkCfg ms md) T) ->
forall c ss k gs E ms md L A j,
driveW_ok lin leaf_chk thr thrc N xs d [] c ss k gs = true -> Inv2 API E ss ms md L A (gbx E gs) k ->
(certV_allocs d [] c <= j)%nat -> RIU N Fin j A ->
realizes zsegs (mkCfg ms md) T.
Proof.
intros API AX PMRA TABS RN lin thr thrc N xs d Fin T leaf_chk LEAF c ss k gs E ms md L A j Hd HI Hc HR.
exact (driveW_sound API AX PMRA TABS RN lin thr thrc N xs d Fin T leaf_chk LEAF c [] [] E ss k gs E ms md L A j Hd HI
  (fagree_refl _ _) eq_refl Hc HR I).
Qed.

(* at the entry, with the allocator's budget: res_ok A b and room for j+1 allocations of at most N bytes *)
Corollary driveW_res {fx : FPState} {rc : RunCeil} : forall (API : AllocAPI B),
AllocExtra B (aa_MR API) -> (forall fx' : FPState, @pm16_realizes_all fx' rc B (aa_MR API) PM_ENTRY REPL) ->
(forall L A m md E, aa_MR API L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN))) ->
(forall fx' : FPState, @realloc_null_realizes fx' rc B (aa_MR API)) ->
forall lin thr thrc N xs d j b (T : TSet) leaf_chk,
(forall k gs ss E ms md L A, leaf_chk k gs ss = true -> Inv2 API E ss ms md L A (gbx E gs) k ->
   res_ok A (rb_iterB N (S j) b) -> realizes zsegs (mkCfg ms md) T) ->
forall c ss k gs E ms md L A,
driveW_ok lin leaf_chk thr thrc N xs d [] c ss k gs = true -> Inv2 API E ss ms md L A (gbx E gs) k ->
(certV_allocs d [] c <= S j)%nat -> room (rb_iterB N j b) N -> res_ok A b ->
realizes zsegs (mkCfg ms md) T.
Proof.
intros API AX PMRA TABS RN lin thr thrc N xs d j b T leaf_chk LEAF c ss k gs E ms md L A Hd HI Hc HRm HRo.
apply (driveW_top API AX PMRA TABS RN lin thr thrc N xs d _ T leaf_chk LEAF c ss k gs E ms md L A (S j) Hd HI Hc).
intros evs Hs Hn. destruct HI as ((_ & _ & _ & HW & _) & _).
exact (side_okRB_run b j N HRm evs A Hs Hn HW HRo).
Qed.

Print Assumptions driveW_sound.
Print Assumptions driveW_top.
Print Assumptions driveW_res.

End NativeWorldImage.
