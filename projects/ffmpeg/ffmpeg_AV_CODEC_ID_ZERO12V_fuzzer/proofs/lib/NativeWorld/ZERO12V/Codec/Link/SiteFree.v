(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from DrvJ2Sound.v (the contributor's ANULL proof, not in this repository) for VNULL's kit, in VNULL's namespace. *)
(* The one-block free site lemma (2026-11-19): the dual of SiteAlloc.asite_out_realG for a call that frees one live ghost block. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import SmallMapBudget.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Sound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig4.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig7.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CfgDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CfgSnd.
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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvBDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvCoal.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFSite1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFSite2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Cfg.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvMR.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPostS.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvVDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvVLin.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvVSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvVSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWLin.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafWr.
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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation FNULL_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.FNULL_ok native_image_ctx) (only parsing).
Local Notation FREE_POST_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.FREE_POST_ok native_image_ctx) (only parsing).
Local Notation G10 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY01.G10 native_image_ctx) (only parsing).
Local Notation HI := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1u.HI native_image_ctx) (only parsing).
Local Notation HI1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HI1 native_image_ctx) (only parsing).
Local Notation HL1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0n.HL1 native_image_ctx) (only parsing).
Local Notation HP1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0x.HP1 native_image_ctx) (only parsing).
Local Notation HP2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0x.HP2 native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation HW' := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HW' native_image_ctx) (only parsing).
Local Notation Ha0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Ha0 native_image_ctx) (only parsing).
Local Notation Hbs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hbs native_image_ctx) (only parsing).
Local Notation Hin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Hin native_image_ctx) (only parsing).
Local Notation Hlen := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hlen native_image_ctx) (only parsing).
Local Notation Hmd := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hmd native_image_ctx) (only parsing).
Local Notation Hn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hn native_image_ctx) (only parsing).
Local Notation Inv2_factsU := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWSound.Inv2_factsU native_image_ctx) (only parsing).
Local Notation Inv2_gotoP := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPSound.Inv2_gotoP native_image_ctx) (only parsing).
Local Notation Inv2_k := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWSound.Inv2_k native_image_ctx) (only parsing).
Local Notation Inv2_reord := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWSound.Inv2_reord native_image_ctx) (only parsing).
Local Notation InvL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRSound.InvL native_image_ctx) (only parsing).
Local Notation InvL_coal := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRSound.InvL_coal native_image_ctx) (only parsing).
Local Notation Inv_add_cond := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv_add_cond native_image_ctx) (only parsing).
Local Notation Inv_shrink := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S4.Inv_shrink native_image_ctx) (only parsing).
Local Notation MC0_sitef := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPSite.MC0_sitef native_image_ctx) (only parsing).
Local Notation MCP_sitef := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.MCP_sitef native_image_ctx) (only parsing).
Local Notation MSV_sitef := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPSite.MSV_sitef native_image_ctx) (only parsing).
Local Notation PM6_SOME_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.PM6_SOME_ok native_image_ctx) (only parsing).
Local Notation PayloadInv := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.PayloadInv native_image_ctx) (only parsing).
Local Notation REA6_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.REA6_ok native_image_ctx) (only parsing).
Local Notation block_sep_check_mono := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.block_sep_check_mono native_image_ctx) (only parsing).
Local Notation bv_eqb_eq := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3h.bv_eqb_eq native_image_ctx) (only parsing).
Local Notation driveJ_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Defs.driveJ_ok native_image_ctx) (only parsing).
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_check_mono := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.free_check_mono native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation free_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.free_hints_spec native_image_ctx) (only parsing).
Local Notation free_sitef := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafSite.free_sitef native_image_ctx) (only parsing).
Local Notation in_wrange_writable := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.in_wrange_writable native_image_ctx) (only parsing).
Local Notation node_runJ := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Cfg.node_runJ native_image_ctx) (only parsing).
Local Notation node_runL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRSound.node_runL native_image_ctx) (only parsing).
Local Notation pay_agree := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPSound.pay_agree native_image_ctx) (only parsing).
Local Notation pay_env := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.pay_env native_image_ctx) (only parsing).
Local Notation pay_free := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.pay_free native_image_ctx) (only parsing).
Local Notation pay_new := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.pay_new native_image_ctx) (only parsing).
Local Notation pay_wfr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.pay_wfr native_image_ctx) (only parsing).
Local Notation pm6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_check native_image_ctx) (only parsing).
Local Notation pmV_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.pmV_hints native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation pm_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.pm_hints_spec native_image_ctx) (only parsing).
Local Notation pm_hints_spec2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.pm_hints_spec2 native_image_ctx) (only parsing).
Local Notation pm_hints_tabs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.pm_hints_tabs native_image_ctx) (only parsing).
Local Notation pm_site04_allf := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFSite1.pm_site04_allf native_image_ctx) (only parsing).
Local Notation rel_envL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.rel_envL native_image_ctx) (only parsing).
Local Notation rel_freeL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.rel_freeL native_image_ctx) (only parsing).
Local Notation rel_gotoL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.rel_gotoL native_image_ctx) (only parsing).
Local Notation rel_pmL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.rel_pmL native_image_ctx) (only parsing).
Local Notation rel_rnL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.rel_rnL native_image_ctx) (only parsing).
Local Notation rel_wfrL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.rel_wfrL native_image_ctx) (only parsing).
Local Notation rel_wrL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.rel_wrL native_image_ctx) (only parsing).
Local Notation rn6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_check native_image_ctx) (only parsing).
Local Notation rnV_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rnV_hints native_image_ctx) (only parsing).
Local Notation rn_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints native_image_ctx) (only parsing).
Local Notation rn_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRSound.rn_hints_spec native_image_ctx) (only parsing).
Local Notation rn_hints_spec2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFSound.rn_hints_spec2 native_image_ctx) (only parsing).
Local Notation runJ := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Defs.runJ native_image_ctx) (only parsing).
Local Notation run_stopsU := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.run_stopsU native_image_ctx) (only parsing).
Local Notation scan_preP := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.scan_preP native_image_ctx) (only parsing).
Local Notation scan_stepL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRSound.scan_stepL native_image_ctx) (only parsing).
Local Notation site_check_k_mono := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.site_check_k_mono native_image_ctx) (only parsing).
Local Notation site_check_ks_mono := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.site_check_ks_mono native_image_ctx) (only parsing).
Local Notation site_check_ks_sound := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.site_check_ks_sound native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation sv_denot_agree := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1y.sv_denot_agree native_image_ctx) (only parsing).
Local Notation wr_checkb_mono := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.wr_checkb_mono native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).


(* DrvJ2Sound: soundness of DrvJ2Defs.driveJ_ok (driveP_ok with the config view of the >1024 entry, DrvJ2Defs.runJ),
   with DrvLRSound's frame invariant InvL and driveB's per-state allocator invariant RK, as DrvKSound.driveK_sound:
   the proof is driveK_sound's with node_runL replaced by DrvJ2Cfg.node_runJ in the generic cases (the view's
   insertion and drop keep InvL; IL_ins needs the entry env's data streams to satisfy cfg_ed, hypothesis CFG0).
   The leaf continuation, the targets' continuations, certLR_ok and certB_live are DrvKSound's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs DrvVDefs DrvVLin DrvVSite DrvVSound DrvBDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import DrvBRes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Bal7a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import LeafWr LeafRel LeafSite DrvFSite1 DrvPSite DrvPPay.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvWDefs DrvWLin DrvWSite DrvWSound DrvPDefs DrvPSound DrvLRRel DrvLRDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require DrvFSound DrvFSite2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvLRSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CfgDefs CfgSnd DrvJ2Defs DrvJ2Cfg.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvJCDefs DrvJCSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.FnBaseH.
Require stdpp.list.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0i.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvLRSoundW DrvJCGDefs DrvJCGSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import SiteZero SiteHeap.
Local Notation InvLW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRSoundW.InvLW native_image_ctx) (only parsing).
Local Notation RelL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.RelL native_image_ctx) (only parsing).
Local Notation gblkL_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.gblkL_ok native_image_ctx) (only parsing).
Local Notation newblk_okL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.newblk_okL native_image_ctx) (only parsing).
Local Notation keptL := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.keptL (only parsing).
Local Notation pay_not_wr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.pay_not_wr native_image_ctx) (only parsing).
Local Notation pblk_disj := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.pblk_disj native_image_ctx) (only parsing).
Local Notation frame_writableL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.frame_writableL native_image_ctx) (only parsing).

(* ================= the one-block free site =================
   The counterpart of SiteAlloc's multi-allocation site for a call that FREES one live block: the block of the ghost
   entry fb (an atom of the ghost list); every other block live at the call stays live at the same address with the
   bytes of the footprint memory mem1; the block count drops by one; the frame (above the ceiling and the image) is
   libc's call post.  The rule's return pattern is SiteZero.zstate (the adapter's pattern zs_mem must no longer
   describe the freed block: its regions are dropped, which the check's call_frame_check over the shortened ghost list
   enforces); the ghost entry fb is dropped (Drv6Defs.drop_gs); the atom counter advances by KSTEP.
   The resource invariant RK after the free comes from the contract (FreeChain.fstep / RK_fchain: RK A g -> RK A' (g - 1)),
   so the adapter is asked for it.  One block per call: a call that frees several blocks (av_frame_unref of a frame
   with ten blocks) needs the same argument with a list of entries; see the README. *)
Definition in_gsb (b : nat) (gs : list (nat * sv)) : bool := existsb (fun p => Nat.eqb (fst p) b) gs.
Definition fcheck (stk PC : Z) (N : zsite) (fb : sstate -> nat) (ss : sstate) (gs : list (nat * sv)) (ra sp : Z) (k : nat) : bool :=
  zcheck stk PC N ss gs ra sp k && in_gsb (fb ss) gs &&
  call_frame_check (ss_facts ss) sp stk DKEEP [(errno_addr B, errno_addr B + 4)] (gbL (ss_facts ss) (drop_gs (fb ss) gs))
    (map snd (z_l1 stk N ss sp)).
Definition frule (stk PC : Z) (N : zsite) (fb : sstate -> nat) : srule2 :=
  MkRule2 PC (fun ss gs ra k => fcheck stk PC N fb ss gs ra (zsp ss) k)
             (fun ss ra k => zstate stk N ss ra (zsp ss) k)
             (fun ss k gs => drop_gs (fb ss) gs) (fun k => (k + KSTEP)%nat) (fun _ => None).

Lemma in_gsb_In : forall b gs, in_gsb b gs = true -> In b (map fst gs).
Proof.
intros b gs H. unfold in_gsb in H. apply existsb_exists in H as ([b' s] & Hin & H). cbn [fst] in H.
apply Nat.eqb_eq in H. subst b'. exact (in_map fst gs (b, s) Hin).
Qed.
Lemma nodup_fst_filter : forall {X : Type} (f : nat * X -> bool) (l : list (nat * X)),
  NoDup (map fst l) -> NoDup (map fst (List.filter f l)).
Proof.
intros X f l. induction l as [|x t IH]; intros H; cbn [List.filter]; [constructor|].
cbn [map] in H. inversion H as [|? ? Hx Ht]; subst.
destruct (f x); [|exact (IH Ht)]. cbn [map]. constructor; [|exact (IH Ht)].
intros Hin. apply list_elem_of_In in Hin. apply in_map_iff in Hin as (y & Hy & Hin). apply filter_In in Hin as [Hin _].
apply Hx. apply list_elem_of_In. rewrite <- Hy. exact (in_map fst t y Hin).
Qed.
Lemma drop_gb_in : forall fb a s (gb : list (nat * Z)), In (a, s) (drop_gb fb gb) -> In (a, s) gb /\ a <> fb.
Proof.
intros fb a s gb Hin. unfold drop_gb in Hin. apply filter_In in Hin as [Hin Hne]. cbn [fst] in Hne.
apply negb_true_iff, Nat.eqb_neq in Hne. split; [exact Hin | exact Hne].
Qed.

Section m. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.

Section rel.
Variables (E0 : env) (mem0 : word -> option byte) (md0 : Model) (L0 : layout) (A0 : astate) (gb0 : list (nat * Z)).
Variable STK : Z.

(* the relation to the harness entry across a call that frees the block p of the ghost entry fb *)
Lemma rel_callL_free : forall E E' rs rs' m1 m' md md' L L' A A' gb k k' lo hi fb p n,
RelL API E0 mem0 md0 L0 A0 gb0 STK 1 E rs m1 md L A gb k -> HeapInv E L A gb k -> MR L A m1 md ->
env_agree k E E' -> (k <= k')%nat ->
(exists vm', md' = with_vmmaps vm' md) ->
In fb (map fst gb) -> In (p, n) (user_blocks A) -> 0 < n -> ptr_addr L p = bv_unsigned (ew E fb) ->
(forall q sz, In (q, sz) (user_blocks A) -> q <> p -> In (q, sz) (user_blocks A') /\ ptr_addr L' q = ptr_addr L q) ->
(forall q sz i, In (q, sz) (user_blocks A) -> q <> p -> 0 <= i < sz ->
  mbyte zsegs m' (ptr_addr L q + i) = mbyte zsegs m1 (ptr_addr L q + i)) ->
(forall a, lo <= a < hi -> in_wrange E rs a) ->
(forall a, (alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE))) ->
  ~ (lo <= a < hi) -> ~ (errno_addr B <= a < errno_addr B + 4) ->
  mbyte zsegs m' a = mbyte zsegs m1 a /\ (writable_at zsegs m1 a <-> writable_at zsegs m' a)) ->
(forall a, (lo <= a < hi) \/ (errno_addr B <= a < errno_addr B + 4) -> writable_at zsegs m' a) ->
(forall a, in_wrange E' rs' a -> in_wrange E rs a) ->
RelL API E0 mem0 md0 L0 A0 gb0 STK 1 E' rs' m' md' L' A' (drop_gb fb gb) k'.
Proof.
intros E E' rs rs' m1 m' md md' L L' A A' gb k k' lo hi fb p n
  (HM0 & HST & Hsp0 & Hk & HE & HMD & HEB & HGB & HP & HB & HS & HWR) (HH1 & HND & HDA) HMR HA2 Hkk
  Hvm Hfb Hp Hn Hpa Hkeep Hbk CALLEE FA FS HWsub.
pose proof alloc_ceiling_val as ACV. pose proof ceil_v as CV. pose proof errno_v as EV.
apply in_map_iff in Hfb as ([fb' sf] & Efb & Hfbin). cbn [fst] in Efb. subst fb'.
assert (Hpn : ~ keptL E0 L0 A0 gb0 p).
{ intros Hkp. destruct (HGB _ _ Hfbin) as (p2 & Hp2 & Hp2a & Hp2n). destruct (HH1 _ _ Hfbin) as (_ & Hs0 & _).
  assert (Hne : p <> p2) by (intros <-; exact (Hp2n Hkp)).
  apply (pblk_disj API L A m1 md p n p2 sf (ptr_addr L p) HMR Hp Hp2 Hne); [lia|]. rewrite Hp2a, <- Hpa. lia. }
assert (NE : forall a, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.protL E0 gb0 STK a -> ~ (errno_addr B <= a < errno_addr B + 4)).
{ intros a [(X & _)|(_ & _ & _ & X)] Y; [lia | apply X; right; left; exact Y]. }
split; [exact HM0|]. split; [exact HST|]. split; [exact Hsp0|]. split; [lia|].
split.
{ destruct HE as [HE1 HE2]. destruct HA2 as [HA1 HA2']. split; [| congruence].
  intros n0 Hn0. rewrite (HA1 n0 ltac:(lia)). exact (HE1 n0 Hn0). }
split; [destruct HMD as (vm & ->); destruct Hvm as (vm' & ->); exists vm'; apply with_vmmaps_twice|].
split.
{ intros q0 sz0 Hq0 Hok. destruct (HEB q0 sz0 Hq0 Hok) as (H1 & H2).
  assert (Hne : q0 <> p) by (intros ->; apply Hpn; split; [exists sz0; exact Hq0 | exact Hok]).
  destruct (Hkeep q0 sz0 H1 Hne) as (H3 & H4). split; [exact H3 | congruence]. }
split.
{ intros a s Hin. destruct (drop_gb_in fb a s gb Hin) as [Hin0 Hne].
  destruct (HGB a s Hin0) as (p' & Hp' & Hp'a & Hp'n).
  assert (Hpp : p' <> p) by (intros ->; apply (HDA a s fb sf Hin0 Hfbin Hne); rewrite <- Hp'a, <- Hpa; reflexivity).
  destruct (Hkeep p' s Hp' Hpp) as (H1 & H2). exists p'. split; [exact H1|]. split; [| exact Hp'n].
  rewrite H2, Hp'a. rewrite (proj1 HA2 a (proj1 (HH1 a s Hin0))). reflexivity. }
split.
{ intros a Ha. destruct (HP a Ha) as [H1 H2].
  assert (Hnc : ~ (lo <= a < hi)) by (intros X; exact (proj1 (HWR a (CALLEE a X)) Ha)).
  assert (Hc : alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE)))
    by (destruct Ha as [(X & _)|(X1 & X2 & X3 & _)]; [left; exact X | right; auto]).
  destruct (FA a Hc Hnc (NE a Ha)) as [F1 F2]. rewrite F1. split; [exact H1|]. rewrite H2. exact F2. }
split.
{ intros a Ha. destruct Ha as (q0 & sz0 & Hq0 & Hok & Ha). destruct (HEB q0 sz0 Hq0 Hok) as (H1 & H2).
  assert (Hne : q0 <> p) by (intros ->; apply Hpn; split; [exists sz0; exact Hq0 | exact Hok]).
  replace a with (ptr_addr L q0 + (a - ptr_addr L q0)) by lia.
  rewrite (Hbk q0 sz0 (a - ptr_addr L q0) H1 Hne ltac:(lia)).
  replace (ptr_addr L q0 + (a - ptr_addr L q0)) with a by lia. apply HB. exists q0, sz0. auto. }
split.
{ apply (frame_writableL E0 STK m1 m' lo hi (fun _ => False) HST Hsp0 HS); [| exact FS | intros a []| intros a; right; intros []].
  intros a Ha Hx Hy _. exact (FA a Ha Hx Hy). }
intros a Ha. exact (HWR a (HWsub a Ha)).
Qed.

(* ---------- the return step ---------- *)
Lemma fret_core : forall stk PC N step fb p n E ss ms md L A gs k ra sp (mem1 : word -> option byte) (fx' : FPState) regs' mem' L' A' md',
  0 <= stk ->
  InvLW API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k ->
  zcheck stk PC N ss gs ra sp k = true ->
  In fb (map fst gs) ->
  call_frame_check (ss_facts ss) sp stk DKEEP [(errno_addr B, errno_addr B + 4)] (gbL (ss_facts ss) (drop_gs fb gs))
    (map snd (z_l1 stk N ss sp)) = true ->
  mem_ok zsegs E mem1 (zs_mem N ss) -> wdom (zs_mem N ss) (ss_mem ss) ->
  (forall x, 0 <= x < 2 ^ 64 -> ~ in_wrange E (ss_mem ss) x -> vis_eq (ms_mem ms) mem1 x) ->
  (forall x, 0 <= x < 2 ^ 64 -> writable_at zsegs (ms_mem ms) x -> writable_at zsegs mem1 x) ->
  MR L A mem1 md ->
  fp_kept (fp_of ms) fx' -> regs_preserved (ms_regs ms) regs' ->
  MR L' A' mem' md' -> WF A' -> bounded A' -> st_init_done A' = true ->
  (exists vm', md' = with_vmmaps vm' md) ->
  In (p, n) (user_blocks A) -> 0 < n -> ptr_addr L p = bv_unsigned (ew E fb) ->
  (forall q sz, In (q, sz) (user_blocks A) -> q <> p -> In (q, sz) (user_blocks A') /\ ptr_addr L' q = ptr_addr L q) ->
  (S (length (user_blocks A')) <= length (user_blocks A))%nat ->
  (forall q sz i, In (q, sz) (user_blocks A) -> q <> p -> 0 <= i < sz ->
     mbyte zsegs mem' (ptr_addr L q + i) = mbyte zsegs mem1 (ptr_addr L q + i)) ->
  (forall a, (alloc_ceiling <= a < 2 ^ 64 \/ in_img B a) -> ~ owned B L A a -> ~ owned B L' A' a ->
     ~ scratch_k B stk (ms_regs ms) a -> vis_eq mem1 mem' a) ->
  (forall x, scratch_k B stk (ms_regs ms) x -> writable_at zsegs mem' x) ->
  match zs_res N ss with Some v => getr regs' 10%bv = sv_denot E v | None => True end ->
  exists E', env_agree k E E' /\
    InvLW API E0 mem0 md0 L0 A0 gb0 STK E' (zstate stk N ss ra sp k)
      (@mkst fx' regs' (Z_to_bv 64 ra) mem' (seg_rom zsegs)) md' L' A' (gbx E' (drop_gs fb gs)) (k + KSTEP + step).
Proof.
intros stk PC N step fb p n E ss ms md L A gs k ra sp mem1 fx' regs' mem' L' A' md' STK0 HI Hck Hfb Hcfd HM1 Hdom Hv1 Hw1 HMR1
  [Hfk Hfz] Hpres HMR' HW' HB' Hid' Hvm Hp Hn Hpa Hkeep Hcnt Hbk Hfr Hscrw Hres0.
pose proof HI as (((HS & HSA & HMR & HW & HB & HH) & Hid) & HRel & HSV & HKL & HCN).
unfold zcheck in Hck. repeat rewrite andb_true_iff in Hck.
destruct Hck as (((((((((((((Hpc & Hrv) & Hra) & Hcpk) & Hat) & Hfat) & Hga) & Hkc) & Hrl) & Hma) & Hcf0) & Hresat) & Hwrc) & Hns).
apply Z.eqb_eq in Hpc. apply sv_eqb_eq in Hra.
destruct (ss_resv ss) eqn:Hrv'; [discriminate|]. clear Hrv.
pose proof HS as (_ & _ & _ & _ & Hfrm & _ & Hregs & HM & HG).
set (gs' := drop_gs fb gs) in *.
pose proof (call_frame_check_mono _ _ (gbL_le E _ gs' HG) _ _ _ _ _ _ Hcfd) as Hcf.
pose proof (st_okF_mkst zsegs E ss ms HS Hrv') as Hshape. rewrite Hpc in Hshape.
pose proof (st_okF_to_legacy zsegs E ss ms HS) as HSl.
destruct (@call_pre_intro_k (fp_of ms) rc B MR stk STK0 E ss ms L A md sp HSl HSA HMR HW HB
  ltac:(intros Hf; rewrite Hid in Hf; discriminate) Hcpk) as (Hcpre & Hsp & Hsplo).
set (regs := ms_regs ms) in *. set (mem := ms_mem ms) in *.
pose proof alloc_ceiling_val as ACV. pose proof OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.errno_low as ELO.
assert (CALLEE : forall a, bv_unsigned (ew E 0) + sp - stk <= a < bv_unsigned (ew E 0) + sp -> in_wrange E (ss_mem ss) a).
{ intros a Ha. pose proof Hcpk as Hc. unfold call_pre_check_k in Hc. repeat rewrite andb_true_iff in Hc.
  destruct Hc as (((((_ & _) & _) & _) & Hst) & _).
  apply existsb_exists in Hst as (r & Hin & Hc). repeat rewrite andb_true_iff in Hc. destruct Hc as ((Hb & H1) & H2).
  apply obase_eqb_eq in Hb. apply Z.leb_le in H1. apply Z.leb_le in H2.
  apply (frame_wr E0 E _ r (sp - stk) sp a Hin Hb H1 H2). lia. }
assert (SPE : spZ regs = bv_unsigned (ew E 0) + sp) by exact Hsp.
assert (NSC : forall x, ~ (bv_unsigned (ew E 0) + sp - stk <= x < bv_unsigned (ew E 0) + sp) ->
  ~ (errno_addr B <= x < errno_addr B + 4) -> ~ scratch_k B stk regs x).
{ intros x N1 N2 [N3|N3]; [rewrite SPE in N3; exact (N1 N3) | exact (N2 N3)]. }
pose proof HH as (HH1 & HND & HDA).
assert (HNDs : NoDup (map fst gs)) by (rewrite <- (map_fst_gbx E gs); exact HND).
assert (Hfb' : In fb (map fst (gbx E gs))) by (rewrite map_fst_gbx; exact Hfb).
destruct (proj1 (in_map_iff fst (gbx E gs) fb) Hfb') as ([fb0 sf] & Efb & Hfbin). cbn [fst] in Efb. subst fb0.
(* the ghost entries that stay: their blocks are not the freed one *)
assert (GS' : forall a s, In (a, s) (gbx E gs') -> In (a, s) (gbx E gs) /\ a <> fb).
{ intros a s Hin. unfold gs' in Hin. rewrite gbx_drop in Hin. exact (drop_gb_in fb a s _ Hin). }
assert (NP : forall a s q, In (a, s) (gbx E gs) -> a <> fb -> ptr_addr L q = bv_unsigned (ew E a) -> q <> p).
{ intros a s q Hin Hne Hqa ->. apply (HDA a s fb sf Hin Hfbin Hne). rewrite <- Hqa, <- Hpa. reflexivity. }
(* frame facts in the form of the kit's call lemmas *)
assert (FA : forall a, (alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE))) ->
  ~ (bv_unsigned (ew E 0) + sp - stk <= a < bv_unsigned (ew E 0) + sp) -> ~ (errno_addr B <= a < errno_addr B + 4) ->
  mbyte zsegs mem' a = mbyte zsegs mem1 a /\ (writable_at zsegs mem1 a <-> writable_at zsegs mem' a)).
{ intros a Ha Hns0 Hne.
  assert (No1 : ~ owned B L A a).
  { intros Ho. destruct Ha as [Ha|(Ha & Hst & Hctx)].
    - pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR1 Ho). lia.
    - destruct Ho as [Ho|Ho]; [exact (Hctx (ax_img AX L A mem1 md a HMR1 Ha Ho)) | exact (Hst Ho)]. }
  assert (No2 : ~ owned B L' A' a).
  { intros Ho. destruct Ha as [Ha|(Ha & Hst & Hctx)].
    - pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR' Ho). lia.
    - destruct Ho as [Ho|Ho]; [exact (Hctx (ax_img AX L' A' mem' md' a HMR' Ha Ho)) | exact (Hst Ho)]. }
  destruct (Hfr a ltac:(destruct Ha as [Ha|(Ha & _)]; [left; exact Ha | right; exact Ha]) No1 No2 (NSC a Hns0 Hne)) as [P1 P2].
  split; [exact P1 | exact P2]. }
assert (HMc : mem_ok zsegs E mem' (map snd (z_l1 stk N ss sp))).
{ apply (mem_ok_call_frame zsegs (ss_facts ss) sp stk DKEEP [(errno_addr B, errno_addr B + 4)] (gbx E gs') E mem1 mem').
  - intros x Hx1 Hx2 Hx3. destruct (FA x ltac:(left; lia) Hx3 ltac:(lia)) as [P1 P2]. split; [exact P1 | exact (proj1 P2)].
  - intros x Hx. apply Hscrw. left. rewrite SPE. exact Hx.
  - intros x Hx. destruct (keep_check_nohw_sound B DKEEP x Hkc Hx) as (Himg & Hlow & Hst & Hctx & Herrno).
    fold regs in Hsplo.
    destruct (FA x ltac:(right; auto) ltac:(unfold spZ in SPE; lia) Herrno) as [P1 P2]. split; [exact P1 | exact (proj1 P2)].
  - intros x Hx. destruct (in_ivl_In _ x Hx) as (q & Hq & Hxq). destruct Hq as [<-|[]]. cbn [fst snd] in Hxq.
    apply Hscrw. right. exact Hxq.
  - intros n0 sz i Hin Hi. destruct (GS' n0 sz Hin) as [Hin0 Hne0].
    destruct (HH1 n0 sz Hin0) as (_ & _ & q & Hq & Hqa). rewrite <- Hqa.
    pose proof (NP n0 sz q Hin0 Hne0 Hqa) as Hqp.
    split; [exact (Hbk q sz i Hq Hqp Hi)|].
    destruct (Hkeep q sz Hq Hqp) as (Hq' & Hqa').
    apply (present_writable B). rewrite <- Hqa'. exact (proj1 (mr_blocks B MR LAWS L' A' mem' md' q sz i HMR' Hq' Hi)).
  - exact HG.
  - exact HSA.
  - exact (mem_ok_relayout zsegs E mem1 _ _ HM1 Hrl).
  - exact Hcf. }
set (res := zs_res N ss) in *.
set (E' := havoc E k (map (getr regs') (z_rl res))).
assert (HA : env_agree k E E') by apply env_agree_havoc.
rewrite Hshape in HSl. fold regs mem in HSl.
assert (HSP : @st_ok zsegs (fp_of ms) E' (mkSS ra (sr_sets (ss_regs ss) (z_upd res ++ junk_upd k (z_rl res))) (map snd (z_l1 stk N ss sp)) None (ss_facts ss))
  (@mkst (fp_of ms) regs' (Z_to_bv 64 ra) mem' (seg_rom zsegs))).
{ unfold E'. destruct res as [v|]; cbn [z_upd z_rl].
  - apply (@st_ok_splice_havoc (fp_of ms) zsegs k E ss regs regs' _ ra mem mem' (map snd (z_l1 stk N ss sp)) [(10%bv, v)] ZCSNA HSl Hat
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(cbn [forallb snd]; rewrite Hresat; reflexivity) Hma).
    + intros r Hr. destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.FnBaseH.reg_cases r) as (j & Hj & ->).
      do 32 (destruct j as [|j]; [first
        [ exfalso; vm_compute in Hr; discriminate Hr
        | lazymatch goal with |- getr _ (Z_to_bv 5 (Z.of_nat ?m)) = _ =>
            let z := eval vm_compute in (Z.of_nat m) in exact (Hpres z ltac:(unfold callee_saved; lia)) end
        | reflexivity ] |]). lia.
    + constructor; [|constructor]. cbn [fst snd]. split; [reflexivity|]. exact Hres0.
    + exact HMc.
  - apply (@st_ok_splice_havoc (fp_of ms) zsegs k E ss regs regs' _ ra mem mem' (map snd (z_l1 stk N ss sp)) [] caller_saved HSl Hat
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(reflexivity) Hma).
    + intros r Hr. destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.FnBaseH.reg_cases r) as (j & Hj & ->).
      do 32 (destruct j as [|j]; [first
        [ exfalso; vm_compute in Hr; discriminate Hr
        | lazymatch goal with |- getr _ (Z_to_bv 5 (Z.of_nat ?m)) = _ =>
            let z := eval vm_compute in (Z.of_nat m) in exact (Hpres z ltac:(unfold callee_saved; lia)) end
        | reflexivity ] |]). lia.
    + constructor.
    + exact HMc. }
destruct HSP as (_ & _ & _ & _ & _ & _ & Hregs' & HM2 & HG2).
cbn [ms_regs ms_mem mkst ss_regs ss_mem ss_facts] in Hregs', HM2, HG2.
exists E'. split; [exact HA|].
assert (HRel1 : RelL API E0 mem0 md0 L0 A0 gb0 STK 1 E (ss_mem ss) mem1 md L A (gbx E gs) k).
{ apply (rel_wrL_v API AX E0 mem0 md0 L0 A0 gb0 STK E E (ss_mem ss) (ss_mem ss) mem mem1 md L A (gbx E gs) k k HRel HMR HH (env_agree_refl k E) (le_n k)).
  - intros x Hx Hnw _. exact (Hv1 x Hx Hnw).
  - intros x Hx. left. exact Hx.
  - intros x Hx _ _ Hwm. exact (Hw1 x Hx Hwm). }
assert (HRel2 : RelL API E0 mem0 md0 L0 A0 gb0 STK 1 E' (map snd (z_l1 stk N ss sp)) mem' md' L' A' (gbx E gs') (k + KSTEP + step)).
{ unfold gs'. rewrite gbx_drop.
  apply (rel_callL_free E E' (ss_mem ss) (map snd (z_l1 stk N ss sp)) mem1 mem' md md' L L' A A' (gbx E gs) k (k + KSTEP + step)
    (bv_unsigned (ew E 0) + sp - stk) (bv_unsigned (ew E 0) + sp) fb p n HRel1 HH HMR1 HA ltac:(lia) Hvm Hfb' Hp Hn Hpa Hkeep Hbk CALLEE FA).
  - intros x Hx. apply Hscrw. unfold scratch_k. rewrite SPE. exact Hx.
  - intros x Hx. apply (in_wrange_dom E (zs_mem N ss)); [exact Hdom|].
    apply (in_wrange_dom E (map snd (z_l1 stk N ss sp))); [apply wdom_skel, precall_skel|].
    exact (in_wrange_agree k E E' _ x HA Hma Hx). }
assert (Hga' : gs_atoms_lt k gs' = true) by exact (gs_atoms_drop k fb gs Hga).
rewrite (gbx_agree k E E' gs' HA Hga').
split; [split; [|exact Hid']|].
- split.
  { unfold st_okF, zstate; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts ms_fregs ms_pc_val ms_svc_pending ms_resv
      ms_fcsr ms_rom ms_regs ms_mem mkst resv_denot].
    split.
    { intros r. rewrite Hfz. exact (fregs_ok_agree k E E' _ _ HA Hfat (st_okF_fregs_ok zsegs E ss ms HS) r). }
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hfk|].
    split; [reflexivity|]. split; [exact Hregs'|]. split; [exact HM2 | exact HG2]. }
  split; [exact (stack_anchored_agree_ss k E E' ss HA Hat HSA)|]. split; [exact HMR'|].
  split; [exact HW'|]. split; [exact HB'|].
  split; [|split].
  + intros a0 s0 Hin. destruct (GS' a0 s0 Hin) as [Hin0 Hne0].
    destruct (HH1 a0 s0 Hin0) as (Ha & Hs & q & Hq & Hqa). destruct (Hkeep q s0 Hq (NP a0 s0 q Hin0 Hne0 Hqa)) as (Hq' & Hqa').
    split; [lia|]. split; [exact Hs|]. exists q. split; [exact Hq'|]. rewrite Hqa', (proj1 HA a0 Ha). exact Hqa.
  + rewrite map_fst_gbx. unfold gs', drop_gs. exact (nodup_fst_filter _ gs HNDs).
  + intros a1 s1 a2 s2 Hi1 Hi2 Hne. destruct (GS' a1 s1 Hi1) as [Hi1' _]. destruct (GS' a2 s2 Hi2) as [Hi2' _].
    destruct (HH1 a1 s1 Hi1') as (Ha1 & _). destruct (HH1 a2 s2 Hi2') as (Ha2 & _).
    rewrite (proj1 HA a1 Ha1), (proj1 HA a2 Ha2). exact (HDA a1 s1 a2 s2 Hi1' Hi2' Hne).
- split; [exact HRel2|]. split; [exact (savok_agreeW E0 E E' k HSV HA HKL)|]. split; [lia|].
  rewrite length_gbx. unfold gs'. rewrite (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFSound.length_drop_gsF fb gs HNDs Hfb).
  rewrite length_gbx in HCN. destruct gs as [|g0 gt]; [destruct Hfb|]. cbn [length pred] in *. lia.
Qed.
End rel.

(* the same step in InvL: the payload block is not the freed one (the payload invariant keeps it apart from every
   ghost block) *)
Lemma fretL : forall E0 mem0 md0 L0 A0 gb0 STK stk PC N step fb p n E ss ms md L A gs k ra sp (mem1 : word -> option byte) (fx' : FPState) regs' mem' L' A' md',
  0 <= stk ->
  InvL API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k -> (A_PN < k)%nat ->
  zcheck stk PC N ss gs ra sp k = true ->
  In fb (map fst gs) ->
  call_frame_check (ss_facts ss) sp stk DKEEP [(errno_addr B, errno_addr B + 4)] (gbL (ss_facts ss) (drop_gs fb gs))
    (map snd (z_l1 stk N ss sp)) = true ->
  mem_ok zsegs E mem1 (zs_mem N ss) -> wdom (zs_mem N ss) (ss_mem ss) ->
  (forall x, 0 <= x < 2 ^ 64 -> ~ in_wrange E (ss_mem ss) x -> vis_eq (ms_mem ms) mem1 x) ->
  (forall x, 0 <= x < 2 ^ 64 -> writable_at zsegs (ms_mem ms) x -> writable_at zsegs mem1 x) ->
  MR L A mem1 md ->
  fp_kept (fp_of ms) fx' -> regs_preserved (ms_regs ms) regs' ->
  MR L' A' mem' md' -> WF A' -> bounded A' -> st_init_done A' = true ->
  (exists vm', md' = with_vmmaps vm' md) ->
  In (p, n) (user_blocks A) -> 0 < n -> ptr_addr L p = bv_unsigned (ew E fb) ->
  (forall q sz, In (q, sz) (user_blocks A) -> q <> p -> In (q, sz) (user_blocks A') /\ ptr_addr L' q = ptr_addr L q) ->
  (S (length (user_blocks A')) <= length (user_blocks A))%nat ->
  (forall q sz i, In (q, sz) (user_blocks A) -> q <> p -> 0 <= i < sz ->
     mbyte zsegs mem' (ptr_addr L q + i) = mbyte zsegs mem1 (ptr_addr L q + i)) ->
  (forall a, (alloc_ceiling <= a < 2 ^ 64 \/ in_img B a) -> ~ owned B L A a -> ~ owned B L' A' a ->
     ~ scratch_k B stk (ms_regs ms) a -> vis_eq mem1 mem' a) ->
  (forall x, scratch_k B stk (ms_regs ms) x -> writable_at zsegs mem' x) ->
  match zs_res N ss with Some v => getr regs' 10%bv = sv_denot E v | None => True end ->
  exists E', env_agree k E E' /\
    InvL API E0 mem0 md0 L0 A0 gb0 STK E' (zstate stk N ss ra sp k)
      (@mkst fx' regs' (Z_to_bv 64 ra) mem' (seg_rom zsegs)) md' L' A' (gbx E' (drop_gs fb gs)) (k + KSTEP + step).
Proof.
intros E0 mem0 md0 L0 A0 gb0 STK stk PC N step fb p n E ss ms md L A gs k ra sp mem1 fx' regs' mem' L' A' md' STK0 HI Hk11 Hck Hfb Hcfd
  HM1 Hdom Hv1 Hw1 HMR1 Hfp Hpres HMR' HW' HB' Hid' Hvm Hp Hn Hpa Hkeep Hcnt Hbk Hfr Hscrw Hres.
destruct HI as ((HI2 & HP) & HRL & HSV & HKL & HCN).
pose proof (Inv2_factsU API _ _ _ _ _ _ _ _ HI2) as HG.
assert (Hwr : wr_checkb (ss_facts ss) DKEEP (gbx E gs) (ss_mem ss) = true).
{ pose proof Hck as Hc. unfold zcheck in Hc. repeat rewrite andb_true_iff in Hc.
  destruct Hc as ((_ & Hw) & _). exact (wr_checkb_mono _ _ (gbL_le E _ gs HG) _ _ _ Hw). }
assert (Hga : gs_atoms_lt k gs = true).
{ pose proof Hck as Hc. unfold zcheck in Hc. repeat rewrite andb_true_iff in Hc.
  destruct Hc as (((((((((((((_ & _) & _) & _) & _) & _) & Hga) & _) & _) & _) & _) & _) & _) & _). exact Hga. }
pose proof HI2 as ((HS & HSA & HMR & HWF & HB & HH) & Hid).
destruct (fret_core E0 mem0 md0 L0 A0 gb0 STK stk PC N step fb p n E ss ms md L A gs k ra sp mem1 fx' regs' mem' L' A' md' STK0
  (conj HI2 (conj HRL (conj HSV (conj HKL HCN)))) Hck Hfb Hcfd HM1 Hdom Hv1 Hw1 HMR1 Hfp Hpres HMR' HW' HB' Hid' Hvm Hp Hn Hpa Hkeep Hcnt Hbk Hfr Hscrw Hres)
  as (E' & HA & HI').
exists E'. split; [exact HA|].
destruct HI' as (HI2' & HRL' & HSV' & HKL' & HCN').
split; [split; [exact HI2'|] | exact (conj HRL' (conj HSV' (conj HKL' HCN')))].
cbn [ms_mem mkst]. rewrite (gbx_agree k E E' _ HA (gs_atoms_drop k fb gs Hga)).
pose proof HH as (HH1 & _ & _).
assert (Hfb' : In fb (map fst (gbx E gs))) by (rewrite map_fst_gbx; exact Hfb).
destruct (proj1 (in_map_iff fst (gbx E gs) fb) Hfb') as ([fb0 sf] & Efb & Hfbin). cbn [fst] in Efb. subst fb0.
pose proof HP as (H0 & H1 & (q & Hq & Hqa) & H3 & H4).
assert (Hqp : q <> p) by (intros ->; apply (H4 fb sf Hfbin); rewrite <- Hqa, <- Hpa; reflexivity).
destruct (Hkeep q _ Hq Hqp) as (Hq' & Hqa').
assert (E10 : ew E' A_PIN = ew E A_PIN) by (apply (proj1 HA); unfold A_PIN, A_PN in *; lia).
assert (E11 : ew E' A_PN = ew E A_PN) by (apply (proj1 HA); exact Hk11).
unfold PayloadInv. rewrite E10, E11, (proj2 HA).
split; [exact H0|]. split; [exact H1|]. split; [exists q; split; [exact Hq'|]; rewrite Hqa'; exact Hqa|].
split.
- intros i Hi. rewrite <- Hqa. rewrite (Hbk q _ i Hq Hqp Hi). rewrite Hqa.
  destruct (mr_blocks B MR LAWS L A (ms_mem ms) md q _ i HMR Hq Hi) as (_ & Hlo & Hhi & _).
  pose proof YM05.alloc_ceiling_val as ACV.
  rewrite (proj1 (Hv1 (bv_unsigned (ew E A_PIN) + i) ltac:(lia) (pay_not_wr API AX E ss ms md L A (gbx E gs) k (proj1 HI2) HP Hwr i Hi))).
  exact (H3 i Hi).
- intros a s Hin. rewrite gbx_drop in Hin. destruct (drop_gb_in fb a s _ Hin) as [Hin0 _].
  rewrite (proj1 HA a (proj1 (HH1 a s Hin0))). exact (H4 a s Hin0).
Qed.

(* ---------- the outcome realisation: out_real of frule from a free adapter ---------- *)
Section comb.
Variable Args : Type.
Variable S : scontract Args.
Variable PC : Z.
Variable G : glink Args.

(* THE ADAPTER of a one-block free outcome: for every return in the outcome, the freed block is the ghost entry fb's
   block p (positive size), every other block survives, the block count drops by at least one, the resource invariant
   survives with one ghost entry fewer (FreeChain.RK_fchain on fchain_one), and a footprint memory mem1 fits the
   outcome's pattern with libc's call post relative to it (FnLang.hframe with empty footprint: the freed block is not
   live after the call, so hframe's kept-block clause says nothing about it) *)
Definition fs_ok (N : zsite) (fb : sstate -> nat) (case : hstate -> Args -> hstate -> Z -> Prop) : Prop :=
  forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a,
  InvLW API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k ->
  ss_pc ss = PC ->
  sr_get (ss_regs ss) 2 = SOff 0 sp -> spZ (ms_regs ms) = bv_unsigned (ew E 0) + sp ->
  zs_chk N ss gs k = true -> In (fb ss) (map fst gs) ->
  G E ss ms md L A gs k a -> fc_pre (to_fc API S) (cstate ms md L A) a ->
  wdom (zs_mem N ss) (ss_mem ss) /\
  forall h' r, case (HS L A (ms_mem ms) md) a h' r ->
    (* given: the blocks live after the call are writable in the returned view (the allocator invariant there) *)
    (forall q sz i, In (q, sz) (user_blocks (h_A h')) -> 0 <= i < sz -> writable_at zsegs (h_mem h') (ptr_addr (h_L h') q + i)) ->
    match zs_res N ss with Some v => Z_to_bv 64 r = sv_denot E v | None => True end /\
    st_init_done (h_A h') = true /\
    exists p n, In (p, n) (user_blocks A) /\ 0 < n /\ ptr_addr L p = bv_unsigned (ew E (fb ss)) /\
    (forall q sz, In (q, sz) (user_blocks A) -> q <> p -> In (q, sz) (user_blocks (h_A h'))) /\
    (length (user_blocks (h_A h')) < length (user_blocks A))%nat /\
    (* THE RESOURCE CLAUSE *)
    (forall hmax Lm Ub g, RK hmax Lm Ub A g -> RK hmax Lm Ub (h_A h') (pred g)) /\
    exists mem1 : word -> option byte,
      mem_ok zsegs E mem1 (zs_mem N ss) /\
      (forall x, 0 <= x < 2 ^ 64 -> ~ in_wrange E (ss_mem ss) x -> vis_eq (ms_mem ms) mem1 x) /\
      (forall x, 0 <= x < 2 ^ 64 -> writable_at zsegs (ms_mem ms) x -> writable_at zsegs mem1 x) /\
      MR L A mem1 md /\
      hframe (fun _ => False) (fun _ => False) (HS L A mem1 md) h'.

Theorem fsite_out_real : forall (N : zsite) (fb : sstate -> nat) case,
  0 <= sc_stk S -> fs_ok N fb case -> out_real API Args S G (frule (sc_stk S) PC N fb) case.
Proof.
intros N fb case STK0 NOK E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg Nr a
  [fx' L' A' regs' mem' md'] HI Hk Hck _ _ HR _ HG Hfpre Hstd Hscrw h' Hoffs Hcase.
cbn [frule r2_check r2_state r2_gs r2_k] in *. cbn [s_fx s_L s_A s_regs s_mem s_md] in *.
set (stk := sc_stk S) in *. set (sp := zsp ss) in *.
unfold fcheck in Hck. apply andb_prop in Hck as [Hck Hcfd]. apply andb_prop in Hck as [Hck Hfbb].
pose proof (in_gsb_In _ _ Hfbb) as Hfb.
pose proof HI as ((HI2 & HP) & HRL & HSV & HKL & HCN).
assert (HIW : InvLW API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k) by exact (conj HI2 (conj HRL (conj HSV (conj HKL HCN)))).
pose proof HI2 as ((HS0 & HSA & HMR & HW & HB & HH) & Hid).
pose proof Hck as Hc. unfold zcheck in Hc. repeat rewrite andb_true_iff in Hc.
destruct Hc as (((((((((((((Hpc & Hrv) & _) & Hcpk) & _) & _) & _) & _) & _) & _) & _) & _) & _) & Hns).
apply Z.eqb_eq in Hpc.
pose proof (st_okF_to_legacy zsegs E ss ms HS0) as HSl.
destruct (@call_pre_intro_k (fp_of ms) rc B MR stk STK0 E ss ms L A md sp HSl HSA HMR HW HB
  ltac:(intros Hf; rewrite Hid in Hf; discriminate) Hcpk) as (Hcpre & Hsp & Hsplo).
assert (Hsp2 : sr_get (ss_regs ss) 2 = SOff 0 sp).
{ pose proof Hcpk as Hc. unfold call_pre_check_k in Hc. repeat rewrite andb_true_iff in Hc.
  destruct Hc as ((((((Hc & _) & _) & _) & _) & _) & _). exact (sv_eqb_eq _ _ Hc). }
destruct (NOK E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a HIW Hpc Hsp2 Hsp Hns Hfb HG Hfpre) as (Hdom & Hretv).
destruct Hstd as (Hfp & Hpres & HMR'). cbn [cstate s_fx s_L s_A s_regs s_mem s_md] in Hfp, Hpres, HMR'.
destruct h' as [hL hA hm hmd].
destruct Hoffs as (HhL & HhA & Hhmd & Hoff). cbn [cstate s_fx s_L s_A s_regs s_mem s_md h_L h_A h_md h_mem] in HhL, HhA, Hhmd, Hoff.
subst hL hA hmd.
pose proof alloc_ceiling_val as ACV. pose proof OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.errno_low as ELO.
assert (NS1 : forall x, x < alloc_ceiling -> ~ in_img B x -> ~ scratch_k B stk (ms_regs ms) x).
{ intros x Hx Hni Hs0. unfold scratch_k in Hs0. unfold spZ in Hs0.
  destruct Hs0 as [Hs0|Hs0]; [lia | exact (Hni (proj1 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFRel.errno_r_img x Hs0)))]. }
assert (HWB : forall q sz i, In (q, sz) (user_blocks (h_A (HS L' A' hm md'))) -> 0 <= i < sz ->
  writable_at zsegs (h_mem (HS L' A' hm md')) (ptr_addr (h_L (HS L' A' hm md')) q + i)).
{ cbn [h_A h_L h_mem]. intros q sz i Hq Hi.
  destruct (mr_blocks B MR LAWS L' A' mem' md' q sz i HMR' Hq Hi) as (Hpr & Hlo & Hhi & _).
  pose proof (ax_blocks_img AX L' A' mem' md' q sz i HMR' Hq Hi) as Hni.
  apply (proj2 (proj2 (Hoff (ptr_addr L' q + i) ltac:(lia) (NS1 (ptr_addr L' q + i) ltac:(lia) Hni)))).
  exact (present_writable B _ _ Hpr). }
destruct (Hretv _ _ Hcase HWB) as (Hres & Hid' & p & n & Hp & Hn & Hpa & Hkp & Hcnt & HRK & mem1 & HM1 & Hv1 & Hw1 & HMR1 & Hhf).
cbn [h_A] in Hid', Hkp, Hcnt, HRK.
destruct Hhf as (HW' & HB' & Hly & Hstab & Hvm & Hfrm & Hbkh). cbn [h_L h_A h_md h_mem] in HW', HB', Hly, Hstab, Hvm, Hfrm, Hbkh.
destruct (fretL E0 mem0 md0 L0 A0 gb0 STK stk PC N 0 (fb ss) p n E ss ms md L A gs k ra sp mem1 fx' regs' mem' L' A' md' STK0 HI Hk Hck
  Hfb Hcfd HM1 Hdom Hv1 Hw1 HMR1 Hfp Hpres HMR' HW' HB' Hid' Hvm Hp Hn Hpa) as (E' & HA & HI').
- intros q sz Hq Hqp. split; [exact (Hkp q sz Hq Hqp) | exact (Hstab q sz Hq (Hkp q sz Hq Hqp))].
- exact Hcnt.
- intros q sz i Hq Hqp Hi. rewrite <- (Hbkh q sz i Hq (Hkp q sz Hq Hqp) Hi (fun F => F)).
  destruct (mr_blocks B MR LAWS L A mem1 md q sz i HMR1 Hq Hi) as (_ & Hlo & Hhi & _).
  pose proof (ax_blocks_img AX L A mem1 md q sz i HMR1 Hq Hi) as Hni.
  symmetry. exact (proj1 (Hoff (ptr_addr L q + i) ltac:(lia) (NS1 (ptr_addr L q + i) ltac:(lia) Hni))).
- intros x Hx No1 No2 Nsc. destruct (Hfrm x Hx No1 No2 (fun F => F) (fun F => F)) as [P1 P2].
  assert (Hr : 0 <= x < 2 ^ 64).
  { destruct Hx as [Hx|Hx]; [lia|]. pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0i.src0_img_range x Hx) as Hir. lia. }
  destruct (Hoff x Hr Nsc) as [Q1 Q2]. unfold vis_eq. split; [exact (eq_trans (eq_sym Q1) P1) | rewrite P2; exact Q2].
- exact Hscrw.
- destruct (zs_res N ss) as [v|]; [|exact I]. rewrite <- Hres. rewrite Z_to_bv_bv_unsigned. reflexivity.
- exists E'. rewrite Nat.add_0_r in HI'. split; [exact HA|]. split; [exact HI'|].
  pose proof HH as (_ & HND & _).
  assert (HNDs : NoDup (map fst gs)) by (rewrite <- (map_fst_gbx E gs); exact HND).
  rewrite (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFSound.length_drop_gsF (fb ss) gs HNDs Hfb).
  exact (HRK hmax Lm Ub (length gs) HR).
Qed.

(* a contract with ONE one-block free outcome: the rule list [frule] *)
Theorem frule_ok : forall (N : zsite) (fb : sstate -> nat),
  s_holds API S PC -> 0 <= sc_stk S ->
  pre_ok API Args S PC G (fun ss gs ra k => fcheck (sc_stk S) PC N fb ss gs ra (zsp ss) k && true) ->
  fs_ok N fb (sc_ret S) ->
  mruleL_ok API [frule (sc_stk S) PC N fb].
Proof.
intros N fb SH STK0 Hpre NOK.
apply (mrule_of_outcomes API Args S PC G [(frule (sc_stk S) PC N fb, sc_ret S)] SH).
- constructor; [|constructor]. intros k. cbn [fst frule r2_k]. lia.
- exact Hpre.
- intros h a h' r _ Hr. constructor. exact Hr.
- constructor; [|constructor]. exact (fsite_out_real N fb (sc_ret S) STK0 NOK).
Qed.
End comb.
End m.
End NativeWorldImage.
Print Assumptions fsite_out_real.
Print Assumptions frule_ok.
