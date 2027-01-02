(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from DrvJ2Sound.v (the contributor's ANULL proof, not in this repository) for VNULL's kit, in VNULL's namespace. *)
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
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvJCDefs DrvJCSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvLRSoundW.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
Local Notation InvLW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRSoundW.InvLW native_image_ctx) (only parsing).
Local Notation RelL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.RelL native_image_ctx) (only parsing).
Local Notation gblkL_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.gblkL_ok native_image_ctx) (only parsing).
Local Notation in_blkL_range := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.in_blkL_range native_image_ctx) (only parsing).
Local Notation protL_range := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRRel.protL_range native_image_ctx) (only parsing).
Local Notation pay_frame := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.pay_frame native_image_ctx) (only parsing).
Local Notation pay_blk := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.pay_blk native_image_ctx) (only parsing).
Local Notation pay_not_wr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.pay_not_wr native_image_ctx) (only parsing).

(* ---------- the zero-allocation site: computations ---------- *)
Definition ZCSNA : list reg := [1;5;6;7;11;12;13;14;15;16;17;28;29;30;31]%bv.
Definition z_upd (res : option sv) : list (reg * sv) := match res with Some v => [(10%bv, v)] | None => [] end.
Definition z_rl (res : option sv) : list reg := match res with Some _ => ZCSNA | None => caller_saved end.
(* memories that look the same at x through mbyte / writable_at *)
Definition vis_eq (m1 m2 : word -> option byte) (x : Z) : Prop :=
  mbyte zsegs m2 x = mbyte zsegs m1 x /\ (writable_at zsegs m1 x <-> writable_at zsegs m2 x).

(* the site adapter of one outcome of a contract: the outcome-specific part of the check, the memory pattern the
   caller sees after the call (before the callee's stack area is cut out), and the result term for a0 if any *)
Record zsite := ZS {
  zs_chk : sstate -> list (nat * sv) -> nat -> bool;
  zs_mem : sstate -> smem;
  zs_res : sstate -> option sv }.
Definition zsp (ss : sstate) : Z := match sp_of (sr_get (ss_regs ss) 2) with Some o => o | None => 0 end.
Definition z_l1 (stk : Z) (N : zsite) (ss : sstate) (sp : Z) : list (nat * YP09.region) := precall DKEEP sp stk (zs_mem N ss).
Definition zcheck (stk PC : Z) (N : zsite) (ss : sstate) (gs : list (nat * sv)) (ra sp : Z) (k : nat) : bool :=
  (ss_pc ss =? PC) && match ss_resv ss with None => true | Some _ => false end &&
  sv_eqb (sr_get (ss_regs ss) 1) (SLit ra) && call_pre_check_k B stk ss sp &&
  ss_atoms_lt k ss && regs_atoms_lt k (ss_fregs ss) && gs_atoms_lt k gs &&
  keep_check (B_nohw B) DKEEP &&
  relayout_ok zsegs (zs_mem N ss) (z_l1 stk N ss sp) && mem_atoms_lt k (map snd (z_l1 stk N ss sp)) &&
  call_frame_check (ss_facts ss) sp stk DKEEP [(errno_addr B, errno_addr B + 4)] (gbL (ss_facts ss) gs) (map snd (z_l1 stk N ss sp)) &&
  match zs_res N ss with Some v => sv_atoms_lt k v | None => true end &&
  wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) &&
  zs_chk N ss gs k.
Definition zstate (stk : Z) (N : zsite) (ss : sstate) (ra sp : Z) (k : nat) : sstate :=
  mkSST ra (sr_sets (ss_regs ss) (z_upd (zs_res N ss) ++ junk_upd k (z_rl (zs_res N ss)))) (ss_fregs ss)
        (map snd (z_l1 stk N ss sp)) None (ss_facts ss).
(* the rule: pc, check, return pattern; the ghost heap is unchanged; the atom counter advances by KSTEP + step *)
Definition zrule (stk PC : Z) (step : nat) (N : zsite) : srule2 :=
  MkRule2 PC (fun ss gs ra k => zcheck stk PC N ss gs ra (zsp ss) k)
             (fun ss ra k => zstate stk N ss ra (zsp ss) k)
             (fun _ _ gs => gs) (fun k => (k + KSTEP + step)%nat) (fun _ => None).

Lemma fc_holds_use : forall {Args} (C : fcontract Args) pc s a T, fc_holds C pc -> fc_pre C s a ->
  (forall s', fc_ret C s a s' -> realizes zsegs (f_at (getr (s_regs s) 1) s') T) ->
  (forall s' xpc, fc_exit C s a s' xpc -> realizes zsegs (f_entry xpc s') T) ->
  realizes zsegs (f_entry pc s) T.
Proof.
intros Args C pc s a T H Hp Kr Kx. apply (SR_realizes zsegs _ _ T (H s a Hp)).
intros c' (s' & [(-> & Hr) | (xpc & -> & Hx)]); [exact (Kr s' Hr) | exact (Kx s' xpc Hx)].
Qed.

Section m. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.

Section rel.
Variables (E0 : env) (mem0 : word -> option byte) (md0 : Model) (L0 : layout) (A0 : astate) (gb0 : list (nat * Z)).
Variable STK : Z.

Lemma rel_wrL_v : forall E E' rs rs' m m' md L A gb k k',
RelL API E0 mem0 md0 L0 A0 gb0 STK 1 E rs m md L A gb k -> MR L A m md -> HeapInv E L A gb k -> env_agree k E E' -> (k <= k')%nat ->
(forall a, 0 <= a < 2 ^ 64 -> ~ in_wrange E rs a -> ~ gblkL E gb a -> vis_eq m m' a) ->
(forall a, in_wrange E' rs' a -> in_wrange E rs a \/ gblkL E gb a) ->
(forall a, 0 <= a < 2 ^ 64 -> in_wrange E rs a -> ~ gblkL E gb a -> writable_at zsegs m a -> writable_at zsegs m' a) ->
RelL API E0 mem0 md0 L0 A0 gb0 STK 1 E' rs' m' md L A gb k'.
Proof.
intros E E' rs rs' m m' md L A gb k k' HR HMR (HH1 & _ & _) HA Hkk UN Hw Hwr. unfold vis_eq in UN.
pose proof HR as (HM0 & HST & Hsp0 & Hk & HE & HMD & HEB & HGB & HP & HB & HS & HWR).
pose proof alloc_ceiling_val as ACV. pose proof ceil_v as CV. pose proof errno_v as EV. pose proof (bvu64 (ew E0 0)) as S64.
pose proof (fun a => gblkL_ok API AX E0 mem0 md0 L0 A0 gb0 STK 1 E rs m md L A gb k a HR HMR) as GOK.
split; [exact HM0|]. split; [exact HST|]. split; [exact Hsp0|]. split; [lia|].
split.
{ destruct HE as [HE1 HE2]. destruct HA as [HA1 HA2]. split; [| congruence].
  intros n Hn. rewrite (HA1 n ltac:(lia)). exact (HE1 n Hn). }
split; [exact HMD|]. split; [exact HEB|].
split.
{ intros a s Hin. destruct (HGB a s Hin) as (p & Hp & Hpa & Hpk). exists p. split; [exact Hp|]. split; [|exact Hpk].
  rewrite (proj1 HA a (proj1 (HH1 a s Hin))). exact Hpa. }
split.
{ intros a Ha. destruct (HP a Ha) as [H1 H2].
  assert (Hn1 : ~ in_wrange E rs a) by (intros X; exact (proj1 (HWR a X) Ha)).
  assert (Hn2 : ~ gblkL E gb a) by (intros X; exact (proj1 (GOK a X) Ha)).
  destruct (UN a (protL_range E0 gb0 STK a Ha) Hn1 Hn2) as [F1 F2]. rewrite F1. split; [exact H1|]. rewrite H2. exact F2. }
split.
{ intros a Ha. pose proof (in_blkL_range API AX E0 mem0 md0 L0 A0 gb0 STK 1 E rs m md L A gb k a HR Ha) as (Hr & _).
  assert (Hn1 : ~ in_wrange E rs a) by (intros X; exact (proj2 (HWR a X) Ha)).
  assert (Hn2 : ~ gblkL E gb a) by (intros X; exact (proj1 (proj2 (GOK a X)) Ha)).
  destruct (UN a ltac:(lia) Hn1 Hn2) as [F1 _]. rewrite F1. exact (HB a Ha). }
split.
{ intros a Ha.
  assert (Hr : 0 <= a < 2 ^ 64) by (destruct Ha as [Ha|Ha]; unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.errno_r in Ha; lia).
  assert (Hng : ~ gblkL E gb a).
  { intros X. destruct (GOK a X) as (_ & _ & Hlo & Hni).
    destruct Ha as [Ha|Ha]; [lia | exact (Hni (proj1 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFRel.errno_r_img a Ha)))]. }
  destruct (YL01.in_wrange_dec E rs a) as [Hw0|Hn0].
  - exact (Hwr a Hr Hw0 Hng (HS a Ha)).
  - apply (proj2 (UN a Hr Hn0 Hng)). exact (HS a Ha). }
intros a Ha. destruct (Hw a Ha) as [X|X]; [exact (HWR a X)|].
destruct (GOK a X) as (G1 & G2 & _). exact (conj G1 G2).
Qed.

(* ---------- the zero-allocation return step ----------
   At a symbolic call state passing zcheck, given a memory mem1 that fits the outcome's pattern zs_mem and agrees
   with the state's memory outside the caller's write ranges (the footprint writes), every concrete return that
   keeps the callee-saved registers and the allocator invariant with the SAME layout, allocator state and model,
   leaves the callee's stack area writable, agrees with mem1 outside that area and returns the pattern's result
   re-establishes the driver invariant InvLW at the return pattern zstate.  Nothing about any callee is used. *)
Lemma zret : forall stk PC N step E ss ms md L A gs k ra sp (mem1 : word -> option byte) (fx' : FPState) regs' mem',
  0 <= stk ->
  InvLW API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k ->
  zcheck stk PC N ss gs ra sp k = true ->
  mem_ok zsegs E mem1 (zs_mem N ss) -> wdom (zs_mem N ss) (ss_mem ss) ->
  (forall x, 0 <= x < 2 ^ 64 -> ~ in_wrange E (ss_mem ss) x -> vis_eq (ms_mem ms) mem1 x) ->
  (forall x, 0 <= x < 2 ^ 64 -> writable_at zsegs (ms_mem ms) x -> writable_at zsegs mem1 x) ->
  fp_kept (fp_of ms) fx' -> regs_preserved (ms_regs ms) regs' -> MR L A mem' md ->
  (forall x, scratch_k B stk (ms_regs ms) x -> writable_at zsegs mem' x) ->
  (forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B stk (ms_regs ms) x -> vis_eq mem1 mem' x) ->
  match zs_res N ss with Some v => getr regs' 10%bv = sv_denot E v | None => True end ->
  exists E', env_agree k E E' /\
    InvLW API E0 mem0 md0 L0 A0 gb0 STK E' (zstate stk N ss ra sp k)
      (@mkst fx' regs' (Z_to_bv 64 ra) mem' (seg_rom zsegs)) md L A (gbx E' gs) (k + KSTEP + step) /\
    (forall x, 0 <= x < 2 ^ 64 -> ~ in_wrange E (ss_mem ss) x -> vis_eq (ms_mem ms) mem' x).
Proof.
intros stk PC N step E ss ms md L A gs k ra sp mem1 fx' regs' mem' STK0 HI Hck HM1 Hdom Hv1 Hw1 [Hfk Hfz] Hpres HMR' Hscrw AG Hres0.
pose proof HI as (((HS & HSA & HMR & HW & HB & HH) & Hid) & HRel & HSV & HKL & HCN).
unfold zcheck in Hck. repeat rewrite andb_true_iff in Hck.
destruct Hck as (((((((((((((Hpc & Hrv) & Hra) & Hcpk) & Hat) & Hfat) & Hga) & Hkc) & Hrl) & Hma) & Hcf0) & Hresat) & Hwrc) & Hns).
apply Z.eqb_eq in Hpc. apply sv_eqb_eq in Hra.
destruct (ss_resv ss) eqn:Hrv'; [discriminate|]. clear Hrv.
pose proof HS as (_ & _ & _ & _ & Hfrm & _ & Hregs & HM & HG).
pose proof (call_frame_check_mono _ _ (gbL_le E _ gs HG) _ _ _ _ _ _ Hcf0) as Hcf.
pose proof (st_okF_mkst zsegs E ss ms HS Hrv') as Hshape. rewrite Hpc in Hshape.
pose proof (st_okF_to_legacy zsegs E ss ms HS) as HSl.
destruct (@call_pre_intro_k (fp_of ms) rc B MR stk STK0 E ss ms L A md sp HSl HSA HMR HW HB
  ltac:(intros Hf; rewrite Hid in Hf; discriminate) Hcpk) as (Hcpre & Hsp & Hsplo).
set (regs := ms_regs ms) in *. set (mem := ms_mem ms) in *.
pose proof alloc_ceiling_val as ACV. pose proof OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.errno_low as ELO.
assert (SCRW : forall a, scratch_k B stk regs a -> in_wrange E (ss_mem ss) a).
{ intros a Ha. pose proof Hcpk as Hc. unfold call_pre_check_k in Hc. repeat rewrite andb_true_iff in Hc.
  destruct Hc as (((((_ & _) & _) & _) & Hst) & Her).
  unfold scratch_k, spZ in Ha. fold regs in Hsp. rewrite Hsp in Ha. destruct Ha as [Ha|Ha].
  - apply existsb_exists in Hst as (r & Hin & Hc). repeat rewrite andb_true_iff in Hc. destruct Hc as ((Hb & H1) & H2).
    apply obase_eqb_eq in Hb. apply Z.leb_le in H1. apply Z.leb_le in H2.
    apply (frame_wr E0 E _ r (sp - stk) sp a Hin Hb H1 H2). lia.
  - apply existsb_exists in Her as (r & Hin & Hc). repeat rewrite andb_true_iff in Hc. destruct Hc as ((Hb & H1) & H2).
    apply obase_eqb_eq in Hb. apply Z.leb_le in H1. apply Z.leb_le in H2.
    exists r. split; [exact Hin|]. rewrite Hb. cbn [base_val]. lia. }
assert (SPE : spZ regs = bv_unsigned (ew E 0) + sp) by exact Hsp.
assert (NSC : forall x, ~ (bv_unsigned (ew E 0) + sp - stk <= x < bv_unsigned (ew E 0) + sp) ->
  ~ (errno_addr B <= x < errno_addr B + 4) -> ~ scratch_k B stk regs x).
{ intros x N1 N2 [N3|N3]; [rewrite SPE in N3; exact (N1 N3) | exact (N2 N3)]. }
pose proof HH as (HH1 & HND & HDA).
assert (HMc : mem_ok zsegs E mem' (map snd (z_l1 stk N ss sp))).
{ apply (mem_ok_call_frame zsegs (ss_facts ss) sp stk DKEEP [(errno_addr B, errno_addr B + 4)] (gbx E gs) E mem1 mem').
  - intros x Hx1 Hx2 Hx3. destruct (AG x ltac:(lia) (NSC x Hx3 ltac:(lia))) as [P1 P2]. split; [exact P1 | exact (proj1 P2)].
  - intros x Hx. apply Hscrw. left. rewrite SPE. exact Hx.
  - intros x Hx. destruct (keep_check_nohw_sound B DKEEP x Hkc Hx) as (Himg & Hlow & _ & _ & Herrno).
    fold regs in Hsplo.
    destruct (AG x ltac:(lia) (NSC x ltac:(unfold spZ in SPE; lia) Herrno)) as [P1 P2]. split; [exact P1 | exact (proj1 P2)].
  - intros x Hx. destruct (in_ivl_In _ x Hx) as (q & Hq & Hxq). destruct Hq as [<-|[]]. cbn [fst snd] in Hxq.
    apply Hscrw. right. exact Hxq.
  - intros n sz i Hin Hi. destruct (HH1 n sz Hin) as (_ & _ & p & Hp & Hpa). rewrite <- Hpa.
    destruct (mr_blocks B MR LAWS L A mem md p sz i HMR Hp Hi) as (_ & Hlo & Hhi & _).
    pose proof (ax_blocks_img AX L A mem md p sz i HMR Hp Hi) as Hni.
    fold regs in Hsplo.
    assert (Hns' : ~ scratch_k B stk regs (ptr_addr L p + i)).
    { apply NSC; [unfold spZ in SPE; lia|]. intros He. exact (Hni (proj1 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFRel.errno_r_img _ He))). }
    split; [exact (proj1 (AG (ptr_addr L p + i) ltac:(lia) Hns'))|].
    apply (present_writable B). exact (proj1 (mr_blocks B MR LAWS L A mem' md p sz i HMR' Hp Hi)).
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
assert (FR : forall x, 0 <= x < 2 ^ 64 -> ~ in_wrange E (ss_mem ss) x -> vis_eq mem mem' x).
{ intros x Hx Hnw.
  assert (Hn : ~ scratch_k B stk regs x) by (intros X; exact (Hnw (SCRW x X))).
  destruct (Hv1 x Hx Hnw) as [P1 P2]. destruct (AG x Hx Hn) as [Q1 Q2]. unfold vis_eq.
  rewrite Q1, P1. split; [reflexivity|]. rewrite P2. exact Q2. }
exists E'. split; [exact HA|]. split; [|exact FR].
assert (HRel2 : RelL API E0 mem0 md0 L0 A0 gb0 STK 1 E' (map snd (z_l1 stk N ss sp)) mem' md L A (gbx E gs) (k + KSTEP + step)).
{ apply (rel_wrL_v E E' (ss_mem ss) (map snd (z_l1 stk N ss sp)) mem mem' md L A (gbx E gs) k (k + KSTEP + step) HRel HMR HH HA ltac:(lia)).
  - intros x Hx Hnw _. exact (FR x Hx Hnw).
  - intros x Hx. left. apply (in_wrange_dom E (zs_mem N ss)); [exact Hdom|].
    apply (in_wrange_dom E (map snd (z_l1 stk N ss sp))); [apply wdom_skel, precall_skel|].
    exact (in_wrange_agree k E E' _ x HA Hma Hx).
  - intros x Hx Hwx _ Hwm.
    destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFRel.rng_dec (spZ regs - stk) (spZ regs) x) as [Y1|Y1]; [exact (Hscrw x (or_introl Y1))|].
    destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFRel.rng_dec (errno_addr B) (errno_addr B + 4) x) as [Y2|Y2]; [exact (Hscrw x (or_intror Y2))|].
    assert (Hn : ~ scratch_k B stk regs x) by (intros [Y|Y]; [exact (Y1 Y) | exact (Y2 Y)]).
    apply (proj2 (AG x Hx Hn)). exact (Hw1 x Hx Hwm). }
rewrite (gbx_agree k E E' gs HA Hga).
split; [split; [|exact Hid]|].
- split.
  { unfold st_okF, zstate; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts ms_fregs ms_pc_val ms_svc_pending ms_resv
      ms_fcsr ms_rom ms_regs ms_mem mkst resv_denot].
    split.
    { intros r. rewrite Hfz. exact (fregs_ok_agree k E E' _ _ HA Hfat (st_okF_fregs_ok zsegs E ss ms HS) r). }
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hfk|].
    split; [reflexivity|]. split; [exact Hregs'|]. split; [exact HM2 | exact HG2]. }
  split; [exact (stack_anchored_agree_ss k E E' ss HA Hat HSA)|]. split; [exact HMR'|].
  split; [exact HW|]. split; [exact HB|].
  exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.HeapInv_agree E E' L A (gbx E gs) k (k + KSTEP + step) HH HA ltac:(lia)).
- split; [exact HRel2|]. split; [exact (savok_agreeW E0 E E' k HSV HA HKL)|]. split; [lia|]. exact HCN.
Qed.
End rel.

(* ---------- the same step in the >1024 driver's invariant InvL (= InvLW plus PayloadInv) ---------- *)
Lemma zretL : forall E0 mem0 md0 L0 A0 gb0 STK stk PC N step E ss ms md L A gs k ra sp (mem1 : word -> option byte) (fx' : FPState) regs' mem',
  0 <= stk ->
  InvL API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k -> (A_PN < k)%nat ->
  zcheck stk PC N ss gs ra sp k = true ->
  mem_ok zsegs E mem1 (zs_mem N ss) -> wdom (zs_mem N ss) (ss_mem ss) ->
  (forall x, 0 <= x < 2 ^ 64 -> ~ in_wrange E (ss_mem ss) x -> vis_eq (ms_mem ms) mem1 x) ->
  (forall x, 0 <= x < 2 ^ 64 -> writable_at zsegs (ms_mem ms) x -> writable_at zsegs mem1 x) ->
  fp_kept (fp_of ms) fx' -> regs_preserved (ms_regs ms) regs' -> MR L A mem' md ->
  (forall x, scratch_k B stk (ms_regs ms) x -> writable_at zsegs mem' x) ->
  (forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B stk (ms_regs ms) x -> vis_eq mem1 mem' x) ->
  match zs_res N ss with Some v => getr regs' 10%bv = sv_denot E v | None => True end ->
  exists E', env_agree k E E' /\
    InvL API E0 mem0 md0 L0 A0 gb0 STK E' (zstate stk N ss ra sp k)
      (@mkst fx' regs' (Z_to_bv 64 ra) mem' (seg_rom zsegs)) md L A (gbx E' gs) (k + KSTEP + step).
Proof.
intros E0 mem0 md0 L0 A0 gb0 STK stk PC N step E ss ms md L A gs k ra sp mem1 fx' regs' mem' STK0 HI Hk11 Hck HM1 Hdom Hv1 Hw1 Hfp Hpres HMR' Hscrw AG Hres.
destruct HI as ((HI2 & HP) & HRL & HSV & HKL & HCN).
pose proof (Inv2_factsU API _ _ _ _ _ _ _ _ HI2) as HG.
assert (Hwr : wr_checkb (ss_facts ss) DKEEP (gbx E gs) (ss_mem ss) = true).
{ pose proof Hck as Hc. unfold zcheck in Hc. repeat rewrite andb_true_iff in Hc.
  destruct Hc as ((_ & Hw) & _). exact (wr_checkb_mono _ _ (gbL_le E _ gs HG) _ _ _ Hw). }
pose proof HI2 as ((HS & HSA & HMR & HWF & HB & HH) & Hid).
destruct (zret E0 mem0 md0 L0 A0 gb0 STK stk PC N step E ss ms md L A gs k ra sp mem1 fx' regs' mem' STK0
  (conj HI2 (conj HRL (conj HSV (conj HKL HCN)))) Hck HM1 Hdom Hv1 Hw1 Hfp Hpres HMR' Hscrw AG Hres) as (E' & HA & HI' & Hfr).
exists E'. split; [exact HA|].
destruct HI' as (HI2' & HRL' & HSV' & HKL' & HCN').
split; [split; [exact HI2'|] | exact (conj HRL' (conj HSV' (conj HKL' HCN')))].
assert (HPm : PayloadInv E L A mem' (gbx E gs)).
{ apply (pay_frame E L A (ms_mem ms) mem' (gbx E gs) HP). intros i Hi.
  destruct (pay_blk API E L A (ms_mem ms) md (gbx E gs) HP HMR) as (q & Hq & Hqa & Hlo & Hhi).
  pose proof YM05.alloc_ceiling_val as ACV.
  exact (proj1 (Hfr (bv_unsigned (ew E A_PIN) + i) ltac:(lia) (pay_not_wr API AX E ss ms md L A (gbx E gs) k (proj1 HI2) HP Hwr i Hi))). }
cbn [ms_mem mkst].
apply (pay_env E E' L A mem' (gbx E gs) (gbx E' gs) HPm).
- apply (proj1 HA). unfold A_PIN, A_PN in *. lia.
- apply (proj1 HA). exact Hk11.
- exact (proj2 HA).
- intros a s Hin. unfold gbx in Hin. apply in_map_iff in Hin as ([a' s'] & Heq & Hin'). cbn [fst snd] in Heq.
  injection Heq as <- _. exists (U E s'). split; [exact (in_map (fun p => (fst p, U E (snd p))) gs (a', s') Hin')|].
  destruct HH as (HH1 & _). apply (proj1 HA). exact (proj1 (HH1 a' (U E s') (in_map (fun p => (fst p, U E (snd p))) gs (a', s') Hin'))).
Qed.

(* ================= per-outcome realisation and the outcome combinator =================
   A contract S at PC with a post that is a disjunction of cases; one rule per case.
     G          the ghost link: how the contract's ghost argument relates to the symbolic call state (established once
                by the pre adapter, consumed by every outcome);
     pre_ok     from a state passing ALL outcome checks: the state is at PC with ra the literal return address, and
                some ghost argument a meets the contract's precondition (in the to_fc form) and never exits;
     out_real   ONE outcome: whenever the callee returns (to_fc's return clause) in a heap view satisfying the case,
                the driver invariant InvL and the resource invariant RK hold at the rule's return pattern;
     mrule_of_outcomes   s_holds + pre_ok + "the post implies some case" + out_real for every case
                         give DrvJCSound.mruleL_ok of the outcome list.
   Outcomes are discharged one at a time: out_real of a rule does not mention the other rules. *)
Section comb.
Variable Args : Type.
Variable S : scontract Args.
Variable PC : Z.
Definition glink : Type := env -> sstate -> machine_state -> Model -> layout -> astate -> list (nat * sv) -> nat -> Args -> Prop.
Variable G : glink.
Definition cstate (ms : machine_state) (md : Model) (L : layout) (A : astate) : fstate :=
  FS (fp_of ms) L A (ms_regs ms) (ms_mem ms) md.

Definition pre_ok (chk : sstate -> list (nat * sv) -> Z -> nat -> bool) : Prop :=
  forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra,
  InvL API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k -> (A_PN < k)%nat ->
  chk ss gs ra k = true ->
  mkCfg ms md = f_entry PC (cstate ms md L A) /\ getr (ms_regs ms) 1%bv = Z_to_bv 64 ra /\
  exists a, G E ss ms md L A gs k a /\ fc_pre (to_fc API S) (cstate ms md L A) a /\
            (forall h' x, ~ sc_exit S (HS L A (ms_mem ms) md) a h' x).

Definition out_real (R : srule2) (case : hstate -> Args -> hstate -> Z -> Prop) : Prop :=
  forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N a s',
  InvL API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k -> (A_PN < k)%nat ->
  r2_check R ss gs ra k = true -> req_ok (r2_req R ss) N ->
  rctx hmax Lm sb Ub Mg N -> RK hmax Lm Ub A (length gs) -> (length gs <= Mg)%nat ->
  G E ss ms md L A gs k a ->
  fc_pre (to_fc API S) (cstate ms md L A) a ->
  ret_std API (cstate ms md L A) s' ->
  (forall x, scratch_k B (sc_stk S) (ms_regs ms) x -> writable_at zsegs (s_mem s') x) ->
  forall h', off_scratch (cstate ms md L A) (sc_stk S) h' s' ->
  case (HS L A (ms_mem ms) md) a h' (bv_unsigned (getr (s_regs s') 10%bv)) ->
  exists E', env_agree k E E' /\
    InvL API E0 mem0 md0 L0 A0 gb0 STK E' (r2_state R ss ra k)
      (@mkst (s_fx s') (s_regs s') (Z_to_bv 64 ra) (s_mem s') (seg_rom zsegs)) (s_md s') (s_L s') (s_A s')
      (gbx E' (r2_gs R ss k gs)) (r2_k R k) /\
    RK hmax Lm Ub (s_A s') (length (r2_gs R ss k gs)).

Theorem mrule_of_outcomes : forall (cases : list (srule2 * (hstate -> Args -> hstate -> Z -> Prop))),
  s_holds API S PC ->
  Forall (fun c => forall k, (k <= r2_k (fst c) k)%nat) cases ->
  pre_ok (fun ss gs ra k => forallb (fun c => r2_check (fst c) ss gs ra k) cases) ->
  (forall h a h' r, sc_pre S h a -> sc_ret S h a h' r -> Exists (fun c => snd c h a h' r) cases) ->
  Forall (fun c => out_real (fst c) (snd c)) cases ->
  mruleL_ok API (map fst cases).
Proof.
intros cases SH Hmono Hpre Hcov Hout. split.
{ rewrite Forall_map. exact Hmono. }
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra T hmax Lm sb Ub Mg N HI Hk Hchk Hrc HR Hlen HK.
rewrite Forall_map in Hchk, HK. rewrite Forall_forall in Hchk, HK, Hout.
assert (Hall : forallb (fun c => r2_check (fst c) ss gs ra k) cases = true).
{ apply forallb_forall. intros c Hc. exact (proj1 (Hchk c Hc)). }
destruct (Hpre E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra HI Hk Hall) as (Hcfg & Hra & a & HG & Hfpre & Hnox).
rewrite Hcfg.
apply (fc_holds_use (to_fc API S) PC (cstate ms md L A) a T SH Hfpre).
2:{ intros s' xpc Hx. exfalso. cbn [to_fc fc_exit] in Hx. destruct Hx as (_ & h' & _ & Hx).
    exact (Hnox h' xpc Hx). }
intros s' Hret. cbn [to_fc fc_ret] in Hret. destruct Hret as (Hstd & Hscrw & h' & Hoffs & Hsret).
pose proof Hfpre as (_ & _ & Hsp). cbn [to_fc fc_pre] in Hsp.
pose proof (Hcov _ a h' _ Hsp Hsret) as Hex. apply Exists_exists in Hex as (c & Hc & Hcase).
destruct (Hout c Hc E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N a s' HI Hk
  (proj1 (Hchk c Hc)) (proj2 (Hchk c Hc)) Hrc HR Hlen HG Hfpre Hstd Hscrw h' Hoffs Hcase) as (E' & HA & HI' & HR').
unfold f_at. cbn [cstate s_regs]. rewrite Hra.
exact (HK c Hc E' _ _ _ _ HA HI' HR').
Qed.

(* ---------- the zero-allocation outcome: out_real of zrule from an adapter ---------- *)
Definition zs_ok (N : zsite) (case : hstate -> Args -> hstate -> Z -> Prop) : Prop :=
  forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a,
  InvLW API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k ->
  ss_pc ss = PC ->
  sr_get (ss_regs ss) 2 = SOff 0 sp -> spZ (ms_regs ms) = bv_unsigned (ew E 0) + sp ->
  zs_chk N ss gs k = true ->
  G E ss ms md L A gs k a -> fc_pre (to_fc API S) (cstate ms md L A) a ->
  wdom (zs_mem N ss) (ss_mem ss) /\
  forall h' r, case (HS L A (ms_mem ms) md) a h' r ->
    h_L h' = L /\ h_A h' = A /\ h_md h' = md /\
    match zs_res N ss with Some v => Z_to_bv 64 r = sv_denot E v | None => True end /\
    (* the footprint writes: a memory that fits the outcome's pattern, agrees with the call state's memory outside
       the caller's write ranges and with the returned heap view outside the callee's stack area; it may depend on
       the return (havocked cells take the returned values) *)
    exists mem1 : word -> option byte,
      mem_ok zsegs E mem1 (zs_mem N ss) /\
      (forall x, 0 <= x < 2 ^ 64 -> ~ in_wrange E (ss_mem ss) x -> vis_eq (ms_mem ms) mem1 x) /\
      (forall x, 0 <= x < 2 ^ 64 -> writable_at zsegs (ms_mem ms) x -> writable_at zsegs mem1 x) /\
      (forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B (sc_stk S) (ms_regs ms) x -> vis_eq mem1 (h_mem h') x).

Theorem zrule_out_real : forall (N : zsite) (step : nat) case,
  0 <= sc_stk S -> zs_ok N case -> out_real (zrule (sc_stk S) PC step N) case.
Proof.
intros N step case STK0 NOK E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg Nr a
  [fx' L' A' regs' mem' md'] HI Hk Hck _ _ HR _ HG Hfpre Hstd Hscrw h' Hoffs Hcase.
cbn [zrule r2_check r2_state r2_gs r2_k] in *. cbn [s_fx s_L s_A s_regs s_mem s_md] in *.
set (stk := sc_stk S) in *. set (sp := zsp ss) in *.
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
destruct (NOK E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a HIW Hpc Hsp2 Hsp Hns HG Hfpre)
  as (Hdom & Hretv).
destruct Hstd as (Hfp & Hpres & HMR'). cbn [cstate s_fx s_L s_A s_regs s_mem s_md] in Hfp, Hpres, HMR'.
destruct Hoffs as (HhL & HhA & Hhmd & Hoff). cbn [cstate s_fx s_L s_A s_regs s_mem s_md] in HhL, HhA, Hhmd, Hoff.
destruct (Hretv h' _ Hcase) as (EL & EA & Emd & Hres & mem1 & HM1 & Hv1 & Hw1 & Hv2).
assert (XL : L' = L) by congruence. assert (XA : A' = A) by congruence. assert (Xmd : md' = md) by congruence.
clear HhL HhA Hhmd EL EA Emd. subst L' A' md'.
assert (AG : forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B stk (ms_regs ms) x -> vis_eq mem1 mem' x).
{ intros x Hx Hn. destruct (Hv2 x Hx Hn) as [P1 P2]. destruct (Hoff x Hx Hn) as [Q1 Q2]. unfold vis_eq.
  rewrite <- Q1, P1. split; [reflexivity|]. rewrite P2. exact Q2. }
destruct (zretL E0 mem0 md0 L0 A0 gb0 STK stk PC N step E ss ms md L A gs k ra sp mem1 fx' regs' mem' STK0 HI Hk Hck
  HM1 Hdom Hv1 Hw1 Hfp Hpres HMR' Hscrw AG) as (E' & HA & HI').
{ destruct (zs_res N ss) as [v|]; [|exact I]. rewrite <- Hres. rewrite Z_to_bv_bv_unsigned. reflexivity. }
exists E'. split; [exact HA|]. split; [exact HI' | exact HR].
Qed.

(* ---------- the simplest zero-allocation outcome: nothing changes ----------
   The outcome "the heap view is unchanged (hsame with the empty footprint)" with a literal result z, or with no
   result constraint, is realised by the rule whose memory pattern is the call state's own: no adapter obligation is
   left.  This is the realisation of decode_frame's short-packet outcome inside ANY outcome list, of
   av_frame_apply_cropping's "returns 0, nothing changes", and of every void no-op (the NULL case of
   av_refstruct_unref). *)
Theorem zrule_same_real : forall (chk : sstate -> list (nat * sv) -> nat -> bool) (z : Z) (step : nat),
  0 <= sc_stk S ->
  out_real (zrule (sc_stk S) PC step (ZS chk ss_mem (fun _ => Some (SLit z))))
           (fun h _ h' r => Z_to_bv 64 r = Z_to_bv 64 z /\ hsame (fun _ => False) h h').
Proof.
intros chk z step STK0. apply (zrule_out_real _ step _ STK0).
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a HIW Hpc Hsp2 Hsp Hns _ _.
pose proof HIW as (((HS & _) & _) & _). pose proof HS as (_ & _ & _ & _ & _ & _ & _ & HM & _).
cbn [zs_mem zs_res]. split; [apply wdom_skel; reflexivity|].
intros h' r (Hr & (HL & HA & Hmd & HMm)). cbn [h_L h_A h_md h_mem] in HL, HA, Hmd, HMm.
split; [exact HL|]. split; [exact HA|]. split; [exact Hmd|]. split; [exact Hr|].
exists (ms_mem ms). split; [exact HM|].
split; [intros x _ _; split; [reflexivity | tauto]|]. split; [intros x _ Hw; exact Hw|].
intros x Hx _. destruct (HMm x Hx (fun Q => Q)) as [M1 M2]. split; [exact M1 | exact M2].
Qed.
Theorem zrule_same_void_real : forall (chk : sstate -> list (nat * sv) -> nat -> bool) (step : nat),
  0 <= sc_stk S ->
  out_real (zrule (sc_stk S) PC step (ZS chk ss_mem (fun _ => None)))
           (fun h _ h' _ => hsame (fun _ => False) h h').
Proof.
intros chk step STK0. apply (zrule_out_real _ step _ STK0).
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a HIW Hpc Hsp2 Hsp Hns _ _.
pose proof HIW as (((HS & _) & _) & _). pose proof HS as (_ & _ & _ & _ & _ & _ & _ & HM & _).
cbn [zs_mem zs_res]. split; [apply wdom_skel; reflexivity|].
intros h' r (HL & HA & Hmd & HMm). cbn [h_L h_A h_md h_mem] in HL, HA, Hmd, HMm.
split; [exact HL|]. split; [exact HA|]. split; [exact Hmd|]. split; [exact I|].
exists (ms_mem ms). split; [exact HM|].
split; [intros x _ _; split; [reflexivity | tauto]|]. split; [intros x _ Hw; exact Hw|].
intros x Hx _. destruct (HMm x Hx (fun Q => Q)) as [M1 M2]. split; [exact M1 | exact M2].
Qed.

(* a contract with ONE zero-allocation outcome: the rule list [zrule] *)
Theorem zrule_ok : forall (N : zsite) (step : nat),
  s_holds API S PC -> 0 <= sc_stk S ->
  pre_ok (fun ss gs ra k => zcheck (sc_stk S) PC N ss gs ra (zsp ss) k && true) ->
  zs_ok N (sc_ret S) ->
  mruleL_ok API [zrule (sc_stk S) PC step N].
Proof.
intros N step SH STK0 Hpre NOK.
apply (mrule_of_outcomes [(zrule (sc_stk S) PC step N, sc_ret S)] SH).
- constructor; [|constructor]. intros k. cbn [fst zrule r2_k]. lia.
- exact Hpre.
- intros h a h' r _ Hr. constructor. exact Hr.
- constructor; [|constructor]. exact (zrule_out_real N step (sc_ret S) STK0 NOK).
Qed.
End comb.
End m.
End NativeWorldImage.
