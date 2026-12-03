(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from DrvJ2Sound.v (the ANULL run dir's tmp/t) for VNULL's kit, in VNULL's namespace. *)
(* OkAdP: PROVED: canon_okP.
   Content: the OK-frame adapter: CANON_OK D Sd disc for any decoder contract Sd with the decoder facts HSTK, PREV
   (sc_pre Sd -> cpre PAD), FPV, GEOV; defines the canonical precondition view cpre and geo_core.
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/OkAdP.v (logical NativeWorld.Exp.Canon.OkAdP); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).  The decoder-local inputs it imports
   (NativeWorld.Exp.Canon.Params: FMT, CODEC, WAK, STEP, CS, VS, PIXDESC, AL_JT, pf) are written per decoder.
   Generated from runs/canon-template3/src/gen/OkAdP.v by runs/canon-template3/scripts/mk_templates.py
   (history: runs/canon-adapters{,2,3}, runs/canon-template{,2,3}, runs/canon-widen).
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 against the
   R210 image with CLJR's get_buffer chain renamed onto it.  No Admitted / Axiom; assumptions of the end theorems:
   Rocq primitives, Classical_Prop.classic, FunctionalExtensionality.functional_extensionality_dep. *)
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
From LinuxProcessSemantics.Riscv Require Import Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvLRSoundW.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ZdenBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import SiteZero SiteAlloc PatFacts LinkLib.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VRulesBase ZERO12VRules AvLogEnt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.Dec4Room.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.
From Stdlib Require Import Classical_Prop.

Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvLogImg OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BaRun2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbProps OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FfgbSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec Y216SpecNl Y216Spec2Nl GbSpec3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec Require Import ZERO12VCodecFacts.
Local Notation TAPI rc := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx rc) (only parsing).
Local Notation InvLW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRSoundW.InvLW native_image_ctx) (only parsing).
Local Notation gbx := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.gbx (only parsing).
Local Notation AP := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec.ALLOC_PIXELS_G (only parsing).
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallKit.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.RoomChain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import PatFacts.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YO0a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YO10 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YO0c.
From Stdlib Require Znumtheory.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import WinPat.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbG2d OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FfgbSpec6 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbSok3.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216.Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Params Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import DecCanon.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import CanonV.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import OkHelpP.
(* OkAdP: the success adapter CANON_OK, generic *)
(* ===================================================================================================================
   THE GENERIC SECTION (runs/canon-adapters2).  Decoder parameters: the canonical record's pc / stack / pad / image
   ranges / crop descriptor / dims check, the decoder's geometry and side conditions, its decode contract Sd.  Format:
   X3.Params (FMT, the pixfmt record) and n = 3.  The decoder supplies four facts about Sd:
     HSTK  its stack is the record's;
     PREV  its precondition implies the canonical precondition view [cpre] (CLJR's cljr_pre with LOGpre dropped,
           CLJR_PAD := PAD, the get_buffer footprint fixed to GBfp_e2 / GBX_e, and GBpre replaced by what CLJR's
           adapters derived from it: the frame and avctx->sw_pix_fmt in live blocks, CljrRulesClosed.gbblk_411);
     FPV   its footprint contains the canonical footprint;
     GEOV  its plane geometry implies [geo_core] (CljrSpec.gb_ok411 with the decoder's row widths replaced by >= 1).
   =================================================================================================================== *)
Definition cpre {rc : RunCeil} (PAD : Z) (h : hstate) (a : Args8) : Prop :=
  let '(c, f, g, p, sz, w, ht, d) := a in
  h4 h (c + 112) w /\ h4 h (c + 116) ht /\ dims_g w ht /\
  h8 h (p + 24) d /\ h4 h (p + 32) sz /\ 0 <= sz < 2 ^ 31 /\
  hrange h g 4 /\ (g + 4 <= c + 112 \/ c + 120 <= g) /\ (g + 4 <= p + 24 \/ p + 36 <= g) /\
  (c + 120 <= p + 24 \/ p + 36 <= c + 112) /\ 0 <= c /\ 4096 <= p /\ c + 120 <= 2 ^ 64 /\
  4096 <= d /\
  (forall i, 0 <= i < sz + PAD -> exists b, mbyte zsegs (h_mem h) (d + i) = Some b) /\
  (forall x, (y216_cells c g p x \/ d <= x < d + sz + PAD) -> ~ GBfp_e2 (c, f) x /\ ~ GBX_e (c, f) x) /\
  st_init_done (h_A h) = true /\ True /\ (blk_atH h f 424 /\ blk_atH h (c + 140) 4) /\
  alloc_ceiling <= g /\ g + 4 <= 2 ^ 47 /\
  (forall x, (p + 32 <= x < p + 36 \/ d <= x < d + sz + PAD) -> in_blk h x) /\
  0 <= f /\ f + 76 <= 2 ^ 64 /\ (forall x, (y216_fcells f x \/ c + 112 <= x < c + 120) -> in_blk h x) /\
  disj f 24 g 4 /\ disj f 24 (c + 112) 8 /\ disj f 24 (p + 32) 4 /\
  disj (f + 64) 12 g 4 /\ disj (f + 64) 12 (c + 112) 8 /\ disj (f + 64) 12 (p + 32) 4 /\
  disj d (sz + PAD) g 4 /\ disj d (sz + PAD) (c + 112) 8 /\ disj d (sz + PAD) (p + 32) 4 /\
  disj d (sz + PAD) f 24 /\ disj d (sz + PAD) (f + 64) 12.
Definition geo_core {rc : RunCeil} (c f w h : Z) (x : Y216Spec.gbx) (h' : hstate) : Prop :=
  h8 h' f (gd0 x) /\ h8 h' (f + 8) (gd1 x) /\ h8 h' (f + 16) (gd2 x) /\
  h4 h' (f + 64) (gl0 x) /\ h4 h' (f + 68) (gl1 x) /\ h4 h' (f + 72) (gl2 x) /\
  0 <= gl0 x /\ 0 <= gl1 x < 2 ^ 31 /\ 0 <= gl2 x < 2 ^ 31 /\ gl0 x * h < 2 ^ 31 /\
  4096 <= gd0 x /\ 4096 <= gd1 x /\ 4096 <= gd2 x /\
  ge0 x <= alloc_ceiling /\ ge1 x <= alloc_ceiling /\ ge2 x <= alloc_ceiling /\
  (1 <= h -> gd0 x + gl0 x * (h - 1) + 1 <= ge0 x /\ gd1 x + gl1 x * (h - 1) + 1 <= ge1 x /\
             gd2 x + gl2 x * (h - 1) + 1 <= ge2 x) /\
  hrange h' (gd0 x) (ge0 x - gd0 x) /\ hrange h' (gd1 x) (ge1 x - gd1 x) /\ hrange h' (gd2 x) (ge2 x - gd2 x) /\
  (ge0 x <= gd1 x \/ ge1 x <= gd0 x) /\ (ge0 x <= gd2 x \/ ge2 x <= gd0 x) /\ (ge1 x <= gd2 x \/ ge2 x <= gd1 x) /\
  1 <= w /\ 1 <= h /\ h4 h' (c + 112) w /\ h4 h' (c + 116) h.
(* the harness rule module's FRAME_POST text with the record's format at offset 116 (it carries the stale literal 47
   there; DecCanon.FRAME_POSTn now carries cp_fmt; runs/canon-template2, review recommendation (b)) *)
Definition FRAME_POSTc (k : nat) (frame : sv) (w h : sv) (cprops : list (Z * msize * sv)) : list (Z * msize * sv) :=
  [(0, SZ8, P (aD k 0)); (8, SZ8, P (aD k 1)); (16, SZ8, P (aD k 2)); (24, SZ8, SLit 0); (32, SZ8, SLit 0);
   (40, SZ8, SLit 0); (48, SZ8, SLit 0); (56, SZ8, SLit 0);
   (64, SZ4, P (aL k 0)); (68, SZ4, P (aL k 1)); (72, SZ4, P (aL k 2)); (76, SZ4, SLit 0); (80, SZ4, SLit 0);
   (84, SZ4, SLit 0); (88, SZ4, SLit 0); (92, SZ4, SLit 0);
   (96, SZ8, frame); (104, SZ4, P (aX k 3)); (108, SZ4, P (aX k 4)); (116, SZ4, SLit FMT); (168, SZ8, P (aX k 2));
   (184, SZ8, P (aR k 0)); (192, SZ8, P (aR k 1)); (200, SZ8, P (aR k 2)); (208, SZ8, SLit 0); (216, SZ8, SLit 0);
   (224, SZ8, SLit 0); (232, SZ8, SLit 0); (240, SZ8, SLit 0);
   (376, SZ8, SOff (aF k) 32)] ++ cprops.
Section gen. Context {rc : RunCeil}.
Local Notation API := (TAPI rc) (only parsing).
Local Notation AXr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.vnull_AX native_image_ctx rc) (only parsing).
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Variables (PC STKd PAD DESC : Z) (IMG : list (Z * Z)) (DIMS : facts -> sv -> sv -> bool).
Variables (GEO : Z -> Z -> Z -> Z -> Y216Spec.gbx -> hstate -> Prop) (held1 held2 ok1 ok2 : Z -> Z -> Z -> Prop).
Variable Sd : scontract Args8.
Local Notation pK := (Canon.DecCanon.CanonP PC STKd FMT CODEC PAD 3 IMG DESC DIMS) (only parsing).
Local Notation GBO := (GBok_e6P SARC OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mchain) (only parsing).
Local Notation DD := (DCon pK GBfp_e2 GBX_e GBO GEO held1 held2 ok1 ok2) (only parsing).
Local Notation S := Sd (only parsing).
Hypothesis HSTK : sc_stk Sd = STKd.
Hypothesis PREV : forall h a, sc_pre Sd h a -> cpre PAD h a.
Hypothesis FPV : forall h c f g p sz w ht d y, (y216_cells c g p y \/ y216_fcells f y \/ d <= y < d + sz + PAD \/ GBfp_e2 (c, f) y) ->
  sc_fp Sd h (c, f, g, p, sz, w, ht, d) y.
Hypothesis GEOV : forall c f w ht x h', GEO c f w ht x h' -> geo_core c f w ht x h'.
(* the canonical rule at the record, under CLJR's names *)
Local Notation NC_tokK := (Canon.DecCanon.NC_tokK pK) (only parsing).
Local Notation NC_tok0K := (Canon.DecCanon.NC_tok0K pK) (only parsing).
Local Notation wrap_extraK := (Canon.DecCanon.wrap_extraK pK) (only parsing).
Local Notation cok_extraK := (Canon.DecCanon.cok_extraK pK) (only parsing).
Local Notation cok_P1K := (Canon.DecCanon.cok_P1K pK) (only parsing).
Local Notation cok_fin := (Canon.DecCanon.cok_fin pK) (only parsing).
Local Notation cok_new_facts := (Canon.DecCanon.cok_new_facts pK) (only parsing).
(* n = 3: the canonical new-block data at the record IS the 3-buffer rule data of the harness rule module *)
Lemma new_gsn_eq : forall k, Canon.DecCanon.new_gsn pK k = new_gs k. Proof. reflexivity. Qed.
Lemma new_atomsn_eq : forall k, Canon.DecCanon.new_atomsn pK k = new_atoms k. Proof. reflexivity. Qed.
Lemma buf_regionsn_eq : forall k, Canon.DecCanon.buf_regionsn pK k = buf_regions k. Proof. reflexivity. Qed.
Lemma FRAME_POSTn_eq : forall k fr w h cp, Canon.DecCanon.FRAME_POSTn pK k fr w h cp = FRAME_POSTc k fr w h cp. Proof. reflexivity. Qed.
(* ---- CDecOkK.v body (CLJR installed text, substituted by scripts/lift.py) ---- *)
(* CDecOkK (runs/cljr-ck, 2026-11-24): CDecOk for the K1 success sites CRulesCK.NC_tokK (pre-cut pattern): OK_MEMCK, CDEC_OK_of_memK *)
(* ---- from in-progress-proofs/ffmpeg-targa-main/theories/Codec/BigD/Dec6Ok.v lines 256-379 ---- *)

(* the memory clause of SiteAlloc.as_ok for N_tok disc (its last conjunct), with as_ok's premises *)
Definition OK_MEMCK (disc : bool) : Prop :=
  forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a,
  InvLW API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k ->
  ss_pc ss = PC ->
  sr_get (ss_regs ss) 2 = SOff 0 sp -> spZ (ms_regs ms) = bv_unsigned (ew E 0) + sp ->
  zs_chk (a_z (NC_tokK disc)) ss gs k = true ->
  Gc E ss ms md L A gs k a -> fc_pre (to_fc API S) (cstate ms md L A) a ->
  forall h' r, c_ok DD disc (HS L A (ms_mem ms) md) a h' r ->
    exists mem1 : word -> option byte,
      mem_ok zsegs E mem1 (zs_mem (a_z (NC_tokK disc)) ss) /\
      (forall x, 0 <= x < 2 ^ 64 -> ~ in_wrange E (ss_mem ss) x -> vis_eq (ms_mem ms) mem1 x) /\
      (forall x, 0 <= x < 2 ^ 64 -> writable_at zsegs (ms_mem ms) x -> writable_at zsegs mem1 x) /\
      MR L A mem1 md /\
      OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.hframe_nl (fun _ => False) (fun _ => False) (HS L A mem1 md) h' /\
      forall (E1 : env) (mem' : word -> option byte),
        let P1 := map snd (z_l1 (sc_stk S) (a_z (NC_tokK disc)) ss sp) in
        env_agree k E E1 -> mem_ok zsegs E1 mem' P1 -> facts_ok E1 (ss_facts ss) -> stack_anchored E1 (ss_facts ss) ->
        MR (h_L h') (h_A h') mem' (h_md h') ->
        (forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B (sc_stk S) (ms_regs ms) x ->
           mbyte zsegs (h_mem h') x = mbyte zsegs mem' x) ->
        exists E2, env_agree (k + KSTEP) E1 E2 /\
          mem_ok zsegs E2 mem' (a_fin (NC_tokK disc) ss k P1) /\ facts_ok E2 (a_facts (NC_tokK disc) ss k) /\
          stack_anchored E2 (a_facts (NC_tokK disc) ss k) /\
          (forall a0 s0, In (a0, s0) (gbx E2 (a_new (NC_tokK disc) ss k)) ->
             (k + KSTEP <= a0 < k + KSTEP + a_step (NC_tokK disc))%nat /\ 0 < s0 /\
             exists p, In (p, s0) (user_blocks (h_A h')) /\ ptr_addr (h_L h') p = bv_unsigned (ew E2 a0) /\
                       ~ In p (map fst (user_blocks A))) /\
          NoDup (map fst (gbx E2 (a_new (NC_tokK disc) ss k))) /\
          (forall a1 s1 a2 s2, In (a1, s1) (gbx E2 (a_new (NC_tokK disc) ss k)) -> In (a2, s2) (gbx E2 (a_new (NC_tokK disc) ss k)) ->
             a1 <> a2 -> bv_unsigned (ew E2 a1) <> bv_unsigned (ew E2 a2)) /\
          (forall x, in_wrange E2 (a_fin (NC_tokK disc) ss k P1) x -> in_wrange E1 P1 x \/ gblkL E2 (gbx E2 (a_new (NC_tokK disc) ss k)) x).

Theorem CDEC_OK_of_memK : forall disc, OK_MEMCK disc -> as_ok API Args8 Sd PC Gc (NC_tokK disc) (c_ok DD disc).
Proof.
intros disc HX. unfold as_ok.
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a HIW Hpc Hsp2 Hsp Hck HG Hfpre.
pose proof (HX E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a HIW Hpc Hsp2 Hsp Hck HG Hfpre) as HMEM.
pose proof HIW as (((HS & HSA & HMR & HW & HB & HH) & Hid) & _).
pose proof HS as (_ & _ & _ & _ & _ & _ & Hregs & HM & HGf).
cbn [a_z Canon.DecCanon.NC_tokK Canon.DecCanon.wrap_extraK Canon.DecCanon.NC_tok0K cok_chkK zs_chk zs_mem zs_res] in Hck, HMEM |- *. unfold cok_chkK in Hck.
repeat rewrite andb_true_iff in Hck. destruct Hck as ((((((Hadp & Hsar) & Hwf) & Hpt) & Htd) & Hrs) & Hx4).
revert HMEM. destruct (ok_patK ss) as [pat|] eqn:Epat; [|discriminate].
destruct (ok_res ss) as [v|] eqn:Eres; [|discriminate]. intros HMEM.
split.
{ (* the pattern's write domain is the call state's *)
  unfold ok_patK, patsK, pats in Epat. destruct (pforgets (precut (ss_mem ss) (ok_cells ss)) (ok_cells ss)) as [r1|] eqn:Hf1; [|discriminate].
  destruct (pforgets_ok E (ms_mem ms) (ok_cells ss) _ _ (precut_ok E (ms_mem ms) (ok_cells ss) _ HM) Hf1) as (HM1 & Sk1 & _).
  assert (Sk2 : forall cs rs rs', padds rs cs = Some rs' -> skeleton rs' = skeleton rs).
  { induction cs as [|[[[b0 o0] n0] new0] t IH]; intros rs rs' Hq; cbn [padds] in Hq; [injection Hq as <-; reflexivity|].
    destruct (pwrite rs b0 o0 n0 new0) as [rs1|] eqn:Hw0; [|discriminate]. rewrite (IH _ _ Hq). exact (pwrite_skel _ _ _ _ _ _ Hw0). }
  apply wdom_skel. rewrite (Sk2 _ _ _ Epat), Sk1. apply precut_skel. }
intros h' r Hcase.
pose proof (HMEM h' r Hcase) as HMEMc. clear HMEM.
(* the arguments, the success case, the contract's precondition *)
destruct a as [[[[[[[c f] g] p] sz] w] ht] d].
destruct HG as (Ec & Ef & Eg & Ep).
destruct Hcase as (Hok & Hdisc). unfold c_okc in Hok. cbn [dc_GBfp dc_GBX dc_GBok dc_geo dc_ok1 dc_ok2] in Hok.
destruct Hok as (Hw1 & Hh1 & Hnb & Hhuge & Hr & hg & x & Hfr & Hkb & Hgb & Hfresh & (Hok5 & Hpoff & Hpch & Hlp) & Hsame & Hg1 & Hgw & R0 & R1 & R2).
destruct Hpch as (wc & htc & l & Hwc & Hhc & Rwc & Rhc & Hpix & Hch & Hmap).
cbn [fst] in Hwc, Hhc.
pose proof Hfpre as (_ & _ & Hpre). cbn [to_fc fc_pre hs cstate s_L s_A s_mem s_md] in Hpre. apply PREV in Hpre.
unfold cpre in Hpre.
destruct Hpre as (Hw & Hh & Rd & Hd8 & Hsz4 & Rsz & Hgr & D1 & D2 & D3 & Hc0 & Hp0 & Hc1 & Hd0 & Hdb &
  Hnfp & Hinit & Hlog & Hgbp & Hgc & Hg47 & Hinb & Hf0 & Hf1 & Hfb & _).
pose proof (dims_g_rng _ _ Rd) as (Rw & Rh).
assert (Ewc : wc = w) by (pose proof (fld4_inj' _ _ _ _ Hwc Hw) as Q; rewrite !Z.mod_small in Q by lia; exact Q).
assert (Ehc : htc = ht) by (pose proof (fld4_inj' _ _ _ _ Hhc Hh) as Q; rewrite !Z.mod_small in Q by lia; exact Q).
subst wc htc.
pose proof Hsame as (SL & SA & Smd & SM).
pose proof Hfr as (HWg & HBg & Hpa & Hvm & Hfr1 & Hfr2).
destruct (Hfb (c + 112) ltac:(right; lia)) as (pC & nC & HinC & HC1). cbn [h_A h_L] in HinC, HC1.
assert (Ll : length l = 10%nat) by (rewrite <- (length_map snd l), Hmap; reflexivity).
assert (Lnew : length (a_new (NC_tokK disc) ss k) = 10%nat) by reflexivity.
split.
{ (* the result: avpkt->size, sign-extended from its 32 bits *)
  unfold ok_res in Eres. destruct (sv_ptr (sr_get (ss_regs ss) 13)) as [[bp op]|] eqn:Ep13; [|discriminate].
  destruct (val_at (ss_mem ss) bp (op + 32)) as [szt|] eqn:Ev; [|discriminate]. injection Eres as <-.
  rewrite (s_ext2_sound E _ true 32 szt HGf). rewrite OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.sext32_val.
  rewrite Hr. f_equal.
  assert (Pv : p mod 2 ^ 64 = (base_val E bp + op) mod 2 ^ 64).
  { rewrite Ep, (Hregs 13%bv). change (sr_get (ss_regs ss) 13%bv) with (sr_get (ss_regs ss) 13).
    rewrite (ptr_den E _ bp op Ep13). rewrite Z.mod_mod by lia. reflexivity. }
  assert (Pv' : forall t, (p + t) mod 2 ^ 64 = (base_val E bp + op + t) mod 2 ^ 64)
    by (intros t; rewrite Z.add_mod, Pv, <- Z.add_mod by lia; reflexivity).
  assert (F : fld4 (ms_mem ms) (p + 32) (bv_unsigned (sv_denot E szt))).
  { intros kk Hk. rewrite (mbyte_wrap _ (p + 32 + Z.of_nat kk) (base_val E bp + (op + 32) + Z.of_nat kk)) by
      (replace (p + 32 + Z.of_nat kk) with (p + (32 + Z.of_nat kk)) by lia;
       replace (base_val E bp + (op + 32) + Z.of_nat kk) with (base_val E bp + op + (32 + Z.of_nat kk)) by lia; apply Pv').
    rewrite (val_at_low E (ms_mem ms) (ss_mem ss) bp (op + 32) szt HM Ev (Z.of_nat kk) ltac:(lia)).
    rewrite <- (le_byte_of_word (sv_denot E szt) kk ltac:(lia)). rewrite (le_byte_48 _ kk Hk). reflexivity. }
  pose proof (fld4_inj' _ _ _ _ F Hsz4) as Q. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YO0a.sx32. rewrite Q. rewrite (Z.mod_small sz) by lia.
  destruct (Z.ltb_spec sz (2 ^ 31)); lia. }
split.
{ (* the allocator stays initialised *)
  rewrite SA. exact (init_done_of_block (h_A hg) (pC, nC) HWg (Hkb _ HinC)). }
split.
{ (* blocks live at the call stay *)
  intros p0 s0 Hq0. rewrite SA. exact (Hkb _ Hq0). }
split.
{ (* ten blocks more *)
  rewrite SA, (mchain_len _ _ _ Hch), Ll, Lnew. cbn [h_A]. lia. }
split.
{ (* the resource invariant along the chain *)
  intros hmax Lm sb Ub Mg Nr g0 Hrc Hreq HRK Hg0. rewrite Lnew in Hg0 |- *. rewrite SA.
  destruct Hrc as (HLm & HLN & Hsb & Hsbh & Hhm & ROOM). cbn [a_req Canon.DecCanon.NC_tokK Canon.DecCanon.wrap_extraK Canon.DecCanon.NC_tok0K cok_chkK req_ok] in Hreq.
  assert (Hsz : Forall (fun y => 0 <= snd y <= Nr) l).
  { pose proof (sizes_reqP w ht ltac:(lia) ltac:(lia) Hpix) as F. rewrite <- Hmap in F. rewrite Forall_map in F.
    rewrite Forall_forall in F |- *. intros y Hy. pose proof (F y Hy). unfold OK_REQ in *. lia. }
  pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.RoomChain.RK_mchain hmax Lm sb Nr Ub Mg HLm HLN Hsb Hsbh Hhm ROOM
    A l (h_A hg) Hch g0 HRK ltac:(lia) Hsz) as Q. rewrite Ll in Q. exact Q. }
(* the memory clause *)
exact HMEMc.
Qed.
(* ---- CDecMemK.v body (CLJR installed text, substituted by scripts/lift.py) ---- *)
(* CDecMemK (runs/cljr-ck, 2026-11-24): CDecMem for NC_tokK (pre-cut pattern): MEM7CK, mem7cK, EXT8CK, OK_MEMCK_of_ext *)
(* ---- from in-progress-proofs/ffmpeg-targa-main/theories/Codec/BigD/Dec6Mem.v lines 249-491 ---- *)

Definition MEM7CK (disc : bool) : Prop :=
  forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a,
  InvLW API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k ->
  ss_pc ss = PC ->
  sr_get (ss_regs ss) 2 = SOff 0 sp -> spZ (ms_regs ms) = bv_unsigned (ew E 0) + sp ->
  zs_chk (a_z (NC_tokK disc)) ss gs k = true ->
  Gc E ss ms md L A gs k a -> fc_pre (to_fc API S) (cstate ms md L A) a ->
  forall h' r, c_ok DD disc (HS L A (ms_mem ms) md) a h' r ->
    exists mem1 : word -> option byte,
      mem_ok zsegs E mem1 (zs_mem (a_z (NC_tokK disc)) ss) /\
      (forall x, 0 <= x < 2 ^ 64 -> ~ in_wrange E (ss_mem ss) x -> vis_eq (ms_mem ms) mem1 x) /\
      (forall x, 0 <= x < 2 ^ 64 -> writable_at zsegs (ms_mem ms) x -> writable_at zsegs mem1 x) /\
      MR L A mem1 md /\
      OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.hframe_nl (fun _ => False) (fun _ => False) (HS L A mem1 md) h'.

Theorem mem7cK : forall disc, MEM7CK disc.
Proof.
intros disc E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a HIW Hpc Hsp2 Hsp Hck HG Hfpre h' r Hcase.
pose proof HIW as (((HSt & HSA & HMR & HW & HB & HH) & Hid) & _).
pose proof HSt as (_ & _ & _ & _ & _ & _ & Hregs & HM & _).
cbn [a_z Canon.DecCanon.NC_tokK Canon.DecCanon.wrap_extraK Canon.DecCanon.NC_tok0K cok_chkK zs_chk zs_mem] in Hck |- *. unfold cok_chkK in Hck.
repeat rewrite andb_true_iff in Hck. destruct Hck as ((((((Hadp & _) & Hwf) & Hpt) & _) & _) & _).
destruct (ok_patK ss) as [pat|] eqn:Epat; [|discriminate]. clear Hpt.
destruct (adapter_shape ss gs Hadp) as (bc & oc & bF & oF & og & bp & op & R10 & R11 & R12 & R13).
destruct a as [[[[[[[c f] g] p] sz] w] ht] d]. destruct HG as (Ec & Ef & Eg & Ep).
destruct Hcase as (Hok & _). unfold c_okc in Hok. cbn [dc_GBfp dc_GBX dc_GBok dc_geo dc_ok1 dc_ok2] in Hok.
destruct Hok as (_ & _ & _ & _ & _ & hg & x & Hfr & Hkb & Hgb & Hfresh & (Hok5 & Hpoff & _ & _) & Hsame & Hg1 & HGW & _).
pose proof Hfpre as (_ & _ & Hpre). cbn [to_fc fc_pre hs cstate s_L s_A s_mem s_md] in Hpre. apply PREV in Hpre.
unfold cpre in Hpre.
destruct Hpre as (Hw4 & Hh4 & Rd & _ & _ & _ & _ & _ & _ & _ & Hc0 & _ & _ & _ & _ &
  _ & _ & _ & Hgbp & Hgc & Hg47 & _ & Hf0 & _ & _ & _).
pose proof (dims_g_rng _ _ Rd) as (Rw & Rh).
destruct Hgbp as ((pF & nF & HinF & HF1 & HF2) & (pC & nC & HinC & HC1 & HC2)).
cbn [hs cstate s_L s_A s_mem s_md h_A h_L h_mem h_md] in HinF, HF1, HF2, HinC, HC1, HC2, Hfr, Hkb, Hfresh, Hgb.
set (m := ms_mem ms) in *.
pose proof (mr_blocks B MR LAWS L A m md pF nF 0 HMR HinF ltac:(lia)) as (_ & BF1 & BF2 & _).
pose proof (mr_blocks B MR LAWS L A m md pC nC 0 HMR HinC ltac:(lia)) as (_ & BC1 & BC2 & _).
pose proof YM05.alloc_ceiling_val as ACV.
(* the cell addresses *)
assert (Epat0 := Epat). unfold ok_patK, patsK, pats in Epat0.
destruct (pforgets (precut (ss_mem ss) (ok_cells ss)) (ok_cells ss)) as [r1|] eqn:Hf1; [|discriminate].
destruct (pforgets_ok E m (ok_cells ss) _ _ (precut_ok E m (ok_cells ss) _ HM) Hf1) as (_ & _ & _ & _ & Hwr0). clear Epat0.
assert (Hwr : forall y, in_cells E (ok_cells ss) y -> in_wrange E (ss_mem ss) y) by (intros y Hy; exact (in_wrange_skeleton E _ _ y (precut_skel _ _) (Hwr0 y Hy))). clear Hwr0.
assert (INC : forall b o n y, In (b, o, n, @nil chunk) (ok_cells ss) -> base_val E b + o <= y < base_val E b + o + n -> 0 <= y < 2 ^ 64).
{ intros b o n y Hin Hy. apply (in_wrange_rng E m (ss_mem ss) y HM). apply Hwr. exists b, o, n, nil. split; [exact Hin | exact Hy]. }
assert (Bc : base_val E (Some bc) + oc = c).
{ apply (off_eq _ _ 140).
  - rewrite Ec, (Hregs 10%bv). change (sr_get (ss_regs ss) 10%bv) with (sr_get (ss_regs ss) 10). rewrite R10.
    exact (ptr_den E (SOff bc oc) (Some bc) oc eq_refl).
  - pose proof (INC (Some bc) (oc + 140) 4 (base_val E (Some bc) + oc + 140)) as Q.
    unfold ok_cells in Q. rewrite R10, R11, R12 in Q. specialize (Q ltac:(right; left; reflexivity) ltac:(lia)). exact Q.
  - clear - HC2 BC2 Hc0 ACV. lia. }
assert (Bf : base_val E (Some bF) + oF = f).
{ apply (off_eq _ _ 0).
  - rewrite Ef, (Hregs 11%bv). change (sr_get (ss_regs ss) 11%bv) with (sr_get (ss_regs ss) 11). rewrite R11.
    exact (ptr_den E (SOff bF oF) (Some bF) oF eq_refl).
  - pose proof (INC (Some bF) (oF + 0) 64 (base_val E (Some bF) + oF + 0)) as Q.
    unfold ok_cells in Q. rewrite R10, R11, R12 in Q. specialize (Q ltac:(right; right; right; left; reflexivity) ltac:(lia)). exact Q.
  - clear - HF2 BF2 Hf0 ACV. lia. }
assert (Bg : base_val E (Some 0%nat) + og = g).
{ apply (off_eq _ _ 0).
  - rewrite Eg, (Hregs 12%bv). change (sr_get (ss_regs ss) 12%bv) with (sr_get (ss_regs ss) 12). rewrite R12.
    exact (ptr_den E (SOff 0 og) (Some 0%nat) og eq_refl).
  - pose proof (INC (Some 0%nat) og 4 (base_val E (Some 0%nat) + og + 0)) as Q.
    unfold ok_cells in Q. rewrite R10, R11, R12 in Q. specialize (Q ltac:(right; right; left; reflexivity) ltac:(lia)). exact Q.
  - clear - Hgc Hg47 ACV. lia. }
assert (CI : forall y, in_cells E (ok_cells ss) y <-> CELLS c f g y) by (intros y; exact (cells_iff E ss bc oc bF oF og c f g y R10 R11 R12 Bc Bf Bg)).
clear INC.
(* the returned bytes on the cells *)
pose proof Hok5 as ((Hge & Hex) & _ & _).
pose proof (GBok_eP_hsame _ (c, f) hg h' x g Hgc Hsame Hge) as Hge'.
destruct Hge' as (P & szs & xs & w0 & ht0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcells & _).
pose proof Hsame as (SL & SA & Smd & SM).
destruct Hex as (avci & lpp & fl & pfl & s & w1 & ht1 & _ & _ & _ & _ & _ & _ & _ & F276 & Hcop & _ & _ & Hnop).
assert (NP : forall y, Y216Spec.planes x y -> y < alloc_ceiling /\ ~ in_img B y /\ ~ in_blk (HS L A m md) y).
{ intros y Hy. destruct (Hfresh y Hy) as (Y1 & _ & Y3). exact (conj Y1 (conj (Hpoff y Hy) Y3)). }
assert (NPF : forall y, f <= y < f + 424 -> ~ Y216Spec.planes x y).
{ intros y Hy Hp. destruct (NP y Hp) as (_ & _ & N). apply N. exists pF, nF. cbn [h_A h_L]. split; [exact HinF | lia]. }
assert (CS : forall y, CELLS c f g y -> exists b, mbyte zsegs (h_mem h') y = Some b).
{ intros y [Hy|[Hy|[Hy|Hy]]].
  - destruct (ap_readable (h_mem h') (y - AP) ltac:(lia)) as (b & Hb).
    exists b. replace y with (AP + (y - AP)) by lia. exact Hb.
  - unfold cells_at, tdec_cellsP in Hcells. rewrite Forall_forall in Hcells.
    pose proof (Hcells (c + 140, 4, FMT) ltac:(apply in_or_app; right; left; reflexivity)) as Q. cbv beta iota in Q.
    replace y with (c + 140 + (y - (c + 140))) by lia. exact (fld_some _ 4 (c + 140) FMT (y - (c + 140)) Q ltac:(lia)).
  - replace y with (g + (y - g)) by lia. exact (fld_some _ 4 g 1 (y - g) Hg1 ltac:(lia)).
  - destruct Hy as (o & n & Hin & Hy).
    pose proof fpoff_cover as C. rewrite forallb_forall in C. specialize (C (o, n) Hin). cbv beta iota in C.
    rewrite forallb_forall in C. assert (Hn0 : 0 <= y - f - o < n) by lia.
    specialize (C (Z.to_nat (y - f - o)) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
    apply existsb_exists in C as ([o' n'] & Hin' & Hc). apply andb_prop in Hc as [Hc1 Hc2]. apply Z.leb_le in Hc1. apply Z.ltb_lt in Hc2.
    rewrite <- (fpoff_eq f w0 ht0 x (fun i => ptr_addr (h_L h') (P i)) xs) in Hin'. apply in_app_or in Hin' as [Hin'|[Hin'|[]]].
    + apply in_map_iff in Hin' as ([[a0 n0] v0] & Hq & Hin0). injection Hq as Hq1 Hq2. subst n0.
      unfold cells_at, tdec_cellsP in Hcells. rewrite Forall_forall in Hcells.
      pose proof (Hcells (a0, n', v0) ltac:(apply in_or_app; left; exact Hin0)) as Q. cbv beta iota in Q.
      replace y with (a0 + (y - a0)) by lia. exact (fld_some _ n' a0 v0 (y - a0) Q ltac:(lia)).
    + injection Hin' as <- <-. destruct F276 as (_ & _ & _ & Q).
      unfold noplanes in Hnop. rewrite Forall_forall in Hnop. pose proof (Hnop (f + 276, 4) ltac:(left; reflexivity)) as NQ. cbv beta iota in NQ.
      destruct (fld_some _ 4 (f + 276) _ (y - (f + 276)) Q ltac:(lia)) as (b & Hb). exists b.
      replace (f + 276 + (y - (f + 276))) with y in Hb by lia.
      rewrite (proj1 (SM y ltac:(lia) ltac:(intros [Q1|Q1]; [lia | exact (NQ (y - (f + 276)) ltac:(lia) ltac:(replace (f + 276 + (y - (f + 276))) with y by lia; exact Q1))]))).
      exact Hb. }
set (mem1 := fun wd : word => if in_cellsb E (ok_cells ss) (bv_unsigned wd)
                              then match mbyte zsegs (h_mem h') (bv_unsigned wd) with Some b => Some b | None => m wd end
                              else m wd).
assert (MOUT : forall y, 0 <= y < 2 ^ 64 -> ~ CELLS c f g y -> mem1 (Z_to_bv 64 y) = m (Z_to_bv 64 y)).
{ intros y Hy Hn. unfold mem1. rewrite bv_rt by exact Hy.
  destruct (in_cellsb E (ok_cells ss) y) eqn:Hb; [|reflexivity]. exfalso. apply Hn. apply CI. apply in_cellsb_iff. exact Hb. }
assert (MIN : forall y, 0 <= y < 2 ^ 64 -> CELLS c f g y -> exists b, mbyte zsegs (h_mem h') y = Some b /\ mem1 (Z_to_bv 64 y) = Some b).
{ intros y Hy Hc. destruct (CS y Hc) as (b & Hb). exists b. split; [exact Hb|]. unfold mem1. rewrite bv_rt by exact Hy.
  replace (in_cellsb E (ok_cells ss) y) with true by (symmetry; apply in_cellsb_iff; apply CI; exact Hc). rewrite Hb. reflexivity. }
assert (CRNG : forall y, CELLS c f g y -> 0 <= y < 2 ^ 64).
{ intros y [Hy|[Hy|[Hy|Hy]]]; [unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec.ALLOC_PIXELS_G in *; cbn in Hy; lia | lia | lia | apply framec_rng in Hy; lia]. }
assert (WR1 : forall y, 0 <= y < 2 ^ 64 -> writable_at zsegs m y -> writable_at zsegs mem1 y).
{ intros y Hy Hw. destruct (classic (CELLS c f g y)) as [Hc|Hc].
  - destruct (MIN y Hy Hc) as (b & _ & Hb). exact (wr_some _ _ _ Hb).
  - exact (proj1 (proj2 (mbyte_of_eq m mem1 y (MOUT y Hy Hc))) Hw). }
(* a block byte of the call is below the ceiling and not an image byte *)
assert (BLK : forall q n i, In (q, n) (user_blocks A) -> 0 <= i < n -> 4096 <= ptr_addr L q + i < alloc_ceiling /\ ~ in_img B (ptr_addr L q + i)).
{ intros q n i Hq Hi. pose proof (mr_blocks B MR LAWS L A m md q n i HMR Hq Hi) as (_ & Q1 & Q2 & _).
  split; [lia | exact (ax_blocks_img AXr L A m md q n i HMR Hq Hi)]. }
assert (FRM : forall y, f <= y < f + 424 -> 4096 <= y < alloc_ceiling /\ ~ in_img B y /\ ~ owned B L A y).
{ intros y Hy. pose proof (BLK pF nF (y - ptr_addr L pF) HinF ltac:(lia)) as (Q1 & Q2). replace (ptr_addr L pF + (y - ptr_addr L pF)) with y in Q1, Q2 by lia.
  pose proof (mr_blocks B MR LAWS L A m md pF nF (y - ptr_addr L pF) HMR HinF ltac:(lia)) as (_ & _ & _ & Q3).
  replace (ptr_addr L pF + (y - ptr_addr L pF)) with y in Q3 by lia. exact (conj Q1 (conj Q2 Q3)). }
assert (CTX : forall y, c + 140 <= y < c + 144 -> 4096 <= y < alloc_ceiling /\ ~ in_img B y /\ ~ owned B L A y).
{ intros y Hy. pose proof (BLK pC nC (y - ptr_addr L pC) HinC ltac:(lia)) as (Q1 & Q2). replace (ptr_addr L pC + (y - ptr_addr L pC)) with y in Q1, Q2 by lia.
  pose proof (mr_blocks B MR LAWS L A m md pC nC (y - ptr_addr L pC) HMR HinC ltac:(lia)) as (_ & _ & _ & Q3).
  replace (ptr_addr L pC + (y - ptr_addr L pC)) with y in Q3 by lia. exact (conj Q1 (conj Q2 Q3)). }
exists mem1. split; [|split; [|split; [|split]]].
- (* the pattern *)
  destruct (patsK_ok E m mem1 (ss_mem ss) (ok_cells ss) pat HM Epat Hwf) as (HM1 & _).
  + intros y Hy Hn. assert (Hc : ~ CELLS c f g y) by (intros Q; apply Hn; apply CI; exact Q).
    exact (proj1 (mbyte_of_eq m mem1 y (MOUT y Hy Hc))).
  + exact WR1.
  + unfold ok_cells. rewrite R10, R11, R12. cbn. repeat constructor.
  + exact HM1.
- (* outside the windows *)
  intros y Hy Hn. assert (Hc : ~ CELLS c f g y) by (intros Q; apply Hn; apply Hwr; apply CI; exact Q).
  exact (mbyte_of_eq m mem1 y (MOUT y Hy Hc)).
- exact WR1.
- (* an allocator memory *)
  apply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216.Y216Impl0.MR_after API AXr L A m mem1 md (CELLS c f g) HMR).
  + intros y. apply classic.
  + intros wd Hn. rewrite <- (Z_to_bv_bv_unsigned 64 wd). apply MOUT; [apply bv_unsigned_in_range | exact Hn].
  + intros y [Hy|[Hy|[Hy|Hy]]].
    * apply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.plain_not_owned API AXr L A m md y HMR).
      -- replace y with (AP + (y - AP)) by lia. apply codec_ALLOC_img. lia.
      -- unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.ctxX. replace y with (AP + (y - AP)) by lia. apply codec_ALLOC_ctx. lia.
      -- replace y with (AP + (y - AP)) by lia. apply codec_ALLOC_static. lia.
    * exact (proj2 (proj2 (CTX y Hy))).
    * intros Ho. pose proof (mr_owned_low B MR LAWS L A m md y HMR Ho). lia.
    * exact (proj2 (proj2 (FRM y (framec_rng f y Hy)))).
  + intros y Hy _. destruct (MIN y (CRNG y Hy) Hy) as (b & _ & Hb). exact (wr_some _ _ _ Hb).
- (* the returned view frames mem1 *)
  pose proof Hfr as (HWg & HBg & Hpa & Hvm & Hfr1 & Hfr2). cbn [h_A h_L h_md h_mem] in HWg, HBg, Hpa, Hvm, Hfr1, Hfr2.
  unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.hframe_nl. cbn [h_A h_L h_md h_mem].
  rewrite SA, SL, Smd.
  split; [exact HWg|]. split; [exact HBg|]. split; [exact Hpa|]. split; [exact Hvm|]. split.
  + intros y Hy No No' _ _.
    assert (Ry : 0 <= y < 2 ^ 64) by (destruct Hy as [Hy|Hy]; [lia | pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0i.src0_img_range y Hy); lia]).
    destruct (classic (CELLS c f g y)) as [Hc|Hc].
    * destruct (MIN y Ry Hc) as (b & Hb & Hm1). rewrite Hb, (mbyte_some_raw _ _ _ Hm1). split; [reflexivity|].
      split; intros _; [|exact (wr_some _ _ _ Hm1)].
      destruct Hc as [Hc|[Hc|[Hc|Hc]]].
      -- exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbSok3.ap_w (h_mem h') y Hc).
      -- exfalso. destruct (CTX y Hc) as (Q1 & Q2 & _). destruct Hy; [lia | exact (Q2 H)].
      -- replace y with (g + (y - g)) by lia. apply HGW. lia.
      -- exfalso. destruct (FRM y (framec_rng f y Hc)) as (Q1 & Q2 & _). destruct Hy; [lia | exact (Q2 H)].
    * destruct (mbyte_of_eq m mem1 y (MOUT y Ry Hc)) as [M1 M2]. rewrite M1.
      assert (Npl : ~ (g <= y < g + 4 \/ Y216Spec.planes x y)).
      { intros [Q|Q]; [apply Hc; right; right; left; exact Q|]. destruct (NP y Q) as (Q1 & Q2 & _). destruct Hy; [lia | exact (Q2 H)]. }
      destruct (SM y Ry Npl) as [S1 S2]. rewrite S1.
      assert (Nfp : ~ GBfp_e2 (c, f) y).
      { intros Q. destruct (framec_w2 c f y Q) as [Q'|[Q'|[Q'|Q']]]; [apply Hc; right; right; right; exact Q' | | apply Hc; right; left; exact Q' | apply Hc; left; exact Q'].
        destruct (FRM y ltac:(lia)) as (Q1 & Q2 & _). destruct Hy; [lia | exact (Q2 H)]. }
      destruct (Hfr1 y Hy No No' (fun F => F) Nfp) as [T1 T2]. rewrite T1.
      split; [reflexivity|]. rewrite <- M2, T2. exact S2.
  + intros q n i Hq Hq' Hi _.
    pose proof (BLK q n i Hq Hi) as (Rq & Nq). set (y := ptr_addr L q + i) in *.
    destruct (classic (CELLS c f g y)) as [Hc|Hc].
    * destruct (MIN y ltac:(lia) Hc) as (b & Hb & Hm1). rewrite Hb, (mbyte_some_raw _ _ _ Hm1). reflexivity.
    * rewrite (proj1 (mbyte_of_eq m mem1 y (MOUT y ltac:(lia) Hc))).
      assert (Npl : ~ (g <= y < g + 4 \/ Y216Spec.planes x y)).
      { intros [Q|Q]; [lia|]. destruct (NP y Q) as (_ & _ & Q3). apply Q3. exists q, n. cbn [h_A h_L]. split; [exact Hq | unfold y; lia]. }
      rewrite (proj1 (SM y ltac:(lia) Npl)).
      destruct (classic (GBfp_e2 (c, f) y)) as [Q|Q].
      -- destruct (framec_w2 c f y Q) as [Q'|[Q'|[Q'|Q']]];
           [exfalso; apply Hc; right; right; right; exact Q' | | exfalso; apply Hc; right; left; exact Q' | exfalso; apply Hc; left; exact Q'].
         unfold copied in Hcop. rewrite Forall_forall in Hcop.
         destruct (Hcop (f + 120, f + 120, 4) ltac:(do 8 right; left; reflexivity)) as (v & (_ & _ & _ & V1) & (_ & _ & _ & V2)).
         pose proof (V1 (Z.to_nat (y - (f + 120))) ltac:(lia)) as W1. pose proof (V2 (Z.to_nat (y - (f + 120))) ltac:(lia)) as W2.
         rewrite Z2Nat.id in W1, W2 by lia. replace (f + 120 + (y - (f + 120))) with y in W1, W2 by lia.
         cbn [h_mem] in W1. rewrite W1, W2. reflexivity.
      -- exact (Hfr2 q n i Hq Hq' Hi Q).
Qed.
(* Part 2 (EXT8CK): the extension clause of SiteAlloc.as_ok for NC_tokK disc, with as_ok's premises *)
Definition EXT8CK (disc : bool) : Prop :=
  forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a,
  InvLW API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k ->
  ss_pc ss = PC ->
  sr_get (ss_regs ss) 2 = SOff 0 sp -> spZ (ms_regs ms) = bv_unsigned (ew E 0) + sp ->
  zs_chk (a_z (NC_tokK disc)) ss gs k = true ->
  Gc E ss ms md L A gs k a -> fc_pre (to_fc API S) (cstate ms md L A) a ->
  forall h' r, c_ok DD disc (HS L A (ms_mem ms) md) a h' r ->
      forall (E1 : env) (mem' : word -> option byte),
        let P1 := map snd (z_l1 (sc_stk S) (a_z (NC_tokK disc)) ss sp) in
        env_agree k E E1 -> mem_ok zsegs E1 mem' P1 -> facts_ok E1 (ss_facts ss) -> stack_anchored E1 (ss_facts ss) ->
        MR (h_L h') (h_A h') mem' (h_md h') ->
        (forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B (sc_stk S) (ms_regs ms) x ->
           mbyte zsegs (h_mem h') x = mbyte zsegs mem' x) ->
        exists E2, env_agree (k + KSTEP) E1 E2 /\
          mem_ok zsegs E2 mem' (a_fin (NC_tokK disc) ss k P1) /\ facts_ok E2 (a_facts (NC_tokK disc) ss k) /\
          stack_anchored E2 (a_facts (NC_tokK disc) ss k) /\
          (forall a0 s0, In (a0, s0) (gbx E2 (a_new (NC_tokK disc) ss k)) ->
             (k + KSTEP <= a0 < k + KSTEP + a_step (NC_tokK disc))%nat /\ 0 < s0 /\
             exists p, In (p, s0) (user_blocks (h_A h')) /\ ptr_addr (h_L h') p = bv_unsigned (ew E2 a0) /\
                       ~ In p (map fst (user_blocks A))) /\
          NoDup (map fst (gbx E2 (a_new (NC_tokK disc) ss k))) /\
          (forall a1 s1 a2 s2, In (a1, s1) (gbx E2 (a_new (NC_tokK disc) ss k)) -> In (a2, s2) (gbx E2 (a_new (NC_tokK disc) ss k)) ->
             a1 <> a2 -> bv_unsigned (ew E2 a1) <> bv_unsigned (ew E2 a2)) /\
          (forall x, in_wrange E2 (a_fin (NC_tokK disc) ss k P1) x -> in_wrange E1 P1 x \/ gblkL E2 (gbx E2 (a_new (NC_tokK disc) ss k)) x).

(* OK_MEM from its two parts: MEM7CK (proved) and EXT8CK *)
Theorem OK_MEMCK_of_ext : forall disc, EXT8CK disc -> OK_MEMCK disc.
Proof.
intros disc HX E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a HIW Hpc Hsp2 Hsp Hck HG Hfpre h' r Hcase.
destruct (mem7cK disc E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a HIW Hpc Hsp2 Hsp Hck HG Hfpre h' r Hcase)
  as (mem1 & H1 & H2 & H3 & H4 & H5).
exists mem1. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
exact (HX E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a HIW Hpc Hsp2 Hsp Hck HG Hfpre h' r Hcase).
Qed.
(* ---- CDecExtK.v body (CLJR installed text, substituted by scripts/lift.py) ---- *)
(* CDecExtK (runs/cljr-ck, 2026-11-24): CDecExt.ext8c for NC_tokK (kept pattern cok_P1K (NC_tok0K disc): the pre-cut pattern) *)
(* ---- from in-progress-proofs/ffmpeg-targa-main/theories/Codec/BigD/Dec6Ext.v lines 256-825 ---- *)

Local Ltac clia := repeat match goal with H : _ |- _ => clear H end; lia.
Local Ltac inl := cbn [buf_cells ref_cells app]; repeat (first [apply in_eq | apply in_cons]).
Local Ltac aeq := unfold ZERO12VRules.aD, ZERO12VRules.aB, ZERO12VRules.aR, ZERO12VRules.aS, ZERO12VRules.aL, ZERO12VRules.aF, ZERO12VRules.aX; clia.
Local Ltac inl0 := repeat (first [apply in_eq | apply in_cons]).
Local Ltac mcase Hin U72 USZ V j i := apply pair_equal_spec in Hin as [<- <-]; exists j, i;
    split; [first [unfold ZERO12VRules.aF, ZERO12VRules.aR, ZERO12VRules.aB, ZERO12VRules.aD; clia | match goal with |- ?G => fail 1 "s1" G end]|];
    split; [first [clia | fail 1 "s2"]|]; split; [first [clia | fail 1 "s3"]|]; split; [first [reflexivity | match goal with |- ?G => fail 1 "s4" G end]|];
    split; [first [first [rewrite U72 by clia | rewrite USZ by clia]; reflexivity | match goal with |- ?G => fail 1 "s5" G end]|];
    reflexivity.
Theorem ext8cK : forall disc, EXT8CK disc.
Proof.
intros disc E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a HIW Hpc Hsp2 Hsp Hck HG Hfpre h' r Hcase E1 mem' P1 HA1 HM1 HF1 HSA1 HMR' Hoff.
pose proof HIW as (((HSt & HSA & HMR & HW & HB & HH) & Hid) & _).
pose proof HSt as (_ & _ & _ & _ & _ & _ & Hregs & HM & HGf).
cbn [a_z Canon.DecCanon.NC_tokK Canon.DecCanon.wrap_extraK Canon.DecCanon.NC_tok0K cok_chkK zs_chk] in Hck. unfold cok_chkK in Hck.
repeat rewrite andb_true_iff in Hck. destruct Hck as ((((((Hadp & Hsar) & Hwf) & Hpt) & Htd) & Hrs) & Hx4).
unfold Canon.DecCanon.cok_extraK in Hx4. repeat rewrite andb_true_iff in Hx4. destruct Hx4 as (((SSA & MAL) & OPTR) & BSEP).
assert (Ezsp : zsp ss = sp) by (unfold zsp; rewrite Hsp2; reflexivity).
assert (Ezm : zs_mem (a_z (NC_tokK disc)) ss = zs_mem (a_z (NC_tok0K disc)) ss) by (cbn [a_z Canon.DecCanon.NC_tokK Canon.DecCanon.wrap_extraK Canon.DecCanon.NC_tok0K cok_chkK zs_mem]; reflexivity).
assert (EP1 : P1 = cok_P1K (NC_tok0K disc) ss).
{ subst P1. unfold Canon.DecCanon.cok_P1K, z_l1. rewrite Ezsp, Ezm, HSTK. reflexivity. }
clearbody P1. subst P1.
assert (SSA' := SSA). unfold ss_atoms_lt in SSA'. repeat rewrite andb_true_iff in SSA'. destruct SSA' as (((RAL & MAL0) & FAL) & _).
destruct (adapter_shape ss gs Hadp) as (bc & oc & bF & oF & og & bp & op & R10 & R11 & R12 & R13).
assert (Abc : (bc < k)%nat) by (pose proof (sr_get_atoms k _ 10%bv RAL) as Q; change (sr_get (ss_regs ss) 10%bv) with (sr_get (ss_regs ss) 10) in Q; rewrite R10 in Q; cbn [sv_atoms_lt] in Q; apply Nat.ltb_lt in Q; exact Q).
assert (AbF : (bF < k)%nat) by (pose proof (sr_get_atoms k _ 11%bv RAL) as Q; change (sr_get (ss_regs ss) 11%bv) with (sr_get (ss_regs ss) 11) in Q; rewrite R11 in Q; cbn [sv_atoms_lt] in Q; apply Nat.ltb_lt in Q; exact Q).
assert (Ab0 : (0 < k)%nat) by (pose proof (sr_get_atoms k _ 12%bv RAL) as Q; change (sr_get (ss_regs ss) 12%bv) with (sr_get (ss_regs ss) 12) in Q; rewrite R12 in Q; cbn [sv_atoms_lt] in Q; apply Nat.ltb_lt in Q; exact Q).
destruct a as [[[[[[[c f] g] p] sz] w] ht] d]. destruct HG as (Ec & Ef & Eg & Ep).
assert (Pc : c = (base_val E (Some bc) + oc) mod 2 ^ 64).
{ rewrite Ec, (Hregs 10%bv). change (sr_get (ss_regs ss) 10%bv) with (sr_get (ss_regs ss) 10). rewrite R10. exact (ptr_den E (SOff bc oc) (Some bc) oc eq_refl). }
assert (Pf : f = (base_val E (Some bF) + oF) mod 2 ^ 64).
{ rewrite Ef, (Hregs 11%bv). change (sr_get (ss_regs ss) 11%bv) with (sr_get (ss_regs ss) 11). rewrite R11. exact (ptr_den E (SOff bF oF) (Some bF) oF eq_refl). }
assert (Pg : g = (base_val E (Some 0%nat) + og) mod 2 ^ 64).
{ rewrite Eg, (Hregs 12%bv). change (sr_get (ss_regs ss) 12%bv) with (sr_get (ss_regs ss) 12). rewrite R12. exact (ptr_den E (SOff 0 og) (Some 0%nat) og eq_refl). }
destruct Hcase as (Hok & Hdisc). pose proof Hok as Hok'. unfold c_okc in Hok. cbn [dc_GBfp dc_GBX dc_GBok dc_geo dc_ok1 dc_ok2] in Hok.
destruct Hok as (Hw1' & Hh1' & Hnb & Hhuge & Hr & hg & x & Hfr & Hkb & Hgb & Hfresh & (Hok5 & Hpoff & Hpch & Hlp) & Hsame & Hg1 & Hgw & _).
pose proof Hfpre as (Habi & Hfp & Hpre). cbn [to_fc fc_pre hs cstate s_L s_A s_mem s_md s_regs] in Habi, Hfp, Hpre. apply PREV in Hpre.
unfold cpre in Hpre.
destruct Hpre as (Hw & Hh & Rd & Hd8 & Hsz4 & Rsz & Hgr & D1 & D2 & D3 & Hc0 & Hp0 & Hc1 & Hd0 & Hdb &
  Hnfp & Hinit & Hlog & Hgbp & Hgc & Hg47 & Hinb & Hf0 & Hf1 & Hfb & _).
pose proof (dims_g_rng _ _ Rd) as (Rw & Rh).
destruct Hgbp as ((pF & nF & HinF & HFb1 & HFb2) & (pC & nC & HinC & HCb1 & HCb2)).
cbn [hs cstate s_L s_A s_mem s_md h_A h_L] in HinF, HFb1, HFb2, HinC, HCb1, HCb2.
pose proof Hok5 as ((Hge & Hex) & _ & _).
pose proof (GBok_eP_hsame _ (c, f) hg h' x g Hgc Hsame Hge) as Hge'.
destruct Hge' as (Pb & szs & xs & w0 & ht0 & Hw0 & Hh0 & _ & _ & Hblk & Hszs & Eg0 & Eg1 & Eg2 & Hcells & Hsafe).
destruct Hex as (avci & lpp & fl & pfl & s & w1 & ht1 & Favci & Flpp & Ffl & Fpfl & Fw1 & Fh1 & Fs & F276 & Hcop & Hsar1 & Hsar2 & _).
pose proof Hsame as (SL & SA & Smd & SM).
pose proof Hfr as (HWg & HBg & Hpa & Hvm & Hfr1 & Hfr2). cbn [h_A h_L h_md h_mem] in HWg, HBg, Hpa, Hvm, Hfr1, Hfr2.
pose proof (GEOV _ _ _ _ _ _ Hgb) as (_ & _ & _ & _ & _ & _ & Gl0 & Gl1 & Gl2 & Gl0b & Gd0 & Gd1 & Gd2 & Ge0 & Ge1 & Ge2 & Grow & _ & _ & _ & Gdj01 & Gdj02 & Gdj12 & Rw1 & Rh1 & _).
assert (Gl0u : gl0 x < 2 ^ 31) by nia. pose proof (conj Gl0 Gl0u) as Gl0c. clear Gl0 Gl0b Gl0u. rename Gl0c into Gl0.
pose proof YM05.alloc_ceiling_val as ACV.
destruct Habi as (_ & _ & (_ & _ & _ & _ & _ & Hspc & _)). rewrite HSTK in Hspc, Hfp. cbn [s_regs cstate] in Hspc, Hfp.
rewrite HSTK in Hoff.
(* bytes of mem' against the returned view *)
assert (AGR_low : forall y, 0 <= y < alloc_ceiling -> ~ in_img B y -> mbyte zsegs mem' y = mbyte zsegs (h_mem h') y).
{ clear - Hoff Hspc ACV. intros y Hy Hi. symmetry. apply Hoff; [lia|]. intros S0. hnf in S0. destruct S0 as [S1|S1]; [lia|]. exact (Hi (errno_img y S1)). }
assert (AGR_g : forall y, g <= y < g + 4 -> mbyte zsegs mem' y = mbyte zsegs (h_mem h') y).
{ clear - Hoff Hfp Hgc Hg47 ACV FPV. intros y Hy. symmetry. apply Hoff; [lia|]. apply (Hfp y). apply FPV. left. left. exact Hy. }
assert (FRM : forall y, f <= y < f + 424 -> 0 <= y < alloc_ceiling /\ ~ in_img B y).
{ clear - MR LAWS HMR HinF HFb1 HFb2 ACV. intros y Hy. pose proof (mr_blocks B MR LAWS L A (ms_mem ms) md pF nF (y - ptr_addr L pF) HMR HinF ltac:(lia)) as (_ & Q1 & Q2 & _).
  pose proof (ax_blocks_img AXr L A (ms_mem ms) md pF nF (y - ptr_addr L pF) HMR HinF ltac:(lia)) as Q3.
  replace (ptr_addr L pF + (y - ptr_addr L pF)) with y in Q3 by lia. split; [lia | exact Q3]. }
assert (CTX : forall y, c + 140 <= y < c + 144 -> 0 <= y < alloc_ceiling /\ ~ in_img B y).
{ clear - MR LAWS HMR HinC HCb1 HCb2 ACV. intros y Hy. pose proof (mr_blocks B MR LAWS L A (ms_mem ms) md pC nC (y - ptr_addr L pC) HMR HinC ltac:(lia)) as (_ & Q1 & Q2 & _).
  pose proof (ax_blocks_img AXr L A (ms_mem ms) md pC nC (y - ptr_addr L pC) HMR HinC ltac:(lia)) as Q3.
  replace (ptr_addr L pC + (y - ptr_addr L pC)) with y in Q3 by lia. split; [lia | exact Q3]. }
assert (NBLK : forall q n i, In (q, n) (user_blocks (h_A h')) -> 0 <= i < n ->
  0 <= ptr_addr (h_L h') q + i < alloc_ceiling /\ ~ in_img B (ptr_addr (h_L h') q + i)).
{ intros q n i Hq Hi. pose proof (mr_blocks B MR LAWS _ _ _ _ q n i HMR' Hq Hi) as (_ & Q1 & Q2 & _).
  split; [lia | exact (ax_blocks_img AXr _ _ _ _ q n i HMR' Hq Hi)]. }
(* the returned cells *)
set (ad := fun i : nat => ptr_addr (h_L h') (Pb i)) in *.
unfold cells_at, tdec_cellsP, cells_safe in Hcells, Hsafe.
rewrite Forall_app in Hcells, Hsafe. destruct Hcells as (HcF & HcR). destruct Hsafe as (HsF & HsR).
rewrite Forall_map in HcF. rewrite Forall_forall in HcF, HcR, HsR.
assert (C140 : fld h' 4 (c + 140) FMT) by exact (HcR _ (or_introl eq_refl)).
assert (CL : forall t, In t (buf_cells ad szs 0 ++ buf_cells ad szs 1 ++ buf_cells ad szs 2 ++ ref_cells ad) ->
  let '(a0, n0, v0) := t in fld h' n0 a0 v0 /\ forall kk, 0 <= kk < n0 -> ~ Y216Spec.planes x (a0 + kk)).
{ intros [[a0 n0] v0] Ht. split; [exact (HcR _ (or_intror Ht))|]. exact (proj2 (proj2 (proj2 (HsR _ (or_intror Ht))))). }
clear HcR HsR HsF.
(* the ten blocks *)
assert (BLK : forall i, (i < 10)%nat -> In (Pb i, blen szs i) (user_blocks (h_A h')) /\ 4096 <= ad i /\ ad i + blen szs i <= alloc_ceiling /\ ad i mod 16 = 0 /\ 1 <= blen szs i /\ blen szs i <= 2 ^ 31).
{ intros i Hi. destruct (Hblk i Hi) as (Q & _). pose proof (mr_blocks_range B MR LAWS _ _ _ _ _ _ HMR' Q) as (Q1 & Q2).
  pose proof (mr_blocks_aligned B MR LAWS _ _ _ _ _ _ HMR' Q) as Q3.
  split; [exact Q|]. split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|].
  destruct i as [|[|[|i]]]; cbn [blen]; [pose proof (Hszs 0%nat ltac:(lia)) | pose proof (Hszs 1%nat ltac:(lia)) | pose proof (Hszs 2%nat ltac:(lia)) |]; try lia.
  do 7 (destruct i as [|i]; [cbn; lia|]). lia. }
change (ptr_addr (h_L h') (Pb 0%nat)) with (ad 0%nat) in Eg0. change (ptr_addr (h_L h') (Pb 1%nat)) with (ad 1%nat) in Eg1.
change (ptr_addr (h_L h') (Pb 2%nat)) with (ad 2%nat) in Eg2.
set (BC := buf_cells ad szs 0 ++ buf_cells ad szs 1 ++ buf_cells ad szs 2 ++ ref_cells ad) in CL.
assert (FCi : forall i, (3 <= i < 10)%nat -> In (ad i, 8, if Nat.eqb i 9 then 1 else ad (i - 3)%nat) BC).
{ intros i Hi. unfold BC. do 3 (destruct i as [|i]; [lia|]). do 7 (destruct i as [|i]; [cbn [Nat.eqb Nat.sub]; inl|]). lia. }
assert (FC : forall i, (3 <= i < 10)%nat -> fld h' 8 (ad i) (if Nat.eqb i 9 then 1 else ad (i - 3)%nat) /\
   forall kk, 0 <= kk < 8 -> ~ Y216Spec.planes x (ad i + kk)) by (intros i Hi; exact (CL _ (FCi i Hi))).
pose (pl := fun (i : nat) (y : Z) => match i with 0%nat => gd0 x <= y < ge0 x | 1%nat => gd1 x <= y < ge1 x | _ => gd2 x <= y < ge2 x end).
assert (DIST : forall i j, (i < 10)%nat -> (j < 10)%nat -> ad i = ad j -> i = j).
{ clear - pl FC BLK Grow Rh1 Rw1 Gl0 Gl1 Gl2 Eg0 Eg1 Eg2 Gdj01 Gdj02 Gdj12 ACV. apply (dist10 ad pl).
  - pose proof (Grow Rh1) as (G0 & G1 & G2).
    pose proof (Z.mul_nonneg_nonneg (gl0 x) (ht - 1) ltac:(lia) ltac:(lia)).
    pose proof (Z.mul_nonneg_nonneg (gl1 x) (ht - 1) ltac:(lia) ltac:(lia)).
    pose proof (Z.mul_nonneg_nonneg (gl2 x) (ht - 1) ltac:(lia) ltac:(lia)).
    intros i Hi. destruct i as [|[|[|i]]]; cbn [pl]; [rewrite <- Eg0 | rewrite <- Eg1 | rewrite <- Eg2 | lia]; lia.
  - intros i j y Hi Hj Hne Hy1 Hy2. destruct i as [|[|[|i]]]; destruct j as [|[|[|j]]]; cbn [pl] in Hy1, Hy2; try lia.
  - intros i j Hi Hj Hp. destruct (FC i Hi) as (_ & N). apply (N 0 ltac:(lia)). rewrite Z.add_0_r. unfold Y216Spec.planes.
    destruct j as [|[|[|j]]]; cbn [pl] in Hp; [left | right; left | right; right | lia]; exact Hp.
  - intros i j Hi Hj E'. destruct (FC i ltac:(lia)) as (Fi & _). destruct (FC j ltac:(lia)) as (Fj & _).
    replace (Nat.eqb i 9) with false in Fi by (symmetry; apply Nat.eqb_neq; lia).
    replace (Nat.eqb j 9) with false in Fj by (symmetry; apply Nat.eqb_neq; lia).
    rewrite E' in Fi. pose proof (BLK (i - 3)%nat ltac:(lia)) as (_ & Bi1 & Bi2 & _ & Bi3 & _). pose proof (BLK (j - 3)%nat ltac:(lia)) as (_ & Bj1 & Bj2 & _ & Bj3 & _).
    exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbG2d.h8_inj h' (ad j) (ad (i - 3)%nat) (ad (j - 3)%nat) Fi Fj ltac:(lia) ltac:(lia)).
  - intros j Hj E'. destruct (FC 9%nat ltac:(lia)) as (F9 & _). destruct (FC j ltac:(lia)) as (Fj & _).
    replace (Nat.eqb j 9) with false in Fj by (symmetry; apply Nat.eqb_neq; lia). cbn [Nat.eqb] in F9.
    rewrite E' in F9. pose proof (BLK (j - 3)%nat ltac:(lia)) as (_ & Bj1 & Bj2 & _ & Bj3 & _).
    pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbG2d.h8_inj h' (ad j) 1 (ad (j - 3)%nat) F9 Fj ltac:(lia) ltac:(lia)). lia. }
(* the new environment *)
set (vals := vals10 ad szs x (xs 2%nat mod 2 ^ 64) w ht).
set (E2 := ext_env E1 (k + KSTEP) vals).
assert (VR : forall j, 0 <= vals j < 2 ^ 64).
{ assert (BB : forall i, (i < 10)%nat -> 0 <= ad i < 2 ^ 64) by (intros i Hi; pose proof (BLK i Hi) as (_ & Q1 & Q2 & _ & Q3 & _); clear - Q1 Q2 Q3 ACV; lia).
  pose proof (Z.mod_pos_bound (xs 2%nat) (2 ^ 64) ltac:(clia)) as X2.
  pose proof (Hszs 0%nat ltac:(clia)) as S0. pose proof (Hszs 1%nat ltac:(clia)) as S1. pose proof (Hszs 2%nat ltac:(clia)) as S2.
  clear - BB X2 S0 S1 S2 Gl0 Gl1 Gl2 Rw Rh. intros j. unfold vals, vals10.
  do 21 (destruct j as [|j]; [first [apply BB; clia | lia]|]). lia. }
assert (UA : forall j, bv_unsigned (ew E2 (k + KSTEP + j)) = vals j) by (intros j; exact (ext_newu E1 (k + KSTEP) vals j (VR j))).
assert (AGE2 : env_agree (k + KSTEP) E1 E2) by exact (ext_agree E1 (k + KSTEP) vals).
assert (AGE : env_agree k E E2).
{ destruct HA1 as [HA1a HA1b]. destruct AGE2 as [HA2a HA2b]. split; [|congruence]. intros n Hn. rewrite (HA2a n ltac:(lia)). exact (HA1a n Hn). }
(* the ghost entries *)
assert (NOTOLD : forall i, (i < 10)%nat -> ~ In (Pb i) (map fst (user_blocks A))).
{ intros i Hi Hin. apply in_map_iff in Hin as ([q s'] & Eq & Hq). cbn [fst] in Eq. subst q.
  pose proof (Hkb _ Hq) as Hq'. rewrite <- SA in Hq'. destruct (Hblk i Hi) as (Hn & Hno).
  pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YO10.user_block_ptrs_NoDup _ (eq_ind _ (fun A' => WF A') HWg _ (eq_sym SA))) as ND.
  pose proof (nodup_fst_uniqL _ _ _ _ ND Hq' Hn) as Es. subst s'. exact (Hno Hq). }
assert (MEMN : forall a0 s0, In (a0, s0) (gbx E2 (new_gs k)) -> exists j i, a0 = (k + KSTEP + j)%nat /\ (j < 16)%nat /\ (i < 10)%nat /\
   vals j = ad i /\ s0 = blen szs i /\ j = bix i).
{ assert (U72 : forall z, 0 <= z < 2 ^ 64 -> U E2 (SLit z) = z) by (intros z Hz; unfold U; rewrite slit_u; apply Z.mod_small; exact Hz).
  assert (USZ : forall t, (t < 3)%nat -> U E2 (P (ZERO12VRules.aS k t)) = szs t).
  { intros t Ht. unfold U, P, ZERO12VRules.aS. rewrite soff_u, Z.add_0_r. replace (k + KSTEP + 3 + t)%nat with (k + KSTEP + (3 + t))%nat by clia.
    rewrite UA. pose proof (Hszs t Ht) as Q. clear - Q Ht. unfold vals, vals10.
    destruct t as [|[|[|t]]]; [| | | lia]; cbn [Nat.add]; apply Z.mod_small; lia. }
  intros a0 s0 Hin. rewrite ?new_gsn_eq in Hin; unfold gbx, new_gs in Hin. cbn [flat_map app map fst snd] in Hin.
  destruct Hin as [Hin|Hin]; [mcase Hin U72 USZ vals 15%nat 9%nat|].
  destruct Hin as [Hin|Hin]; [mcase Hin U72 USZ vals 12%nat 6%nat|]. destruct Hin as [Hin|Hin]; [mcase Hin U72 USZ vals 9%nat 3%nat|]. destruct Hin as [Hin|Hin]; [mcase Hin U72 USZ vals 0%nat 0%nat|].
  destruct Hin as [Hin|Hin]; [mcase Hin U72 USZ vals 13%nat 7%nat|]. destruct Hin as [Hin|Hin]; [mcase Hin U72 USZ vals 10%nat 4%nat|]. destruct Hin as [Hin|Hin]; [mcase Hin U72 USZ vals 1%nat 1%nat|].
  destruct Hin as [Hin|Hin]; [mcase Hin U72 USZ vals 14%nat 8%nat|]. destruct Hin as [Hin|Hin]; [mcase Hin U72 USZ vals 11%nat 5%nat|]. destruct Hin as [Hin|Hin]; [mcase Hin U72 USZ vals 2%nat 2%nat|].
  destruct Hin. }
assert (FIN : mem_ok zsegs E2 mem' (cok_fin true (Some disc) ss k (cok_P1K (NC_tok0K disc) ss)) /\
  forall y, in_wrange E2 (cok_fin true (Some disc) ss k (cok_P1K (NC_tok0K disc) ss)) y -> in_wrange E1 (cok_P1K (NC_tok0K disc) ss) y \/ gblkL E2 (gbx E2 (new_gs k)) y).
{ assert (AGk : env_agree k E1 E2) by (destruct AGE2 as [Q1 Q2]; split; [intros n Hn; apply Q1; clear - Hn; lia | exact Q2]).
  assert (MP1 : mem_ok zsegs E2 mem' (cok_P1K (NC_tok0K disc) ss)) by exact (mem_ok_agree zsegs k E1 E2 mem' _ AGk MAL HM1).
  assert (FALL : mem_ok zsegs E2 mem' (cok_P1K (NC_tok0K disc) ss) /\ forall y, in_wrange E2 (cok_P1K (NC_tok0K disc) ss) y -> in_wrange E1 (cok_P1K (NC_tok0K disc) ss) y \/ gblkL E2 (gbx E2 (new_gs k)) y).
  { split; [exact MP1|]. intros y Hy. left. exact (in_wrange_agree k E1 E2 _ y AGk MAL Hy). }
  unfold Canon.DecCanon.cok_fin. rewrite R10, R11, R12, R13. cbn [sv_ptr]. cbv beta iota zeta. rewrite ?buf_regionsn_eq.
  destruct (val_at (ss_mem ss) (Some bc) (oc + 112)) as [wt|]; [|exact FALL].
  destruct (val_at (ss_mem ss) (Some bc) (oc + 116)) as [htt|]; [|exact FALL].
  destruct (val_at (ss_mem ss) (Some bc) (oc + 40)) as [avt|] eqn:Vav; [|exact FALL].
  destruct (val_at (ss_mem ss) (Some bF) (oF + 276)) as [flt|] eqn:Vfl; [|exact FALL].
  destruct (sv_ptr avt) as [[bi oi]|] eqn:Pav; [|exact FALL].
  destruct (val_at (ss_mem ss) bi (oi + 56)) as [lpt|] eqn:Vlp; [|exact FALL].
  destruct (sv_ptr lpt) as [[bl ol]|] eqn:Plp; [|exact FALL].
  match goal with |- context [lookups (ss_mem ss) ?l] => destruct (lookups (ss_mem ss) l) as [cprops|] eqn:Hlk; [|exact FALL] end.
  destruct (val_atn (ss_mem ss) bl (ol + 40) 4) as [pft|] eqn:Vpf; [|exact FALL].
  match goal with |- context [sstore (cok_P1K (NC_tok0K disc) ss) ?b ?o ?z ?v] => destruct (sstore (cok_P1K (NC_tok0K disc) ss) b o z v) as [m2|] eqn:S2; [|exact FALL] end.
  match goal with |- context [stores m2 ?b ?l] => destruct (stores m2 b l) as [m3|] eqn:S3; [|exact FALL] end.
  match goal with |- context [sstore m3 ?b ?o ?z ?v] => destruct (sstore m3 b o z v) as [m4|] eqn:S4; [|exact FALL] end.
  assert (BEn : forall n, (n < k)%nat -> base_val E2 (Some n) = base_val E (Some n)) by (intros n Hn; cbn [base_val]; rewrite (proj1 AGE n Hn); reflexivity).
  assert (WF' : forall o t, mbyte zsegs mem' (base_val E2 (Some bF) + (oF + o) + t) = mbyte zsegs mem' (f + o + t)).
  { intros o t. rewrite (BEn bF AbF). replace (base_val E (Some bF) + (oF + o) + t) with (base_val E (Some bF) + oF + (o + t)) by ring.
    rewrite (mb_wrap _ _ _ f (o + t)) by (rewrite Pf, Z.mod_mod by lia; reflexivity). f_equal; ring. }
  assert (WC : forall t, mbyte zsegs mem' (base_val E2 (Some bc) + (oc + 140) + t) = mbyte zsegs mem' (c + 140 + t)).
  { intros t. rewrite (BEn bc Abc). replace (base_val E (Some bc) + (oc + 140) + t) with (base_val E (Some bc) + oc + (140 + t)) by ring.
    rewrite (mb_wrap _ _ _ c (140 + t)) by (rewrite Pc, Z.mod_mod by lia; reflexivity). f_equal; ring. }
  assert (WG : forall t, mbyte zsegs mem' (base_val E2 (Some 0%nat) + og + t) = mbyte zsegs mem' (g + t)).
  { intros t. rewrite (BEn 0%nat Ab0). rewrite (mb_wrap _ _ _ g t) by (rewrite Pg, Z.mod_mod by lia; reflexivity). reflexivity. }
  assert (UJ : forall n j o, n = (k + KSTEP + j)%nat -> bv_unsigned (sv_denot E2 (SOff n o)) = (vals j + o) mod 2 ^ 64).
  { intros n j o ->. rewrite soff_u, UA. reflexivity. }
  assert (EW : w0 mod 2 ^ 32 = w mod 2 ^ 32) by exact (fld4_inj' (ms_mem ms) (c + 112) w0 w Hw0 Hw).
  assert (EH : ht0 mod 2 ^ 32 = ht mod 2 ^ 32) by exact (fld4_inj' (ms_mem ms) (c + 116) ht0 ht Hh0 Hh).
  assert (FCH : forall o (n : nat) V v, In (o, Z.of_nat n, V) (frame_postP f w0 ht0 x ad xs) -> (n = 4 \/ n = 8)%nat ->
     bv_unsigned (sv_denot E2 v) mod 2 ^ (8 * Z.of_nat n) = V mod 2 ^ (8 * Z.of_nat n) ->
     chunk_ok zsegs E2 mem' (base_val E2 (Some bF)) (mkChunk (oF + o) (CVal (N.of_nat n) v))).
  { intros o n V v Hin Hn Hc. destruct (fp_rng _ _ _ _ _ _ _ _ _ Hin) as (R1 & R2 & _). pose proof (HcF _ Hin) as F. cbn beta iota in F.
    unfold fld in F. rewrite Nat2Z.id in F.
    apply (cell_chunk _ _ _ _ n _ V Hn); [|exact Hc]. intros kk Hk. rewrite WF'.
    assert (Rk : f <= f + o + Z.of_nat kk < f + 424) by (clear - R1 R2 Hk; lia).
    destruct (FRM _ Rk) as (Q1 & Q2). rewrite (AGR_low _ Q1 Q2). exact (F kk Hk). }
  (* the source cells of the looked-up values *)
  assert (VB8 : forall b o v a, val_atn (ss_mem ss) b o 8 = Some v -> a mod 2 ^ 64 = (base_val E b + o) mod 2 ^ 64 ->
     fld8 (ms_mem ms) a (bv_unsigned (sv_denot E v))).
  { intros b o v a Hv Ha kk Hk. rewrite (mbyte_wrap _ (a + Z.of_nat kk) (base_val E b + o + Z.of_nat kk)) by (rewrite Z.add_mod, Ha, <- Z.add_mod by lia; reflexivity).
    rewrite (val_atn_sound E (ms_mem ms) (ss_mem ss) b o 8 v HM Hv ltac:(lia) (Z.of_nat kk) ltac:(clear - Hk; lia)).
    f_equal. symmetry. apply le_byte_of_word. exact Hk. }
  unfold cok_ptr in OPTR. rewrite R10 in OPTR. cbn [sv_ptr] in OPTR. rewrite Vav, Pav, Vlp in OPTR. apply andb_prop in OPTR as [O1 O2].
  destruct (val_atn (ss_mem ss) (Some bc) (oc + 40) 8) as [avt'|] eqn:Vav8; [|discriminate O1]. cbn [osv_eqb] in O1. apply sv_eqb_eq in O1. subst avt'.
  destruct (val_atn (ss_mem ss) bi (oi + 56) 8) as [lpt'|] eqn:Vlp8; [|discriminate O2]. cbn [osv_eqb] in O2. apply sv_eqb_eq in O2. subst lpt'.
  assert (SRCc : forall t, (c + t) mod 2 ^ 64 = (base_val E (Some bc) + (oc + t)) mod 2 ^ 64).
  { intros t. rewrite Pc, Z.add_mod_idemp_l by lia. f_equal. ring. }
  assert (AVC : avci mod 2 ^ 64 = (base_val E bi + oi) mod 2 ^ 64).
  { pose proof (VB8 _ _ _ (c + 40) Vav8 (SRCc 40)) as Q. destruct Favci as (_ & _ & _ & Fa).
    rewrite (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbG2d.fld8_inj _ _ _ _ Fa Q), (ptr_den E avt bi oi Pav), Z.mod_mod by lia. reflexivity. }
  assert (LPC : lpp mod 2 ^ 64 = (base_val E bl + ol) mod 2 ^ 64).
  { assert (Q0 : (avci + 56) mod 2 ^ 64 = (base_val E bi + (oi + 56)) mod 2 ^ 64) by (rewrite Z.add_mod, AVC, <- Z.add_mod by lia; f_equal; ring).
    pose proof (VB8 _ _ _ (avci + 56) Vlp8 Q0) as Q. destruct Flpp as (_ & _ & _ & Fl).
    rewrite (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbG2d.fld8_inj _ _ _ _ Fl Q), (ptr_den E lpt bl ol Plp), Z.mod_mod by lia. reflexivity. }
  assert (SRCl : forall t, (lpp + t) mod 2 ^ 64 = (base_val E bl + (ol + t)) mod 2 ^ 64).
  { intros t. rewrite Z.add_mod, LPC, <- Z.add_mod by lia. f_equal. ring. }
  assert (CPR : forall bs os src dst (n : nat) v, val_atn (ss_mem ss) bs os (Z.of_nat n) = Some v -> (0 < n)%nat ->
     src mod 2 ^ 64 = (base_val E bs + os) mod 2 ^ 64 -> 0 <= dst -> dst + Z.of_nat n <= 424 ->
     (exists V, fldL (HS L A (ms_mem ms) md) (Z.of_nat n) src V /\ fldL h' (Z.of_nat n) (f + dst) V) ->
     chunk_ok zsegs E2 mem' (base_val E2 (Some bF)) (mkChunk (oF + dst) (CVal (N.of_nat n) v))).
  { intros bs os src dst n v Hv Hn Hs Hdd1 Hdd2 (V & (_ & _ & _ & F1) & (_ & _ & _ & F2)).
    apply chunk_bytes. intros i Hi. rewrite WF'.
    assert (Rk : f <= f + dst + i < f + 424) by (clear - Hdd1 Hdd2 Hi; lia).
    destruct (FRM _ Rk) as (Q1 & Q2). rewrite (AGR_low _ Q1 Q2).
    unfold fld in F1, F2. rewrite Nat2Z.id in F1, F2.
    replace (f + dst + i) with (f + dst + Z.of_nat (Z.to_nat i)) by (clear - Hi; lia). rewrite (F2 (Z.to_nat i) ltac:(clear - Hi; lia)).
    rewrite (sv_denot_agree k E E2 v AGE (val_atn_atoms k _ _ _ _ _ MAL0 Hv)).
    pose proof (val_atn_sound E (ms_mem ms) (ss_mem ss) bs os (Z.of_nat n) v HM Hv ltac:(clear - Hn; lia) i Hi) as S1.
    rewrite (mbyte_wrap _ (base_val E bs + os + i) (src + Z.of_nat (Z.to_nat i))) in S1
      by (rewrite Z2Nat.id by (clear - Hi; lia); rewrite Z.add_mod, <- Hs, <- Z.add_mod by lia; reflexivity).
    cbn [hs h_mem] in F1. rewrite (F1 (Z.to_nat i) ltac:(clear - Hi; lia)) in S1. congruence. }
  assert (NPF : forall y, f <= y < f + 424 -> ~ Y216Spec.planes x y).
  { intros y Hy Hp. destruct (Hfresh y Hp) as (_ & _ & N). apply N. exists pF, nF. cbn [hs cstate s_A s_L h_A h_L]. split; [exact HinF | clear - Hy HFb1 HFb2; lia]. }
  assert (TRF : forall a n v, fldL hg n a v -> f <= a -> a + n <= f + 424 -> fldL h' n a v).
  { intros a n v (T1 & T2 & T3 & T4) Ta Tb. split; [exact T1|]. split; [exact T2|]. split; [exact T3|].
    intros kk Hk. assert (Rk : f <= a + Z.of_nat kk < f + 424) by (clear - Hk Ta Tb T3; lia).
    destruct (FRM _ Rk) as (Q1 & _).
    rewrite (proj1 (SM (a + Z.of_nat kk) ltac:(clear - Q1 ACV; lia)
       ltac:(intros [Q|Q]; [clear - Q Q1 Hgc; lia | exact (NPF _ Rk Q)]))).
    exact (T4 kk Hk). }
  unfold copied in Hcop. rewrite Forall_forall in Hcop.
  (* the looked-up values *)
  cbn [lookups fold_right msz] in Hlk.
  destruct (val_atn (ss_mem ss) (Some bc) (oc + 156) 4) as [v1|] eqn:L1; [|discriminate Hlk].
  destruct (val_atn (ss_mem ss) (Some bc) (oc + 144) 4) as [v2|] eqn:L2; [|discriminate Hlk].
  destruct (val_atn (ss_mem ss) (Some bc) (oc + 148) 4) as [v3|] eqn:L3; [|discriminate Hlk].
  destruct (val_atn (ss_mem ss) (Some bc) (oc + 152) 4) as [v4|] eqn:L4; [|discriminate Hlk].
  destruct (val_atn (ss_mem ss) (Some bc) (oc + 160) 4) as [v5|] eqn:L5; [|discriminate Hlk].
  destruct (val_atn (ss_mem ss) (Some bc) (oc + 860) 4) as [v6|] eqn:L6; [|discriminate Hlk].
  destruct (val_atn (ss_mem ss) (Some bc) (oc + 128) 8) as [v7|] eqn:L7; [|discriminate Hlk].
  destruct (val_atn (ss_mem ss) bl (ol + 8) 8) as [v8|] eqn:L8; [|discriminate Hlk].
  destruct (val_atn (ss_mem ss) bl (ol + 64) 8) as [v9|] eqn:L9; [|discriminate Hlk].
  injection Hlk as <-.
  (* SAR *)
  unfold sar_chk in Hsar. rewrite R10 in Hsar. cbn [sv_ptr] in Hsar. rewrite L7 in Hsar.
  destruct v7 as [z7| | | | | | | | | |]; try discriminate Hsar. apply Z.eqb_eq in Hsar. subst z7.
  assert (F124 : fldL h' 8 (f + 124) (2 ^ 32)).
  { apply TRF; [|clear; lia|clear; lia]. destruct (Z.eq_dec s (2 ^ 32)) as [Es|Es]; [rewrite <- Es; exact (Hsar1 Es) | exact (Hsar2 Es)]. }
  (* the flags *)
  assert (FLA : sv_atoms_lt k flt = true) by exact (val_at_atoms k _ _ _ _ MAL0 Vfl).
  assert (FL4 : fl mod 2 ^ 32 = bv_unsigned (sv_denot E flt) mod 2 ^ 32).
  { destruct Ffl as (_ & _ & _ & Ff). apply (fld4_inj' (ms_mem ms) (f + 276)); [exact Ff|].
    intros kk Hk. rewrite (mbyte_wrap _ (f + 276 + Z.of_nat kk) (base_val E (Some bF) + (oF + 276) + Z.of_nat kk))
      by (rewrite Z.add_mod, (Z.add_mod (base_val E (Some bF) + (oF + 276))) by lia; f_equal; f_equal;
          rewrite Pf, Z.add_mod_idemp_l by lia; f_equal; ring).
    rewrite (val_at_low E (ms_mem ms) (ss_mem ss) (Some bF) (oF + 276) flt HM Vfl (Z.of_nat kk) ltac:(clear - Hk; lia)).
    f_equal. rewrite <- (le_byte_of_word _ kk ltac:(clear - Hk; lia)). rewrite (le_byte_48 _ kk Hk). reflexivity. }
  assert (FLV : bv_unsigned (sv_denot E2 (flags_term (Some disc) flt pft)) mod 2 ^ 32
                = (Z.lor fl (Z.land pfl 4)) mod 2 ^ 32).
  { rewrite <- (sv_denot_agree k E E2 flt AGE FLA) in FL4.
    destruct disc; cbn [flags_term].
    - destruct Hdisc as (avci' & lpp' & pfl' & D1' & D2' & D3' & D4').
      destruct D1' as (_ & _ & _ & D1'). destruct D2' as (_ & _ & _ & D2'). destruct D3' as (_ & _ & _ & D3').
      destruct Favci as (_ & _ & _ & Fa). destruct Flpp as (A1 & _ & _ & Fl). destruct Fpfl as (_ & _ & _ & Fp).
      pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbG2d.fld8_inj _ _ _ _ D1' Fa) as Ea.
      assert (Ea' : (avci' + 56) mod 2 ^ 64 = (avci + 56) mod 2 ^ 64) by (rewrite Z.add_mod, Ea, <- Z.add_mod by lia; reflexivity).
      pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbG2d.fld8_inj _ _ _ _ (fldw8 _ _ _ _ Ea' D2') Fl) as El.
      assert (El' : (lpp' + 40) mod 2 ^ 64 = (lpp + 40) mod 2 ^ 64) by (rewrite Z.add_mod, El, <- Z.add_mod by lia; reflexivity).
      pose proof (fld4_inj' _ _ _ _ (fldw4 _ _ _ _ El' D3') Fp) as Ep'.
      rewrite (land4_mod _ _ Ep') in D4'. rewrite (land4_ne _ D4').
      destruct flt as [z| | | | | | | | | |];
        try (rewrite or4_u; exact (lor4_mod _ _ (eq_sym FL4))).
      rewrite slit_u, mod64_32. rewrite slit_u, mod64_32 in FL4. exact (lor4_mod _ _ (eq_sym FL4)).
    - assert (Z.land pfl 4 = 0).
      { destruct (Z.eq_dec (Z.land pfl 4) 0) as [Q|Q]; [exact Q|]. exfalso. apply Hdisc. exists avci, lpp, pfl. tauto. }
      rewrite H, Z.lor_0_r. exact (eq_sym FL4). }
  (* the stores fit *)
  assert (CG1 : chunk_ok zsegs E2 mem' (base_val E2 (Some 0%nat)) (mkChunk og (CVal 4 (SLit 1)))).
  { apply (cell_chunk _ _ _ _ 4 _ 1); [left; reflexivity | | rewrite slit_u; reflexivity].
    intros kk Hk. rewrite WG. rewrite (AGR_g (g + Z.of_nat kk) ltac:(clear - Hk; lia)). exact (Hg1 kk Hk). }
  match type of S3 with stores _ _ ?l = _ => assert (CFR : Forall (fun t : Z * msize * sv => let '(o, sz, v) := t in
            chunk_ok zsegs E2 mem' (base_val E2 (Some bF)) (mkChunk o (CVal (N.of_nat (nbytes sz)) v))) l) end.
  { rewrite Forall_map. unfold Canon.DecCanon.FRAME_POSTF. rewrite Forall_map. rewrite FRAME_POSTn_eq. unfold FRAME_POSTc. rewrite Forall_app. split.
    - apply Forall_cons; [apply (FCH 0 8%nat (ad 0%nat)); [unfold frame_postP; inl0 | clia | unfold P; rewrite (UJ _ 0%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite ?Z.add_0_r, ?Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 8 8%nat (ad 1%nat)); [unfold frame_postP; inl0 | clia | unfold P; rewrite (UJ _ 1%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite ?Z.add_0_r, ?Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 16 8%nat (ad 2%nat)); [unfold frame_postP; inl0 | clia | unfold P; rewrite (UJ _ 2%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite ?Z.add_0_r, ?Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 24 8%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 32 8%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 40 8%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 48 8%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 56 8%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 64 4%nat (gl0 x)); [unfold frame_postP; inl0 | clia | unfold P; rewrite (UJ _ 6%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 4) with 32; rewrite ?Z.add_0_r, mod64_32; reflexivity]|].
      apply Forall_cons; [apply (FCH 68 4%nat (gl1 x)); [unfold frame_postP; inl0 | clia | unfold P; rewrite (UJ _ 7%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 4) with 32; rewrite ?Z.add_0_r, mod64_32; reflexivity]|].
      apply Forall_cons; [apply (FCH 72 4%nat (gl2 x)); [unfold frame_postP; inl0 | clia | unfold P; rewrite (UJ _ 8%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 4) with 32; rewrite ?Z.add_0_r, mod64_32; reflexivity]|].
      apply Forall_cons; [apply (FCH 76 4%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (FCH 80 4%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (FCH 84 4%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (FCH 88 4%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (FCH 92 4%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (FCH 96 8%nat f); [unfold frame_postP; inl0 | clia | change (8 * Z.of_nat 8) with 64; rewrite soff_u, (proj1 AGE bF AbF) ; change (bv_unsigned (ew E bF)) with (base_val E (Some bF)); rewrite <- Pf; reflexivity]|].
      apply Forall_cons; [apply (FCH 104 4%nat w0); [unfold frame_postP; inl0 | clia | unfold P; rewrite (UJ _ 19%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 4) with 32; rewrite Z.add_0_r, mod64_32; exact (eq_sym EW)]|].
      apply Forall_cons; [apply (FCH 108 4%nat ht0); [unfold frame_postP; inl0 | clia | unfold P; rewrite (UJ _ 20%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 4) with 32; rewrite Z.add_0_r, mod64_32; exact (eq_sym EH)]|].
      apply Forall_cons; [apply (FCH 116 4%nat FMT); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (FCH 168 8%nat (xs 2%nat)); [unfold frame_postP; inl0 | clia | unfold P; rewrite (UJ _ 18%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, !Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 184 8%nat (ad 6%nat)); [unfold frame_postP; inl0 | clia | unfold P; rewrite (UJ _ 12%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite ?Z.add_0_r, ?Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 192 8%nat (ad 7%nat)); [unfold frame_postP; inl0 | clia | unfold P; rewrite (UJ _ 13%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite ?Z.add_0_r, ?Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 200 8%nat (ad 8%nat)); [unfold frame_postP; inl0 | clia | unfold P; rewrite (UJ _ 14%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite ?Z.add_0_r, ?Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 208 8%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 216 8%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 224 8%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 232 8%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 240 8%nat 0); [unfold frame_postP; inl0 | clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (FCH 376 8%nat (ad 9%nat + 32)); [unfold frame_postP; inl0 | clia | rewrite (UJ _ 15%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_nil.
    - apply Forall_cons.
      { apply (cell_chunk _ _ _ _ 4 _ (Z.lor fl (Z.land pfl 4))); [left; reflexivity | | exact FLV].
        intros kk Hk. rewrite WF'. destruct (FRM (f + 276 + Z.of_nat kk) ltac:(clear - Hk; lia)) as (Q1 & Q2). rewrite (AGR_low _ Q1 Q2).
        destruct (TRF _ _ _ F276 ltac:(clia) ltac:(clia)) as (_ & _ & _ & F). exact (F kk Hk). }
      apply Forall_cons; [apply (CPR (Some bc) (oc + 156) (c + 156) 280 4%nat v1 L1); [clia | exact (SRCc 156) | clia | clia |];
        destruct (Hcop (c + 156, f + 280, 4) ltac:(inl0)) as (V & HV1 & HV2); exists V; split; [exact HV1 | apply TRF; [exact HV2 | clia | clia]]|].
      apply Forall_cons; [apply (CPR (Some bc) (oc + 144) (c + 144) 284 4%nat v2 L2); [clia | exact (SRCc 144) | clia | clia |];
        destruct (Hcop (c + 144, f + 284, 4) ltac:(inl0)) as (V & HV1 & HV2); exists V; split; [exact HV1 | apply TRF; [exact HV2 | clia | clia]]|].
      apply Forall_cons; [apply (CPR (Some bc) (oc + 148) (c + 148) 288 4%nat v3 L3); [clia | exact (SRCc 148) | clia | clia |];
        destruct (Hcop (c + 148, f + 288, 4) ltac:(inl0)) as (V & HV1 & HV2); exists V; split; [exact HV1 | apply TRF; [exact HV2 | clia | clia]]|].
      apply Forall_cons; [apply (CPR (Some bc) (oc + 152) (c + 152) 292 4%nat v4 L4); [clia | exact (SRCc 152) | clia | clia |];
        destruct (Hcop (c + 152, f + 292, 4) ltac:(inl0)) as (V & HV1 & HV2); exists V; split; [exact HV1 | apply TRF; [exact HV2 | clia | clia]]|].
      apply Forall_cons; [apply (CPR (Some bc) (oc + 160) (c + 160) 296 4%nat v5 L5); [clia | exact (SRCc 160) | clia | clia |];
        destruct (Hcop (c + 160, f + 296, 4) ltac:(inl0)) as (V & HV1 & HV2); exists V; split; [exact HV1 | apply TRF; [exact HV2 | clia | clia]]|].
      apply Forall_cons; [apply (CPR (Some bc) (oc + 860) (c + 860) 416 4%nat v6 L6); [clia | exact (SRCc 860) | clia | clia |];
        destruct (Hcop (c + 860, f + 416, 4) ltac:(inl0)) as (V & HV1 & HV2); exists V; split; [exact HV1 | apply TRF; [exact HV2 | clia | clia]]|].
      apply Forall_cons.
      { apply (cell_chunk _ _ _ _ 8 _ (2 ^ 32)); [right; reflexivity | | rewrite slit_u; reflexivity].
        intros kk Hk. rewrite WF'. destruct (FRM (f + 124 + Z.of_nat kk) ltac:(clear - Hk; lia)) as (Q1 & Q2). rewrite (AGR_low _ Q1 Q2).
        destruct F124 as (_ & _ & _ & F). exact (F kk Hk). }
      apply Forall_cons; [apply (CPR bl (ol + 8) (lpp + 8) 136 8%nat v8 L8); [clia | exact (SRCl 8) | clia | clia |];
        destruct (Hcop (lpp + 8, f + 136, 8) ltac:(inl0)) as (V & HV1 & HV2); exists V; split; [exact HV1 | apply TRF; [exact HV2 | clia | clia]]|].
      apply Forall_cons; [apply (CPR bl (ol + 64) (lpp + 64) 408 8%nat v9 L9); [clia | exact (SRCl 64) | clia | clia |];
        destruct (Hcop (lpp + 64, f + 408, 8) ltac:(inl0)) as (V & HV1 & HV2); exists V; split; [exact HV1 | apply TRF; [exact HV2 | clia | clia]]|].
      apply Forall_nil. }
  assert (C47 : chunk_ok zsegs E2 mem' (base_val E2 (Some bc)) (mkChunk (oc + 140) (CVal 4 (SLit FMT)))).
  { apply (cell_chunk _ _ _ _ 4 _ FMT); [left; reflexivity | | rewrite slit_u; reflexivity].
    intros kk Hk. rewrite WC. destruct (CTX (c + 140 + Z.of_nat kk) ltac:(clear - Hk; lia)) as (Q1 & Q2).
    rewrite (AGR_low _ Q1 Q2). exact (C140 kk Hk). }
  destruct (fin_ok E2 mem' (cok_P1K (NC_tok0K disc) ss) (Some 0%nat) og (Some bF) _ (Some bc) oc m2 m3 m4 MP1 S2 S3 S4 CG1 CFR C47) as (Mm4 & Sk4).
  assert (UB : forall n j i, n = (k + KSTEP + j)%nat -> vals j = ad i -> bv_unsigned (ew E2 n) = ad i) by (intros n j i -> Hv; rewrite UA; exact Hv).
  assert (BK : forall t, (t < 3)%nat -> bv_unsigned (ew E2 (ZERO12VRules.aB k t)) = ad (3 + t)%nat /\ bv_unsigned (ew E2 (ZERO12VRules.aR k t)) = ad (6 + t)%nat).
  { intros t Ht. split; [apply (UB _ (9 + t)%nat) | apply (UB _ (12 + t)%nat)]; try aeq; unfold vals; (destruct t as [|[|[|t]]]; [reflexivity | reflexivity | reflexivity | clear - Ht; lia]). }
  assert (BF9 : bv_unsigned (ew E2 (ZERO12VRules.aF k)) = ad 9%nat) by (apply (UB _ 15%nat); [aeq | reflexivity]).
  assert (BCH : forall i off (n : nat) V v a0, (i < 10)%nat -> In (a0, Z.of_nat n, V) BC -> a0 = ad i + off -> (n = 4 \/ n = 8)%nat ->
     0 <= off -> off + Z.of_nat n <= blen szs i ->
     bv_unsigned (sv_denot E2 v) mod 2 ^ (8 * Z.of_nat n) = V mod 2 ^ (8 * Z.of_nat n) ->
     chunk_ok zsegs E2 mem' (ad i) (mkChunk off (CVal (N.of_nat n) v))).
  { intros i off n V v a0 Hi Hin Ha Hn Ho1 Ho2 Hc. destruct (CL _ Hin) as (F & _). unfold fld in F. rewrite Nat2Z.id in F.
    apply (cell_chunk _ _ _ _ n _ V Hn); [|exact Hc]. intros kk Hk.
    destruct (BLK i Hi) as (Bi & _). destruct (NBLK _ _ (off + Z.of_nat kk) Bi ltac:(clear - Hk Ho1 Ho2; lia)) as (Q1 & Q2).
    change (ptr_addr (h_L h') (Pb i)) with (ad i) in Q1, Q2.
    replace (ad i + off + Z.of_nat kk) with (ad i + (off + Z.of_nat kk)) by ring. rewrite (AGR_low _ Q1 Q2).
    replace (ad i + (off + Z.of_nat kk)) with (a0 + Z.of_nat kk) by (rewrite Ha; ring). exact (F kk Hk). }
  assert (ZB : forall t, 0 <= t < 40 -> mbyte zsegs mem' (ad 9%nat + 32 + t) = Some (Z_to_bv 8 0)).
  { assert (ZB0 : forall a0 u, In (a0, 8, 0) BC -> ad 9%nat + 32 <= a0 -> a0 + 8 <= ad 9%nat + 72 -> 0 <= u < 8 -> mbyte zsegs mem' (a0 + u) = Some (Z_to_bv 8 0)).
    { intros a0 u Hin Hl Hhh Hu. destruct (CL _ Hin) as (F & _). unfold fld in F.
      destruct (BLK 9%nat ltac:(clia)) as (Bi & _). destruct (NBLK _ _ (a0 + u - ad 9%nat) Bi ltac:(cbn [blen]; clear - Hl Hhh Hu; lia)) as (Q1 & Q2).
      change (ptr_addr (h_L h') (Pb 9%nat)) with (ad 9%nat) in Q1, Q2. replace (ad 9%nat + (a0 + u - ad 9%nat)) with (a0 + u) in Q1, Q2 by ring.
      rewrite (AGR_low _ Q1 Q2). replace (a0 + u) with (a0 + Z.of_nat (Z.to_nat u)) by (clear - Hu; lia).
      rewrite (F (Z.to_nat u) ltac:(clear - Hu; lia)). rewrite OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YN03.le_byte_0. reflexivity. }
    intros t Ht.
    destruct (Z_lt_le_dec t 8) as [T1|T1]. { apply (ZB0 _ t); [unfold BC; inl | clia | clia | clear - Ht T1; lia]. }
    destruct (Z_lt_le_dec t 16) as [T2|T2]. { replace (ad 9%nat + 32 + t) with (ad 9%nat + 40 + (t - 8)) by ring. apply ZB0; [unfold BC; inl | clia | clia | clear - T1 T2; lia]. }
    destruct (Z_lt_le_dec t 24) as [T3|T3]. { replace (ad 9%nat + 32 + t) with (ad 9%nat + 48 + (t - 16)) by ring. apply ZB0; [unfold BC; inl | clia | clia | clear - T2 T3; lia]. }
    destruct (Z_lt_le_dec t 32) as [T4|T4]. { replace (ad 9%nat + 32 + t) with (ad 9%nat + 56 + (t - 24)) by ring. apply ZB0; [unfold BC; inl | clia | clia | clear - T3 T4; lia]. }
    replace (ad 9%nat + 32 + t) with (ad 9%nat + 64 + (t - 32)) by ring. apply ZB0; [unfold BC; inl | clia | clia | clear - Ht T4; lia]. }
  assert (Mbuf : mem_ok zsegs E2 mem' (buf_regions k)).
  { split; [reflexivity|]. split.
    - unfold buf_regions. cbn [flat_map app].
    apply Forall_cons.
    { apply (blk_region_ok E2 (h_L h') (h_A h') mem' (h_md h') (ZERO12VRules.aB k 0) (Pb 3%nat) 48 48); [exact HMR' | exact (proj1 (BLK 3%nat ltac:(clia))) | rewrite (proj1 (BK 0%nat ltac:(clia))); reflexivity | clia |].
      rewrite (proj1 (BK 0%nat ltac:(clia))).
      apply Forall_cons; [apply (BCH 3%nat 0 8%nat (ad 0%nat) _ (ad 3%nat)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 0%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 3%nat 8 8%nat (szs 0%nat) _ (ad 3%nat + 8)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 3%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 3%nat 16 4%nat (1) _ (ad 3%nat + 16)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (BCH 3%nat 20 4%nat (0) _ (ad 3%nat + 20)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (BCH 3%nat 24 8%nat (AV_BUFFER_DEFAULT_FREE) _ (ad 3%nat + 24)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 3%nat 32 8%nat (0) _ (ad 3%nat + 32)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 3%nat 40 4%nat (0) _ (ad 3%nat + 40)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (BCH 3%nat 44 4%nat (0) _ (ad 3%nat + 44)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_nil. }
    apply Forall_cons.
    { apply (blk_region_ok E2 (h_L h') (h_A h') mem' (h_md h') (ZERO12VRules.aR k 0) (Pb 6%nat) 24 24); [exact HMR' | exact (proj1 (BLK 6%nat ltac:(clia))) | rewrite (proj2 (BK 0%nat ltac:(clia))); reflexivity | clia |].
      rewrite (proj2 (BK 0%nat ltac:(clia))).
      apply Forall_cons; [apply (BCH 6%nat 0 8%nat (ad 3%nat) _ (ad 6%nat)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 9%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 6%nat 8 8%nat (ad 0%nat) _ (ad 6%nat + 8)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 0%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 6%nat 16 8%nat (szs 0%nat) _ (ad 6%nat + 16)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 3%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_nil. }
    apply Forall_cons.
    { apply (blk_region_ok E2 (h_L h') (h_A h') mem' (h_md h') (ZERO12VRules.aB k 1) (Pb 4%nat) 48 48); [exact HMR' | exact (proj1 (BLK 4%nat ltac:(clia))) | rewrite (proj1 (BK 1%nat ltac:(clia))); reflexivity | clia |].
      rewrite (proj1 (BK 1%nat ltac:(clia))).
      apply Forall_cons; [apply (BCH 4%nat 0 8%nat (ad 1%nat) _ (ad 4%nat)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 1%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 4%nat 8 8%nat (szs 1%nat) _ (ad 4%nat + 8)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 4%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 4%nat 16 4%nat (1) _ (ad 4%nat + 16)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (BCH 4%nat 20 4%nat (0) _ (ad 4%nat + 20)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (BCH 4%nat 24 8%nat (AV_BUFFER_DEFAULT_FREE) _ (ad 4%nat + 24)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 4%nat 32 8%nat (0) _ (ad 4%nat + 32)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 4%nat 40 4%nat (0) _ (ad 4%nat + 40)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (BCH 4%nat 44 4%nat (0) _ (ad 4%nat + 44)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_nil. }
    apply Forall_cons.
    { apply (blk_region_ok E2 (h_L h') (h_A h') mem' (h_md h') (ZERO12VRules.aR k 1) (Pb 7%nat) 24 24); [exact HMR' | exact (proj1 (BLK 7%nat ltac:(clia))) | rewrite (proj2 (BK 1%nat ltac:(clia))); reflexivity | clia |].
      rewrite (proj2 (BK 1%nat ltac:(clia))).
      apply Forall_cons; [apply (BCH 7%nat 0 8%nat (ad 4%nat) _ (ad 7%nat)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 10%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 7%nat 8 8%nat (ad 1%nat) _ (ad 7%nat + 8)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 1%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 7%nat 16 8%nat (szs 1%nat) _ (ad 7%nat + 16)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 4%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_nil. }
    apply Forall_cons.
    { apply (blk_region_ok E2 (h_L h') (h_A h') mem' (h_md h') (ZERO12VRules.aB k 2) (Pb 5%nat) 48 48); [exact HMR' | exact (proj1 (BLK 5%nat ltac:(clia))) | rewrite (proj1 (BK 2%nat ltac:(clia))); reflexivity | clia |].
      rewrite (proj1 (BK 2%nat ltac:(clia))).
      apply Forall_cons; [apply (BCH 5%nat 0 8%nat (ad 2%nat) _ (ad 5%nat)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 2%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 5%nat 8 8%nat (szs 2%nat) _ (ad 5%nat + 8)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 5%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 5%nat 16 4%nat (1) _ (ad 5%nat + 16)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (BCH 5%nat 20 4%nat (0) _ (ad 5%nat + 20)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (BCH 5%nat 24 8%nat (AV_BUFFER_DEFAULT_FREE) _ (ad 5%nat + 24)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 5%nat 32 8%nat (0) _ (ad 5%nat + 32)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 5%nat 40 4%nat (0) _ (ad 5%nat + 40)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_cons; [apply (BCH 5%nat 44 4%nat (0) _ (ad 5%nat + 44)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 4) with 32; rewrite mod64_32; reflexivity]|].
      apply Forall_nil. }
    apply Forall_cons.
    { apply (blk_region_ok E2 (h_L h') (h_A h') mem' (h_md h') (ZERO12VRules.aR k 2) (Pb 8%nat) 24 24); [exact HMR' | exact (proj1 (BLK 8%nat ltac:(clia))) | rewrite (proj2 (BK 2%nat ltac:(clia))); reflexivity | clia |].
      rewrite (proj2 (BK 2%nat ltac:(clia))).
      apply Forall_cons; [apply (BCH 8%nat 0 8%nat (ad 5%nat) _ (ad 8%nat)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 11%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 8%nat 8 8%nat (ad 2%nat) _ (ad 8%nat + 8)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 2%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 8%nat 16 8%nat (szs 2%nat) _ (ad 8%nat + 16)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | unfold P; rewrite (UJ _ 5%nat) by aeq; unfold vals; cbn [vals10]; change (8 * Z.of_nat 8) with 64; rewrite Z.add_0_r, Z.mod_mod by lia; reflexivity]|].
      apply Forall_nil. }
    apply Forall_cons.
    { apply (blk_region_ok E2 (h_L h') (h_A h') mem' (h_md h') (ZERO12VRules.aF k) (Pb 9%nat) 72 72); [exact HMR' | exact (proj1 (BLK 9%nat ltac:(clia))) | rewrite BF9; reflexivity | clia |].
      rewrite BF9.
      apply Forall_cons; [apply (BCH 9%nat 0 8%nat (1) _ (ad 9%nat)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 9%nat 8 8%nat (0) _ (ad 9%nat + 8)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 9%nat 16 8%nat (DECODE_DATA_FREE) _ (ad 9%nat + 16)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply (BCH 9%nat 24 8%nat (AV_FREE) _ (ad 9%nat + 24)); [clia | unfold BC; inl | clia | clia | clia | cbn [blen]; clia | rewrite slit_u; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]|].
      apply Forall_cons; [apply zero_chunk; intros t Ht; apply ZB; exact Ht|].
      apply Forall_nil. }
    apply Forall_nil.
    - apply (pd_blocks E2 (h_L h') (h_A h') mem' (h_md h') _ HMR').
      + unfold buf_regions. cbn [flat_map app].
        repeat apply Forall_cons; try apply Forall_nil; cbn [r_base r_lo r_hi base_val];
          [exists (Pb 3%nat), 48 | exists (Pb 6%nat), 24 | exists (Pb 4%nat), 48 | exists (Pb 7%nat), 24 | exists (Pb 5%nat), 48 | exists (Pb 8%nat), 24 | exists (Pb 9%nat), 72];
          (split; [first [exact (proj1 (BLK 3%nat ltac:(clia))) | exact (proj1 (BLK 4%nat ltac:(clia))) | exact (proj1 (BLK 5%nat ltac:(clia))) |
                          exact (proj1 (BLK 6%nat ltac:(clia))) | exact (proj1 (BLK 7%nat ltac:(clia))) | exact (proj1 (BLK 8%nat ltac:(clia))) | exact (proj1 (BLK 9%nat ltac:(clia)))] |]);
          (split; [first [rewrite (proj1 (BK 0%nat ltac:(clia))) | rewrite (proj2 (BK 0%nat ltac:(clia))) | rewrite (proj1 (BK 1%nat ltac:(clia))) | rewrite (proj2 (BK 1%nat ltac:(clia))) |
                          rewrite (proj1 (BK 2%nat ltac:(clia))) | rewrite (proj2 (BK 2%nat ltac:(clia))) | rewrite BF9]; reflexivity | clia]).
      + unfold buf_regions. cbn [flat_map app map r_base base_val].
        rewrite (proj1 (BK 0%nat ltac:(clia))), (proj2 (BK 0%nat ltac:(clia))), (proj1 (BK 1%nat ltac:(clia))), (proj2 (BK 1%nat ltac:(clia))),
          (proj1 (BK 2%nat ltac:(clia))), (proj2 (BK 2%nat ltac:(clia))), BF9. cbn [Nat.add].
        repeat (constructor; [try rewrite list_elem_of_In; cbn [In]; intros Hq9; repeat (destruct Hq9 as [Hq9|Hq9]; [apply DIST in Hq9; [discriminate Hq9 | clia | clia]|]); exact Hq9|]).
        constructor. }
  (* the old regions are apart from the new blocks *)
  assert (OLDB : forall i, (i < 10)%nat -> forall kk sz', In (kk, sz') (gbL (ss_facts ss) gs) -> exists q s', In (q, s') (user_blocks (h_A h')) /\
     ptr_addr (h_L h') q = bv_unsigned (ew E kk) /\ q <> Pb i /\ sz' <= s').
  { intros i Hi kk sz' Hin. destruct (forall2_in _ _ _ _ (gbL_le E (ss_facts ss) gs HGf) Hin) as ([kk' s0] & Hin' & (Ek & Le)). cbn [fst snd] in Ek, Le. subst kk'.
    destruct HH as (HH1 & _ & _). destruct (HH1 kk s0 Hin') as (_ & _ & q & Hq & Hqa).
    exists q, s0. pose proof (Hkb _ Hq) as Hqg. split; [rewrite SA; exact Hqg|]. split.
    - rewrite SL. rewrite (Hpa q s0 Hq Hqg). exact Hqa.
    - split; [|exact Le]. intros ->. apply (NOTOLD i Hi). apply in_map_iff. exists (Pb i, s0). split; [reflexivity | exact Hq]. }
  assert (SEPI : forall i n s0 cs, (i < 10)%nat -> s0 = blen szs i -> bv_unsigned (ew E2 n) = ad i -> forall r1, In r1 m4 ->
     extent_disjoint E2 r1 (YP09.mkRegion (Some n) 0 s0 0 s0 cs)).
  { intros i n s0 cs Hi Hs Hn r1 H1. destruct (skel_in _ _ _ Sk4 H1) as (r1' & H1' & Esk). unfold skel in Esk. injection Esk as Eb Elo Ehi _ _.
    unfold extent_disjoint. cbn [r_base r_lo r_hi base_val]. rewrite Eb, Elo, Ehi, Hn.
    assert (BS1 : block_sep_check B (ss_facts ss) (gbL (ss_facts ss) gs) [r1'] = true).
    { unfold block_sep_check in BSEP |- *. rewrite forallb_forall in BSEP. cbn [forallb]. rewrite (BSEP r1' H1'). reflexivity. }
    assert (OB : obase_lt k (r_base r1') = true).
    { unfold mem_atoms_lt in MAL. rewrite forallb_forall in MAL. pose proof (MAL r1' H1') as Q. unfold region_atoms_lt in Q. apply andb_prop in Q as [Q _]. exact Q. }
    rewrite (base_val_agree k E E2 _ AGE OB). destruct (BLK i Hi) as (Bi & _ & _ & _ & Bl & _).
    pose proof (sep_new E (ss_facts ss) _ r1' (h_L h') (h_A h') mem' (h_md h') (Pb i) _ HMR' Bi HSA BS1 (OLDB i Hi) 0 s0 ltac:(clia) ltac:(clear - Hs; lia) ltac:(clear - Hs Bl; lia)) as Q.
    change (ptr_addr (h_L h') (Pb i)) with (ad i) in Q. clear - Q. lia. }
  split.
  - apply (mem_ok_app E2 mem' m4 (buf_regions k) Mm4 Mbuf). intros r1 r2 H1 H2.
    unfold buf_regions in H2. cbn [flat_map app In] in H2.
    repeat (destruct H2 as [H2|H2]; [subst r2|]); [| | | | | | | destruct H2].
    + apply (SEPI 3%nat _ 48); [clia | reflexivity | exact (proj1 (BK 0%nat ltac:(clia))) | exact H1].
    + apply (SEPI 6%nat _ 24); [clia | reflexivity | exact (proj2 (BK 0%nat ltac:(clia))) | exact H1].
    + apply (SEPI 4%nat _ 48); [clia | reflexivity | exact (proj1 (BK 1%nat ltac:(clia))) | exact H1].
    + apply (SEPI 7%nat _ 24); [clia | reflexivity | exact (proj2 (BK 1%nat ltac:(clia))) | exact H1].
    + apply (SEPI 5%nat _ 48); [clia | reflexivity | exact (proj1 (BK 2%nat ltac:(clia))) | exact H1].
    + apply (SEPI 8%nat _ 24); [clia | reflexivity | exact (proj2 (BK 2%nat ltac:(clia))) | exact H1].
    + apply (SEPI 9%nat _ 72); [clia | reflexivity | exact BF9 | exact H1].
  - intros y (rr & Hrr & Hyy). apply in_app_or in Hrr as [Hrr|Hrr].
    + left. apply (in_wrange_agree k E1 E2 _ y AGk MAL). apply (in_wrange_skel E2 m4 (cok_P1K (NC_tok0K disc) ss) y Sk4). exists rr. split; [exact Hrr | exact Hyy].
    + right. unfold buf_regions in Hrr. cbn [flat_map app In] in Hrr.
      repeat (destruct Hrr as [Hrr|Hrr]; [subst rr|]); [| | | | | | | destruct Hrr].
      * exists (ZERO12VRules.aB k 0), 48. split; [rewrite ?new_gsn_eq; unfold gbx, new_gs; cbn [flat_map app map fst snd]; inl0 | cbn [r_base r_wlo r_whi base_val] in Hyy; rewrite Z.add_0_r in Hyy; exact Hyy].
      * exists (ZERO12VRules.aR k 0), 24. split; [rewrite ?new_gsn_eq; unfold gbx, new_gs; cbn [flat_map app map fst snd]; inl0 | cbn [r_base r_wlo r_whi base_val] in Hyy; rewrite Z.add_0_r in Hyy; exact Hyy].
      * exists (ZERO12VRules.aB k 1), 48. split; [rewrite ?new_gsn_eq; unfold gbx, new_gs; cbn [flat_map app map fst snd]; inl0 | cbn [r_base r_wlo r_whi base_val] in Hyy; rewrite Z.add_0_r in Hyy; exact Hyy].
      * exists (ZERO12VRules.aR k 1), 24. split; [rewrite ?new_gsn_eq; unfold gbx, new_gs; cbn [flat_map app map fst snd]; inl0 | cbn [r_base r_wlo r_whi base_val] in Hyy; rewrite Z.add_0_r in Hyy; exact Hyy].
      * exists (ZERO12VRules.aB k 2), 48. split; [rewrite ?new_gsn_eq; unfold gbx, new_gs; cbn [flat_map app map fst snd]; inl0 | cbn [r_base r_wlo r_whi base_val] in Hyy; rewrite Z.add_0_r in Hyy; exact Hyy].
      * exists (ZERO12VRules.aR k 2), 24. split; [rewrite ?new_gsn_eq; unfold gbx, new_gs; cbn [flat_map app map fst snd]; inl0 | cbn [r_base r_wlo r_whi base_val] in Hyy; rewrite Z.add_0_r in Hyy; exact Hyy].
      * exists (ZERO12VRules.aF k), 72. split; [rewrite ?new_gsn_eq; unfold gbx, new_gs; cbn [flat_map app map fst snd]; inl0 | cbn [r_base r_wlo r_whi base_val] in Hyy; rewrite Z.add_0_r in Hyy; exact Hyy].
  }
assert (AF : forall n j lo hi al, n = (k + KSTEP + j)%nat -> lo <= vals j <= hi /\ vals j mod 2 ^ al = 0 -> 0 <= al <= 64 ->
   afact_ok E2 n (mkAF lo hi al)).
{ intros n j lo hi al -> (Q1 & Q2) Q3. unfold afact_ok. cbn [af_lo af_hi af_al2]. rewrite UA. tauto. }
assert (BAk : forall i, (i < 10)%nat -> 4096 <= ad i <= CEIL_MAX /\ ad i mod 2 ^ 4 = 0).
{ intros i Hi. pose proof (BLK i Hi) as (_ & Q1 & Q2 & Q3 & Q4 & _). clear - Q1 Q2 Q3 Q4 ACV. split; [lia | exact Q3]. }
exists E2. cbn [a_fin a_facts a_new a_step Canon.DecCanon.NC_tokK Canon.DecCanon.wrap_extraK Canon.DecCanon.NC_tok0K cok_chkK].
split; [exact AGE2|]. split; [exact (proj1 FIN)|].
pose proof (facts_ok_agree k E E2 _ AGE FAL HGf) as FG.
split.
{ (* the facts *)
  split; [|exact (proj2 FG)]. cbn [f_atoms]. apply atoms_ok_app_l; [|exact (proj1 FG)].
  rewrite ?new_atomsn_eq. unfold new_atoms. cbn [flat_map app atoms_ok].
  split; [apply (AF _ 0%nat); [aeq | destruct (BAk 0%nat ltac:(clia)) as [Q1 Q2]; unfold vals; cbn [vals10]; split; [clear - Q1; lia | exact Q2] | clia]|].
  split; [apply (AF _ 9%nat); [aeq | destruct (BAk 3%nat ltac:(clia)) as [Q1 Q2]; unfold vals; cbn [vals10]; split; [clear - Q1; lia | exact Q2] | clia]|].
  split; [apply (AF _ 12%nat); [aeq | destruct (BAk 6%nat ltac:(clia)) as [Q1 Q2]; unfold vals; cbn [vals10]; split; [clear - Q1; lia | exact Q2] | clia]|].
  split; [apply (AF _ 3%nat); [aeq | pose proof (Hszs 0%nat ltac:(clia)) as Q1; unfold vals; cbn [vals10]; split; [clear - Q1; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 6%nat); [aeq | pose proof Hlp as Q1; unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FfgbSpec6.lines_pos in Q1; pose proof Gl0 as Q2; unfold vals; cbn [vals10]; split; [clear - Q1 Q2; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 1%nat); [aeq | destruct (BAk 1%nat ltac:(clia)) as [Q1 Q2]; unfold vals; cbn [vals10]; split; [clear - Q1; lia | exact Q2] | clia]|].
  split; [apply (AF _ 10%nat); [aeq | destruct (BAk 4%nat ltac:(clia)) as [Q1 Q2]; unfold vals; cbn [vals10]; split; [clear - Q1; lia | exact Q2] | clia]|].
  split; [apply (AF _ 13%nat); [aeq | destruct (BAk 7%nat ltac:(clia)) as [Q1 Q2]; unfold vals; cbn [vals10]; split; [clear - Q1; lia | exact Q2] | clia]|].
  split; [apply (AF _ 4%nat); [aeq | pose proof (Hszs 1%nat ltac:(clia)) as Q1; unfold vals; cbn [vals10]; split; [clear - Q1; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 7%nat); [aeq | pose proof Hlp as Q1; unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FfgbSpec6.lines_pos in Q1; pose proof Gl1 as Q2; unfold vals; cbn [vals10]; split; [clear - Q1 Q2; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 2%nat); [aeq | destruct (BAk 2%nat ltac:(clia)) as [Q1 Q2]; unfold vals; cbn [vals10]; split; [clear - Q1; lia | exact Q2] | clia]|].
  split; [apply (AF _ 11%nat); [aeq | destruct (BAk 5%nat ltac:(clia)) as [Q1 Q2]; unfold vals; cbn [vals10]; split; [clear - Q1; lia | exact Q2] | clia]|].
  split; [apply (AF _ 14%nat); [aeq | destruct (BAk 8%nat ltac:(clia)) as [Q1 Q2]; unfold vals; cbn [vals10]; split; [clear - Q1; lia | exact Q2] | clia]|].
  split; [apply (AF _ 5%nat); [aeq | pose proof (Hszs 2%nat ltac:(clia)) as Q1; unfold vals; cbn [vals10]; split; [clear - Q1; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 8%nat); [aeq | pose proof Hlp as Q1; unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FfgbSpec6.lines_pos in Q1; pose proof Gl2 as Q2; unfold vals; cbn [vals10]; split; [clear - Q1 Q2; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 15%nat); [aeq | destruct (BAk 9%nat ltac:(clia)) as [Q1 Q2]; unfold vals; cbn [vals10]; split; [clear - Q1; lia | exact Q2] | clia]|].
  split; [apply (AF _ 19%nat); [aeq | unfold vals; cbn [vals10]; split; [clear - Rw Rw1; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 20%nat); [aeq | unfold vals; cbn [vals10]; split; [clear - Rh Rh1; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 16%nat); [aeq | pose proof (VR 16%nat) as Q1; split; [clear - Q1; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 17%nat); [aeq | pose proof (VR 17%nat) as Q1; split; [clear - Q1; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 18%nat); [aeq | pose proof (VR 18%nat) as Q1; split; [clear - Q1; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 21%nat); [aeq | pose proof (VR 21%nat) as Q1; split; [clear - Q1; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 22%nat); [aeq | pose proof (VR 22%nat) as Q1; split; [clear - Q1; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 23%nat); [aeq | pose proof (VR 23%nat) as Q1; split; [clear - Q1; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 24%nat); [aeq | pose proof (VR 24%nat) as Q1; split; [clear - Q1; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 25%nat); [aeq | pose proof (VR 25%nat) as Q1; split; [clear - Q1; lia | apply Z.mod_1_r] | clia]|].
  split; [apply (AF _ 26%nat); [aeq | pose proof (VR 26%nat) as Q1; split; [clear - Q1; lia | apply Z.mod_1_r] | clia]|].
  exact I. }
split.
{ (* no new atom is anchored *)
  cbn [a_facts Canon.DecCanon.NC_tokK Canon.DecCanon.wrap_extraK Canon.DecCanon.NC_tok0K]. unfold Canon.DecCanon.cok_new_facts. rewrite ?new_atomsn_eq. unfold stack_anchored, anchored_atoms. cbn [f_atoms]. rewrite filter_app.
  replace (List.filter (fun kf : nat * afact => CEIL_MIN <=? af_lo (snd kf)) (new_atoms k)) with (@nil (nat * afact))
    by (unfold new_atoms; cbn; reflexivity).
  cbn [app]. pose proof (stack_anchored_agree k E E2 _ AGE FAL HSA) as Q. unfold stack_anchored, anchored_atoms in Q. exact Q. }
split.
{ (* the ten ghost entries *)
  intros a0 s0 Hin. destruct (MEMN a0 s0 Hin) as (j & i & -> & Hj & Hi & Hv & -> & _).
  pose proof (BLK i Hi) as (Bi & _ & _ & _ & Bl & _).
  split; [unfold KSTEP; clear - Hj; lia|]. split; [clear - Bl; lia|].
  exists (Pb i). split; [exact Bi|]. split; [rewrite UA, Hv; reflexivity | exact (NOTOLD i Hi)]. }
split.
{ (* no repeated atom *)
  rewrite ?new_gsn_eq; unfold gbx, new_gs. cbn [flat_map app map fst snd].
  unfold ZERO12VRules.aF, ZERO12VRules.aR, ZERO12VRules.aB, ZERO12VRules.aD.
  repeat (constructor; [try rewrite list_elem_of_In; cbn [In]; clia|]). constructor. }
split.
{ (* distinct addresses *)
  intros a1 s1 a2 s2 H1 H2 Hne. destruct (MEMN a1 s1 H1) as (j1 & i1 & -> & Hj1 & Hi1 & Hv1 & _ & Hb1).
  destruct (MEMN a2 s2 H2) as (j2 & i2 & -> & Hj2 & Hi2 & Hv2 & _ & Hb2).
  rewrite !UA, Hv1, Hv2. intros E'. apply Hne. pose proof (DIST i1 i2 Hi1 Hi2 E') as ->. rewrite Hb1, Hb2. reflexivity. }
exact (proj2 FIN).
Qed.
(* ================= THE GENERIC SUCCESS ADAPTER: CanonV.CANON_OK at the record, both disc arms ================= *)
Theorem canon_okP : forall disc, CANON_OK DD Sd disc.
Proof. intros disc. exact (CDEC_OK_of_memK disc (OK_MEMCK_of_ext disc (ext8cK disc))). Qed.
End gen.
End NativeWorldImage.
