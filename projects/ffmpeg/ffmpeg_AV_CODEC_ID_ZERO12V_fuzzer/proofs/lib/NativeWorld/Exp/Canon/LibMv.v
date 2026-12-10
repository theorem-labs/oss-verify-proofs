(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from DrvJ2Sound.v (the ANULL run dir's tmp/t) for VNULL's kit, in VNULL's namespace. *)
(* LibMv: PROVED given callee contract: R3_mvref_ok (premise S_mvref at MV_ENTRY).
   Content: soundness of DecCanonLibU.R3_mvref (av_frame_move_ref).
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/LibMv.v (logical NativeWorld.Exp.Canon.LibMv); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).
   Stage D of revision 3 (runs/sets-rev3b, B068 link 2): source runs/sets-rev3/canon/src/lib/LibMv.v.in, written by
   runs/sets-rev3/canon/scripts/edit_lib.py from the candidate runs/lib-rules2/templates/LibMv.v.in (job lib-rules2;
   scratch modules of runs/cljr-control-root/theories/LibRules).  No Admitted / Axiom; assumptions: Rocq
   primitives, Classical_Prop.classic, FunctionalExtensionality.functional_extensionality_dep (the latter two
   only through the root allocator proofs). *)

(* QOI port (2026-11-20, scratch runs/qoi-rules) of the Targa root's Codec/Link/MvRule.v: av_frame_move_ref as a call
   rule R3_mvref, sound with no premise (R3_mvref_ok), and its closed forms at the root allocator.
   av_frame_move_ref is code-identical in both binaries; the proof text is Targa's.  Import changes: the header is
   LinkLib's (QOI library paths); cval_at / in_blk_chk / gb_lo / cval8 / in_blk_ok come from LinkLib (Targa:
   TargaShortRule, same text); u_den / zc_small from Exp.EngArith (Targa: Y216NestArith); MVREF_PC / covers / in_struct
   / FRAME_DEFAULTS / val_at / stores from the harness modules QoiRulesBase / QoiRulesLib (Targa: TargaRulesBase /
   TargaRules).  Copied in: TargaRules2's decoder-neutral is_some, mv_mem, N_mvref, R2_mvref (verbatim), and the
   errno bound [mv_ERRNO_LOW] (the proof of QoiCodec.codec_ERRNO_LOW / TargaCodecFacts.codec_ERRNO_LOW, so that this
   module does not import the codec theorem module). *)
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
From LinuxProcessSemantics.Riscv Require Import Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvLRSoundW.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ZdenBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VRulesBase ZERO12VRules.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvJCGDefs DrvJCGSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import RuleQ.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import SiteZero WinPat LinkLib MvRef.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import LibRulesEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.
Local Notation InvLW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRSoundW.InvLW native_image_ctx) (only parsing).
Local Notation gbx := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.gbx (only parsing).
From Stdlib Require Import Classical_Prop.

(* ---- from the Targa root's Link/TargaRules2.v (decoder-neutral part, verbatim) ---- *)
Definition is_some {X : Type} (o : option X) : bool := match o with Some _ => true | None => false end.
(* ---- av_frame_move_ref ----
   From: av_frame_move_ref's contract (the 424 bytes of src copied to dst, extended_data fixed up, src reset to
   get_frame_defaults), by SiteZero.zrule_out_real.  Old rule R_mvref: the old pattern is computed on the memory
   after the stack cut, the new one before it; the old rule keeps a0, the new one makes it fresh (void). *)
Definition mv_mem (ss : sstate) (m0 : smem) : option smem :=
  match sv_ptr (sr_get (ss_regs ss) 10), sv_ptr (sr_get (ss_regs ss) 11) with
  | Some (Some bd, od), Some (Some bs, os) =>
    if Nat.eqb bd bs then None else
    match List.find (covers (Some bs) os) m0, List.find (covers (Some bd) od) m0 with
    | Some rsrc, Some _ =>
      let moved := map (fun c => mkChunk (c_off c - os + od) (c_val c)) (List.filter (in_struct os) (r_chunks rsrc)) in
      let selfext := match val_at (ss_mem ss) (Some bs) (os + 96) with Some (SOff b o) => Nat.eqb b bs && (o =? os) | _ => false end in
      let m1 := map (fun r => if covers (Some bd) od r then
                                YP09.mkRegion (r_base r) (r_lo r) (r_hi r) (r_wlo r) (r_whi r) (moved ++ YP09.cut_chunks (r_chunks r) od 424)
                              else if covers (Some bs) os r then
                                YP09.mkRegion (r_base r) (r_lo r) (r_hi r) (r_wlo r) (r_whi r) (mkChunk os (CZero 424) :: YP09.cut_chunks (r_chunks r) os 424)
                              else r) m0 in
      let m2 := if selfext then sstore m1 (Some bd) (od + 96) SZ8 (SOff bd od) else Some m1 in
      match m2 with
      | Some m2' => stores m2' (Some bs) (map (fun x => let '(o, z, v) := x in (os + o, z, v)) (FRAME_DEFAULTS (SOff bs os)))
      | None => None end
    | _, _ => None end
  | _, _ => None
  end.
Definition N_mvref : zsite :=
  ZS (fun ss gs k => is_some (mv_mem ss (ss_mem ss)))
     (fun ss => match mv_mem ss (ss_mem ss) with Some m => m | None => ss_mem ss end) (fun _ => None).
Definition R2_mvref : srule2 := zrule 512 MVREF_PC 0 N_mvref.

(* the errno word lies below the allocator ceiling (QoiCodec.codec_ERRNO_LOW's proof) *)
Lemma mv_ERRNO_LOW {rc : RunCeil} : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Proof. pose proof OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.errno_low as EL. pose proof YM05.alloc_ceiling_val as ACV. lia. Qed.

(* ================= av_frame_move_ref as a call rule =================
   TargaRules2.R2_mvref's check is only "mv_mem computes".  mv_mem accepts frames in any region (including the dead
   stack area below sp, which the callee uses before it copies) and a source whose extended_data is not its own data
   array (the contract MvRef.S_mvref covers the self-pointing profile only; on the other profile the compiled code
   keeps the copied pointer, which mv_mem's pattern would not describe).  R3_mvref adds:
     - both frames lie in live ghost blocks (in_blk_chk for 424 bytes), with different ghost bases;
     - the source's extended_data cell (offset 96) is an exact 8-byte chunk holding the source pointer itself
       (cval_at; this gives the contract's h8 h (s + 96) s), and val_at, which mv_mem uses to decide whether to store
       the redirected pointer into dst, reads the same (so the pattern takes that branch);
     - no CImg chunk lies inside the source struct in the source region (an image chunk names its bytes by absolute
       address, so it does not describe the copy at dst).
   The memory pattern, result, counter and ghost list are R2_mvref's (R3_mvref_R2). *)
Definition is_img (c : chunk) : bool := match c_val c with CImg _ => true | _ => false end.
Definition selfp (v : option sv) (bs : nat) (os : Z) : bool :=
  match v with Some (SOff b o) => Nat.eqb b bs && (o =? os) | _ => false end.
Definition noimg_chk (m : smem) (bs : nat) (os : Z) : bool :=
  match List.find (covers (Some bs) os) m with
  | Some r => forallb (fun c => negb (in_struct os c && is_img c)) (r_chunks r)
  | None => false end.
Definition mv3_chk (ss : sstate) (gs : list (nat * sv)) (k : nat) : bool :=
  is_some (mv_mem ss (ss_mem ss)) &&
  match sr_get (ss_regs ss) 10, sr_get (ss_regs ss) 11 with
  | SOff bd od, SOff bs os =>
    negb (Nat.eqb bd bs) && in_blk_chk (ss_facts ss) gs bd od (od + 424) && in_blk_chk (ss_facts ss) gs bs os (os + 424) &&
    selfp (cval_at (ss_mem ss) (Some bs) (os + 96) 8) bs os && selfp (val_at (ss_mem ss) (Some bs) (os + 96)) bs os &&
    noimg_chk (ss_mem ss) bs os
  | _, _ => false
  end.
Definition N3_mvref : zsite :=
  ZS mv3_chk (fun ss => match mv_mem ss (ss_mem ss) with Some m => m | None => ss_mem ss end) (fun _ => None).
Definition R3_mvref : srule2 := zrule 512 MVREF_PC 0 N3_mvref.
Lemma R3_mvref_R2 : forall ss gs ra k, r2_check R3_mvref ss gs ra k = true ->
  r2_check R2_mvref ss gs ra k = true /\ r2_state R3_mvref ss ra k = r2_state R2_mvref ss ra k /\
  r2_k R3_mvref k = r2_k R2_mvref k /\ r2_gs R3_mvref ss k gs = r2_gs R2_mvref ss k gs.
Proof.
intros ss gs ra k H. split; [|split; [reflexivity | split; reflexivity]].
cbn [R3_mvref R2_mvref zrule r2_check] in *. unfold zcheck in *. cbn [zs_mem zs_res zs_chk N3_mvref N_mvref z_l1] in *.
apply andb_prop in H as [H1 H2]. unfold z_l1 in *. cbn [zs_mem N3_mvref N_mvref] in *. rewrite H1. cbn [andb].
unfold mv3_chk in H2. apply andb_prop in H2 as [H2 _]. exact H2.
Qed.

(* ---------- the symbolic stores of the pattern, under a hole ---------- *)
Lemma stores_okh : forall E m b l H rs rs', mem_okh E m H rs -> stores rs b l = Some rs' ->
  Forall (fun t : Z * msize * sv => let '(o, sz, v) := t in
            chunk_ok zsegs E m (base_val E b) (mkChunk o (CVal (N.of_nat (nbytes sz)) v))) l ->
  mem_okh E m (fun x => H x /\ Forall (fun t : Z * msize * sv => let '(o, sz, _) := t in
                 ~ (base_val E b + o <= x < base_val E b + o + Z.of_nat (nbytes sz))) l) rs' /\
  skeleton rs' = skeleton rs.
Proof.
intros E m b l. induction l as [|[[o sz] v] t IH]; intros H rs rs' HM Hs Hc; cbn [stores] in Hs.
- injection Hs as <-. split; [|reflexivity]. apply (mem_okh_mono E m H); [|exact HM]. intros x Hx. split; [exact Hx | constructor].
- destruct (sstore rs b o sz v) as [rs1|] eqn:Hs1; [|discriminate]. apply Forall_cons_iff in Hc as [Hc1 Hc2].
  pose proof (sstore_okh E m H rs b o sz v rs1 HM Hs1 Hc1) as HM1.
  destruct (IH _ rs1 rs' HM1 Hs Hc2) as (HM' & Sk). split.
  + eapply mem_okh_mono; [|exact HM']. intros x ((Hx & Hw) & Hf). split; [exact Hx|]. constructor; [exact Hw | exact Hf].
  + rewrite Sk. unfold sstore in Hs1. exact (store_region_skeleton _ _ _ _ _ _ Hs1).
Qed.

(* ---------- the first step of mv_mem: chunks moved into dst, src zeroed ---------- *)
Definition mv_moved (os od : Z) (rsrc : YP09.region) : list chunk :=
  map (fun c => mkChunk (c_off c - os + od) (c_val c)) (List.filter (in_struct os) (r_chunks rsrc)).
Definition mv_f (bd bs : nat) (od os : Z) (moved : list chunk) (r : YP09.region) : YP09.region :=
  if covers (Some bd) od r then
    YP09.mkRegion (r_base r) (r_lo r) (r_hi r) (r_wlo r) (r_whi r) (moved ++ YP09.cut_chunks (r_chunks r) od 424)
  else if covers (Some bs) os r then
    YP09.mkRegion (r_base r) (r_lo r) (r_hi r) (r_wlo r) (r_whi r) (mkChunk os (CZero 424) :: YP09.cut_chunks (r_chunks r) os 424)
  else r.

Lemma covers_facts : forall b o r, covers b o r = true -> region_wf r = true ->
  r_base r = b /\ r_wlo r <= o /\ o + 424 <= r_whi r /\ r_lo r <= o /\ o + 424 <= r_hi r.
Proof.
intros b o r H Hw. unfold covers in H. repeat rewrite andb_true_iff in H. destruct H as ((H1 & H2) & H3).
apply obase_eqb_eq in H1. apply Z.leb_le in H2. apply Z.leb_le in H3.
apply region_wf_facts in Hw as (W1 & W2 & _). destruct W2 as [W2|W2]; [lia|]. repeat split; auto; lia.
Qed.
Lemma regions_wf_all : forall rs, (forall r, In r rs -> region_wf r = true) -> regions_wf rs = true.
Proof.
induction rs as [|r rs IH]; intros H; [reflexivity|]. cbn [regions_wf]. rewrite (H r (or_introl eq_refl)).
apply IH. intros r' Hr'. exact (H r' (or_intror Hr')).
Qed.
Lemma region_ok_wr : forall E (m m' : word -> option byte) r, region_ok zsegs E m r -> region_wf r = true ->
  (forall x, 0 <= x < 2 ^ 64 -> writable_at zsegs m x -> writable_at zsegs m' x) ->
  forall o, r_wlo r <= o < r_whi r -> writable_at zsegs m' (base_val E (r_base r) + o).
Proof.
intros E m m' r (R1 & R2 & R3 & _) Hw HW o Ho. apply region_wf_facts in Hw as (_ & W2 & _).
apply HW; [destruct W2 as [W2|W2]; lia | exact (R3 o Ho)].
Qed.
Lemma mv_f_skel : forall bd bs od os moved m0, skeleton (map (mv_f bd bs od os moved) m0) = skeleton m0.
Proof.
intros. unfold skeleton. rewrite map_map. apply map_ext. intros r. unfold mv_f.
destruct (covers (Some bd) od r); [reflexivity|]. destruct (covers (Some bs) os r); reflexivity.
Qed.

Lemma stores_skel : forall rs b l rs', stores rs b l = Some rs' -> skeleton rs' = skeleton rs.
Proof.
intros rs b l. revert rs. induction l as [|[[o sz] v] t IH]; intros rs rs' Hs; cbn [stores] in Hs.
- injection Hs as <-. reflexivity.
- destruct (sstore rs b o sz v) as [rs1|] eqn:Hs1; [|discriminate]. rewrite (IH rs1 rs' Hs).
  unfold sstore in Hs1. exact (store_region_skeleton _ _ _ _ _ _ Hs1).
Qed.
Lemma mv_mem_skel : forall ss m0 rs', mv_mem ss m0 = Some rs' -> skeleton rs' = skeleton m0.
Proof.
intros ss m0 rs' H. unfold mv_mem in H.
destruct (sv_ptr (sr_get (ss_regs ss) 10)) as [[[bd|] od]|]; try discriminate.
destruct (sv_ptr (sr_get (ss_regs ss) 11)) as [[[bs|] os]|]; try discriminate.
destruct (Nat.eqb bd bs); [discriminate|].
destruct (List.find (covers (Some bs) os) m0) as [rsrc|]; [|discriminate].
destruct (List.find (covers (Some bd) od) m0) as [rdst|]; [|discriminate].
cbv zeta in H.
destruct (match val_at (ss_mem ss) (Some bs) (os + 96) with Some (SOff b o) => Nat.eqb b bs && (o =? os) | _ => false end).
- match type of H with context [sstore ?m1 (Some bd) (od + 96) SZ8 (SOff bd od)] =>
    destruct (sstore m1 (Some bd) (od + 96) SZ8 (SOff bd od)) as [m2|] eqn:Hst end; [|discriminate].
  rewrite (stores_skel _ _ _ _ H). unfold sstore in Hst. rewrite (store_region_skeleton _ _ _ _ _ _ Hst).
  exact (mv_f_skel bd bs od os (mv_moved os od rsrc) m0).
- rewrite (stores_skel _ _ _ _ H). exact (mv_f_skel bd bs od os (mv_moved os od rsrc) m0).
Qed.
Lemma find_wrange : forall E m0 b o r x, List.find (covers (Some b) o) m0 = Some r ->
  base_val E (Some b) + o <= x < base_val E (Some b) + o + 424 -> in_wrange E m0 x.
Proof.
intros E m0 b o r x H Hx. apply find_some in H as [Hin Hc]. unfold covers in Hc. repeat rewrite andb_true_iff in Hc.
destruct Hc as ((H1 & H2) & H3). apply obase_eqb_eq in H1. apply Z.leb_le in H2. apply Z.leb_le in H3.
exists r. split; [exact Hin|]. rewrite H1. lia.
Qed.

Section m1.
Variables (E : env) (m mem1 : word -> option byte) (m0 : smem) (bd bs : nat) (od os d s : Z) (rsrc rdst : YP09.region).
Hypothesis HM : mem_ok zsegs E m m0.
Hypothesis Hne : bd <> bs.
Hypothesis Fs : List.find (covers (Some bs) os) m0 = Some rsrc.
Hypothesis Fd : List.find (covers (Some bd) od) m0 = Some rdst.
Hypothesis NOIMG : forallb (fun c => negb (in_struct os c && is_img c)) (r_chunks rsrc) = true.
Hypothesis Ed : d = base_val E (Some bd) + od.
Hypothesis Es : s = base_val E (Some bs) + os.
Hypothesis OUT : forall x, 0 <= x < 2 ^ 64 -> ~ (d <= x < d + 424) -> ~ (s <= x < s + 424) -> mbyte zsegs mem1 x = mbyte zsegs m x.
Hypothesis WR : forall x, 0 <= x < 2 ^ 64 -> writable_at zsegs m x -> writable_at zsegs mem1 x.
Hypothesis CPY : forall i, 0 <= i < 424 -> ~ (96 <= i < 104) -> mbyte zsegs mem1 (d + i) = mbyte zsegs m (s + i).

(* the hole after the first step: dst's extended_data (the moved chunk there names the source pointer) and every
   source byte that is not zero in mem1 (the zero chunk put over the source) *)
Definition H1 (x : Z) : Prop := (d + 96 <= x < d + 104) \/ (s <= x < s + 424 /\ mbyte zsegs mem1 x <> Some (Z_to_bv 8 0)).

Lemma mv_m1_okh : mem_okh E mem1 H1 (map (mv_f bd bs od os (mv_moved os od rsrc)) m0).
Proof.
pose proof HM as (Hwf & Hok & Hpd).
pose proof Fs as Fs'. pose proof Fd as Fd'.
apply find_some in Fs' as [Hrs Hcs]. apply find_some in Fd' as [Hrd Hcd].
destruct (covers_facts _ _ _ Hcs (regions_wf_In _ _ Hwf Hrs)) as (Bs & S1 & S2 & S3 & S4).
destruct (covers_facts _ _ _ Hcd (regions_wf_In _ _ Hwf Hrd)) as (Bd & D1 & D2 & D3 & D4).
rewrite Forall_forall in Hok.
assert (INR : forall r0 c i, In r0 m0 -> In c (r_chunks r0) -> 0 <= i < c_len c ->
   0 <= base_val E (r_base r0) + c_off c + i < 2 ^ 64).
{ intros r0 c i Hr Hc Hi. pose proof (chunk_in_extent E r0 c i (regions_wf_In _ _ Hwf Hr) Hc Hi) as X.
  destruct (Hok r0 Hr) as (R1 & R2 & _). lia. }
assert (DS : forall r0 c i, In r0 m0 -> r0 <> rsrc -> In c (r_chunks r0) -> 0 <= i < c_len c ->
   ~ (s <= base_val E (r_base r0) + c_off c + i < s + 424)).
{ intros r0 c i Hr Hn Hc Hi. pose proof (chunk_in_extent E r0 c i (regions_wf_In _ _ Hwf Hr) Hc Hi) as X.
  pose proof (pairwise_disjoint_In E m0 r0 rsrc Hpd Hr Hrs Hn) as D. unfold extent_disjoint in D. rewrite Bs in D. lia. }
assert (DD : forall r0 c i, In r0 m0 -> r0 <> rdst -> In c (r_chunks r0) -> 0 <= i < c_len c ->
   ~ (d <= base_val E (r_base r0) + c_off c + i < d + 424)).
{ intros r0 c i Hr Hn Hc Hi. pose proof (chunk_in_extent E r0 c i (regions_wf_In _ _ Hwf Hr) Hc Hi) as X.
  pose proof (pairwise_disjoint_In E m0 r0 rdst Hpd Hr Hrd Hn) as D. unfold extent_disjoint in D. rewrite Bd in D. lia. }
assert (TR : forall r0 c c', In r0 m0 -> In c (r_chunks r0) -> sub_of c' c ->
   (forall i, 0 <= i < c_len c' -> ~ (d <= base_val E (r_base r0) + c_off c' + i < d + 424) /\
                                   ~ (s <= base_val E (r_base r0) + c_off c' + i < s + 424)) ->
   chunk_okh E mem1 (base_val E (r_base r0)) H1 c').
{ intros r0 c c' Hr Hc Hsub Hfr. destruct (Hok r0 Hr) as (_ & _ & _ & R4). rewrite Forall_forall in R4.
  pose proof Hsub as (U1 & U2 & _).
  apply (sub_okh E m mem1 _ (fun _ => False) H1 c c' (chunk_ok_h _ _ _ _ _ (R4 c Hc)) Hsub).
  intros i Hi _. split; [tauto|]. destruct (Hfr i Hi) as [F1 F2].
  apply OUT; [|exact F1|exact F2].
  pose proof (INR r0 c (c_off c' - c_off c + i) Hr Hc ltac:(lia)) as X. lia. }
split; [|split].
- apply regions_wf_all. intros r Hr. apply in_map_iff in Hr as (r0 & <- & Hr0). pose proof (regions_wf_In _ _ Hwf Hr0) as Wr0.
  unfold mv_f. destruct (covers (Some bd) od r0) eqn:C1; [|destruct (covers (Some bs) os r0) eqn:C2; [|exact Wr0]].
  + destruct (covers_facts _ _ _ C1 Wr0) as (_ & _ & _ & L1 & L2).
    pose proof (proj2 (proj2 (region_wf_facts _ (regions_wf_In _ _ Hwf Hrs)))) as Wsrc.
    unfold region_wf in Wr0 |- *. cbn [r_lo r_hi r_wlo r_whi r_chunks]. apply andb_prop in Wr0 as [Wa Wb]. rewrite Wa. cbn [andb].
    change (forallb (chunk_inside r0) (mv_moved os od rsrc ++ YP09.cut_chunks (r_chunks r0) od 424) = true).
    rewrite forallb_app. apply andb_true_iff. split; [|apply cut_chunks_inside; exact Wb].
    apply forallb_forall. intros c' Hc'. unfold mv_moved in Hc'. apply in_map_iff in Hc' as (c & <- & Hc). apply filter_In in Hc as [Hc Hin].
    pose proof (proj1 (forallb_forall _ _) Wsrc c Hc) as Ci. apply chunk_inside_facts in Ci.
    unfold in_struct in Hin. apply andb_prop in Hin as [I1 I2]. apply Z.leb_le in I1. apply Z.leb_le in I2.
    unfold chunk_inside, c_len in *. cbn [c_off c_val] in *. repeat rewrite andb_true_iff. repeat split; apply Z.leb_le; lia.
  + destruct (covers_facts _ _ _ C2 Wr0) as (_ & _ & _ & L1 & L2).
    unfold region_wf in Wr0 |- *. cbn [r_lo r_hi r_wlo r_whi r_chunks]. apply andb_prop in Wr0 as [Wa Wb]. rewrite Wa. cbn [andb].
    change (forallb (chunk_inside r0) (mkChunk os (CZero 424) :: YP09.cut_chunks (r_chunks r0) os 424) = true).
    cbn [forallb]. apply andb_true_iff. split; [|apply cut_chunks_inside; exact Wb].
    unfold chunk_inside, c_len. cbn [c_off c_val cv_len]. repeat rewrite andb_true_iff. repeat split; apply Z.leb_le; lia.
- rewrite Forall_forall. intros r Hr. apply in_map_iff in Hr as (r0 & <- & Hr0). pose proof (regions_wf_In _ _ Hwf Hr0) as Wr0.
  pose proof (Hok r0 Hr0) as Or0. pose proof Or0 as (R1 & R2 & _ & R4). rewrite Forall_forall in R4.
  pose proof (region_ok_wr E m mem1 r0 Or0 Wr0 WR) as RW.
  unfold mv_f. destruct (covers (Some bd) od r0) eqn:C1.
  + destruct (covers_facts _ _ _ C1 Wr0) as (B0 & _ & _ & _ & _).
    assert (N0 : r0 <> rsrc) by (intros X; subst r0; apply Hne; congruence).
    unfold region_okh. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks]. split; [exact R1|]. split; [exact R2|]. split; [exact RW|].
    apply Forall_app. split.
    * rewrite Forall_forall. intros c' Hc'. unfold mv_moved in Hc'. apply in_map_iff in Hc' as (c & <- & Hc). apply filter_In in Hc as [Hc Hin].
      destruct (Hok rsrc Hrs) as (_ & _ & _ & Q4). rewrite Forall_forall in Q4. pose proof (Q4 c Hc) as Cc.
      pose proof (proj1 (forallb_forall _ _) NOIMG c Hc) as Hni. cbv beta in Hni. rewrite Hin in Hni. cbn [andb negb] in Hni.
      unfold in_struct in Hin. apply andb_prop in Hin as [I1 I2]. apply Z.leb_le in I1. apply Z.leb_le in I2.
      intros i Hi Hn. unfold c_len in Hi. cbn [c_val c_off] in Hi, Hn |- *. fold (c_len c) in Hi.
      rewrite B0 in Hn |- *.
      set (j := c_off c - os + i).
      assert (Hj96 : ~ (96 <= j < 104)) by (intros X; apply Hn; left; rewrite Ed; unfold j in X; lia).
      assert (Hj : 0 <= j < 424) by (unfold j; lia).
      destruct (Cc i Hi) as (b & Bc1 & Bc2). rewrite Bs in Bc1, Bc2.
      exists b. split.
      -- unfold is_img in Hni. destruct (c_val c) eqn:Hcv; [exact Bc1 | exact Bc1 | discriminate | exact Bc1].
      -- rewrite <- Bc2. replace (base_val E (Some bd) + (c_off c - os + od) + i) with (d + j) by (unfold j; lia).
         rewrite (CPY j Hj Hj96). f_equal. unfold j; lia.
    * rewrite Forall_forall. intros c' Hc'. destruct (cut_sub _ _ _ c' Hc') as (c & Hc & Hsub & Hout).
      apply (TR r0 c c' Hr0 Hc Hsub). intros i Hi. pose proof Hsub as (U1 & U2 & _). split.
      -- rewrite B0, Ed. specialize (Hout i Hi). lia.
      -- pose proof (DS r0 c (c_off c' - c_off c + i) Hr0 N0 Hc ltac:(lia)) as X. lia.
  + destruct (covers (Some bs) os r0) eqn:C2.
    * destruct (covers_facts _ _ _ C2 Wr0) as (B0 & _ & _ & _ & _).
      assert (N0 : r0 <> rdst) by (intros X; subst r0; apply Hne; congruence).
      unfold region_okh. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks]. split; [exact R1|]. split; [exact R2|]. split; [exact RW|].
      constructor.
      -- intros i Hi Hn. unfold c_len in Hi. cbn [c_val c_off cv_len] in Hi, Hn |- *. rewrite B0 in Hn |- *.
         exists (Z_to_bv 8 0). split; [reflexivity|].
         destruct (classic (mbyte zsegs mem1 (base_val E (Some bs) + os + i) = Some (Z_to_bv 8 0))) as [Z|Z]; [exact Z|].
         exfalso. apply Hn. right. split; [rewrite Es; lia | exact Z].
      -- rewrite Forall_forall. intros c' Hc'. destruct (cut_sub _ _ _ c' Hc') as (c & Hc & Hsub & Hout).
         apply (TR r0 c c' Hr0 Hc Hsub). intros i Hi. pose proof Hsub as (U1 & U2 & _). split.
         ++ pose proof (DD r0 c (c_off c' - c_off c + i) Hr0 N0 Hc ltac:(lia)) as X. lia.
         ++ rewrite B0, Es. specialize (Hout i Hi). lia.
    * assert (N1 : r0 <> rsrc) by (intros X; subst r0; rewrite Hcs in C2; discriminate).
      assert (N2 : r0 <> rdst) by (intros X; subst r0; rewrite Hcd in C1; discriminate).
      unfold region_okh. split; [exact R1|]. split; [exact R2|]. split; [exact RW|]. rewrite Forall_forall. intros c Hc.
      apply (TR r0 c c Hr0 Hc (sub_refl c)). intros i Hi. split; [exact (DD r0 c i Hr0 N2 Hc Hi) | exact (DS r0 c i Hr0 N1 Hc Hi)].
- eapply pairwise_disjoint_extents; [|exact Hpd]. rewrite map_map. apply map_ext. intros r. unfold mv_f.
  destruct (covers (Some bd) od r); [reflexivity|]. destruct (covers (Some bs) os r); reflexivity.
Qed.
End m1.

(* ---------- the stored defaults and the final hole ---------- *)
Definition fd_win (self : sv) (i : Z) : bool :=
  existsb (fun t : Z * msize * sv => let '(o, sz, _) := t in (o <=? i) && (i <? o + Z.of_nat (nbytes sz))) (FRAME_DEFAULTS self).
Definition mvz (s i : Z) : bool :=
  existsb (fun c => match c_val c with CZero l => (c_off c <=? i) && (i <? c_off c + l) | _ => false end) (mv_def s).
(* every byte of the struct is either stored by get_frame_defaults or zero in mv_def *)
Lemma mv_cover : forall self s, forallb (fun n => fd_win self (Z.of_nat n) || mvz s (Z.of_nat n)) (seq 0 424) = true.
Proof. intros self s. vm_compute. reflexivity. Qed.

Lemma cval_conv : forall E m b1 o1 b2 o2 w v1 v2, chunk_ok zsegs E m b1 (mkChunk o1 (CVal w v1)) -> b1 + o1 = b2 + o2 ->
  sv_denot E v1 = sv_denot E v2 -> chunk_ok zsegs E m b2 (mkChunk o2 (CVal w v2)).
Proof.
intros E m b1 o1 b2 o2 w v1 v2 H Hb Hv i Hi. destruct (H i Hi) as (bb & B1 & B2). exists bb.
cbn [c_off c_val cbyte] in *. rewrite <- Hv. split; [exact B1|]. replace (b2 + o2 + i) with (b1 + o1 + i) by lia. exact B2.
Qed.
Lemma soff_den : forall E b o, 0 <= u E b + o < 2 ^ 64 -> sv_denot E (SOff b o) = Z_to_bv 64 (u E b + o).
Proof.
intros E b o H. apply bv_eq. rewrite u_den. cbn [zden]. rewrite !(zc_small (u E b + o)) by lia.
rewrite Z_to_bv_unsigned. symmetry. apply bv_wrap_small. change (bv_modulus 64) with (2 ^ 64). lia.
Qed.

Lemma mv_mem_okm : forall E (m mem1 : word -> option byte) ss bd od bs os rs' d s,
  sr_get (ss_regs ss) 10 = SOff bd od -> sr_get (ss_regs ss) 11 = SOff bs os ->
  mv_mem ss (ss_mem ss) = Some rs' -> mem_ok zsegs E m (ss_mem ss) -> bd <> bs ->
  noimg_chk (ss_mem ss) bs os = true -> selfp (val_at (ss_mem ss) (Some bs) (os + 96)) bs os = true ->
  d = u E bd + od -> s = u E bs + os -> 0 <= d -> d + 424 < 2 ^ 64 -> 0 <= s -> s + 424 < 2 ^ 64 ->
  (forall x, 0 <= x < 2 ^ 64 -> ~ (d <= x < d + 424) -> ~ (s <= x < s + 424) -> mbyte zsegs mem1 x = mbyte zsegs m x) ->
  (forall x, 0 <= x < 2 ^ 64 -> writable_at zsegs m x -> writable_at zsegs mem1 x) ->
  (forall i, 0 <= i < 424 -> ~ (96 <= i < 104) -> mbyte zsegs mem1 (d + i) = mbyte zsegs m (s + i)) ->
  fld8 mem1 (d + 96) d -> Forall (chunk_ok zsegs E mem1 s) (mv_def s) ->
  mem_ok zsegs E mem1 rs'.
Proof.
intros E m mem1 ss bd od bs os rs' d s R10 R11 Hmv HM Hne Hni Hself Ed Es Hd0 Hd1 Hs0 Hs1 OUT WR CPY Hext HD.
unfold noimg_chk in Hni. destruct (List.find (covers (Some bs) os) (ss_mem ss)) as [rsrc|] eqn:Fs; [|discriminate].
unfold mv_mem in Hmv. rewrite R10, R11 in Hmv. cbn [sv_ptr] in Hmv. rewrite (proj2 (Nat.eqb_neq bd bs) Hne) in Hmv. rewrite Fs in Hmv.
destruct (List.find (covers (Some bd) od) (ss_mem ss)) as [rdst|] eqn:Fd; [|discriminate].
unfold selfp in Hself. cbv zeta in Hmv. rewrite Hself in Hmv.
match type of Hmv with context [sstore ?m1 (Some bd) (od + 96) SZ8 (SOff bd od)] =>
  destruct (sstore m1 (Some bd) (od + 96) SZ8 (SOff bd od)) as [m2|] eqn:Hst end; [|discriminate].
pose proof (mv_m1_okh E m mem1 (ss_mem ss) bd bs od os d s rsrc rdst HM Hne Fs Fd Hni Ed Es OUT WR CPY) as M1.
assert (Cext : chunk_ok zsegs E mem1 (base_val E (Some bd)) (mkChunk (od + 96) (CVal (N.of_nat (nbytes SZ8)) (SOff bd od)))).
{ change (N.of_nat (nbytes SZ8)) with 8%N. apply (chunk8_sv E mem1 _ _ _ d); [lia | rewrite Ed; apply soff_den; lia |].
  cbn [base_val]. fold (u E bd). replace (u E bd + (od + 96)) with (d + 96) by lia. exact Hext. }
pose proof (sstore_okh E mem1 _ _ _ _ _ _ _ M1 Hst Cext) as M2.
assert (Cl : Forall (fun t : Z * msize * sv => let '(o, sz, v) := t in
            chunk_ok zsegs E mem1 (base_val E (Some bs)) (mkChunk o (CVal (N.of_nat (nbytes sz)) v)))
          (map (fun x => let '(o, z, v) := x in (os + o, z, v)) (FRAME_DEFAULTS (SOff bs os)))).
{ unfold mv_def in HD. repeat (let D := fresh "D" in apply Forall_cons_iff in HD as [D HD]).
  unfold FRAME_DEFAULTS. cbn [map]. rewrite Forall_forall. intros t Ht. cbn [In] in Ht.
  repeat destruct Ht as [<-|Ht]; [..|destruct Ht]; cbv beta iota; cbn [nbytes]; try change (N.of_nat 8) with 8%N; try change (N.of_nat 4) with 4%N;
  lazymatch goal with |- chunk_ok _ _ _ _ (mkChunk (os + ?o) (CVal ?w ?v2)) =>
    lazymatch goal with Dh : chunk_ok _ _ _ _ (mkChunk o (CVal w ?v1)) |- _ =>
      apply (cval_conv E mem1 s o _ _ w v1 v2 Dh); [cbn [base_val]; fold (u E bs); lia|] end end;
  first [ rewrite (soff_den E bs os ltac:(lia)), <- Es; reflexivity
        | apply bv_eq; cbn [sv_denot]; rewrite !Z_to_bv_unsigned; reflexivity ]. }
destruct (stores_okh E mem1 (Some bs) _ _ _ _ M2 Hmv Cl) as (M3 & _).
apply (mem_okh_ok E mem1 _ rs' M3). intros x ((Hx & Hn96) & HF). unfold H1 in Hx. destruct Hx as [Hx|(Hx & Hnz)].
- apply Hn96. change (Z.of_nat (nbytes SZ8)) with 8. cbn [base_val]. fold (u E bd). lia.
- set (i := x - s). pose proof (mv_cover (SOff bs os) s) as CV. rewrite forallb_forall in CV.
  specialize (CV (Z.to_nat i) ltac:(apply in_seq; unfold i; lia)). rewrite Z2Nat.id in CV by (unfold i; lia).
  apply orb_prop in CV as [CV|CV].
  + unfold fd_win in CV. apply existsb_exists in CV as ([[o sz] v] & Hin & Hc). apply andb_prop in Hc as [Hc1 Hc2].
    apply Z.leb_le in Hc1. apply Z.ltb_lt in Hc2. rewrite Forall_forall in HF.
    assert (Hin' : In (os + o, sz, v) (map (fun x => let '(o, z, v) := x in (os + o, z, v)) (FRAME_DEFAULTS (SOff bs os)))).
    { apply in_map_iff. exists (o, sz, v). split; [reflexivity | exact Hin]. }
    specialize (HF _ Hin'). cbv beta iota in HF. apply HF. cbn [base_val]. fold (u E bs). unfold i in *. lia.
  + unfold mvz in CV. apply existsb_exists in CV as (c & Hin & Hc). destruct (c_val c) as [| l | |] eqn:Hcv; try discriminate.
    apply andb_prop in Hc as [Hc1 Hc2]. apply Z.leb_le in Hc1. apply Z.ltb_lt in Hc2.
    rewrite Forall_forall in HD. destruct (HD c Hin (i - c_off c) ltac:(unfold c_len; rewrite Hcv; cbn [cv_len]; lia)) as (b & B1 & B2).
    rewrite Hcv in B1. cbn [cbyte] in B1. injection B1 as <-. apply Hnz.
    replace x with (s + c_off c + (i - c_off c)) by (unfold i; lia). exact B2.
Qed.

Section m. Context {rc : RunCeil}.
Local Notation API := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx rc) (only parsing).
Local Notation AXr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.vnull_AX native_image_ctx rc) (only parsing).
Let MR := aa_MR API.
Let LAWS := aa_laws API.

(* two different live ghost blocks: 424-byte windows in them are disjoint *)
Lemma blk_sep : forall E L A m md G gs k b1 o1 b2 o2, facts_ok E G -> HeapInv E L A (gbx E gs) k -> MR L A m md ->
  in_blk_chk G gs b1 o1 (o1 + 424) = true -> in_blk_chk G gs b2 o2 (o2 + 424) = true -> b1 <> b2 ->
  u E b1 + o1 + 424 <= u E b2 + o2 \/ u E b2 + o2 + 424 <= u E b1 + o1.
Proof.
intros E L A m md G gs k b1 o1 b2 o2 HG (HH1 & _ & HH3) HMR H1 H2 Hne.
unfold in_blk_chk in H1, H2.
destruct (gb_lo (gbL G gs) b1) as [n1|] eqn:Hn1; [|discriminate]. destruct (gb_lo (gbL G gs) b2) as [n2|] eqn:Hn2; [|discriminate].
destruct (gb_lo_le _ _ b1 n1 (gbL_le E G gs HG) Hn1) as (s1 & Hin1 & Hle1).
destruct (gb_lo_le _ _ b2 n2 (gbL_le E G gs HG) Hn2) as (s2 & Hin2 & Hle2).
apply andb_prop in H1 as [A1 A2]. apply andb_prop in H2 as [B1 B2].
apply Z.leb_le in A1. apply Z.leb_le in A2. apply Z.leb_le in B1. apply Z.leb_le in B2.
destruct (HH1 b1 s1 Hin1) as (_ & _ & p1 & Hp1 & Hpa1). destruct (HH1 b2 s2 Hin2) as (_ & _ & p2 & Hp2 & Hpa2).
pose proof (HH3 b1 s1 b2 s2 Hin1 Hin2 Hne) as Hd.
assert (Hpn : p1 <> p2) by (intros X; subst p2; apply Hd; rewrite <- Hpa1, <- Hpa2; reflexivity).
pose proof (mr_blocks_disjoint B MR LAWS L A m md HMR) as HD. unfold blocks in HD.
destruct (pairwise_map_two ranges_disjoint (fun b => (ptr_addr L (fst b), snd b)) _ (p1, s1) (p2, s2) HD Hp1 Hp2
  ltac:(intros X; injection X as X _; exact (Hpn X))) as [D|D]; unfold ranges_disjoint in D; cbn [fst snd] in D;
  unfold u; rewrite <- Hpa1, <- Hpa2; lia.
Qed.

(* the ghost argument: (dst, src) as the registers a0, a1 denote them *)
Hypothesis HMV : s_holds API S_mvref MV_ENTRY.
Definition Gmv : glink (Z * Z) := fun E ss _ _ _ _ _ _ a =>
  match sr_get (ss_regs ss) 10, sr_get (ss_regs ss) 11 with
  | SOff bd od, SOff bs os => a = (u E bd + od, u E bs + os)
  | _, _ => False end.

Lemma mv3_pre :
  pre_ok API (Z * Z) S_mvref MV_ENTRY Gmv
    (fun ss gs ra k => zcheck (sc_stk S_mvref) MV_ENTRY N3_mvref ss gs ra (zsp ss) k && true).
Proof.
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra HI Hk Hck.
rewrite andb_true_r in Hck.
destruct HI as ((HI2 & HP) & HRL & HSV & HKL & HCN).
pose proof HI2 as ((HS & HSA & HMR & HW & HB & HH) & Hid).
pose proof Hck as Hc. unfold zcheck in Hc. repeat rewrite andb_true_iff in Hc.
destruct Hc as (((((((((((((Hpc & Hrv) & Hra) & Hcpk) & _) & _) & _) & _) & _) & _) & _) & _) & _) & Hns).
apply Z.eqb_eq in Hpc. apply sv_eqb_eq in Hra.
destruct (ss_resv ss) eqn:Hrv'; [discriminate|]. clear Hrv.
pose proof HS as (_ & _ & _ & _ & Hfrm & _ & Hregs & HM & HG).
pose proof (st_okF_mkst zsegs E ss ms HS Hrv') as Hshape. rewrite Hpc in Hshape.
pose proof (st_okF_to_legacy zsegs E ss ms HS) as HSl.
assert (STK0 : 0 <= sc_stk S_mvref) by (cbn; unfold MV_STK; lia).
destruct (@call_pre_intro_k (fp_of ms) rc B MR (sc_stk S_mvref) STK0 E ss ms L A md (zsp ss) HSl HSA HMR HW HB
  ltac:(intros Hf; rewrite Hid in Hf; discriminate) Hcpk) as (Hcpre & Hsp & Hsplo).
set (regs := ms_regs ms) in *. set (mem := ms_mem ms) in *.
split.
{ unfold f_entry, f_at, cstate. cbn [s_fx s_regs s_mem s_md]. rewrite Hshape at 1. reflexivity. }
split.
{ unfold regs. rewrite (Hregs 1%bv). change (sr_get (ss_regs ss) 1%bv) with (sr_get (ss_regs ss) 1). rewrite Hra. reflexivity. }
cbn [zs_chk N3_mvref] in Hns. unfold mv3_chk in Hns. apply andb_prop in Hns as [_ Hns].
destruct (sr_get (ss_regs ss) 10) as [| bd od | | | | | | | | | ] eqn:R10; try discriminate.
destruct (sr_get (ss_regs ss) 11) as [| bs os | | | | | | | | | ] eqn:R11; try discriminate.
repeat rewrite andb_true_iff in Hns. destruct Hns as (((((Hne & Hbd) & Hbs) & Hc96) & _) & _).
apply negb_true_iff, Nat.eqb_neq in Hne.
destruct (cval_at (ss_mem ss) (Some bs) (os + 96) 8) as [v96|] eqn:C96; [|discriminate].
unfold selfp in Hc96. destruct v96 as [| b9 o9 | | | | | | | | |]; try discriminate.
apply andb_prop in Hc96 as [Q1 Q2]. apply Nat.eqb_eq in Q1. apply Z.eqb_eq in Q2. subst b9 o9.
pose proof YM05.alloc_ceiling_val as ACV.
destruct (in_blk_ok API E L A mem md _ gs k bd od (od + 424) HG HH HMR Hbd) as (pd & sd & Hpd1 & Hpda & Hd0 & Hd1 & Hdl & Hdh).
destruct (in_blk_ok API E L A mem md _ gs k bs os (os + 424) HG HH HMR Hbs) as (ps & ss' & Hps1 & Hpsa & Hs0 & Hs1 & Hsl & Hsh).
pose proof (blk_sep E L A mem md _ gs k bd od bs os HG HH HMR Hbd Hbs Hne) as Hsep.
set (d := bv_unsigned (getr regs 10%bv)). set (s := bv_unsigned (getr regs 11%bv)).
assert (Ed : d = u E bd + od).
{ unfold d, regs. rewrite (Hregs 10%bv). change (sr_get (ss_regs ss) 10%bv) with (sr_get (ss_regs ss) 10). rewrite R10.
  rewrite u_den. cbn [zden]. rewrite !(zc_small (u E bd + od)) by lia. reflexivity. }
assert (Es : s = u E bs + os).
{ unfold s, regs. rewrite (Hregs 11%bv). change (sr_get (ss_regs ss) 11%bv) with (sr_get (ss_regs ss) 11). rewrite R11.
  rewrite u_den. cbn [zden]. rewrite !(zc_small (u E bs + os)) by lia. reflexivity. }
assert (PR : forall b o p n x, In (p, n) (user_blocks A) -> ptr_addr L p = u E b -> 0 <= o -> o + 424 <= n ->
   u E b + o <= x < u E b + o + 424 -> present mem x /\ ~ owned B L A x /\ ~ in_img B x).
{ intros b o p n x Hp Hpa Ho1 Ho2 Hx. destruct (mr_blocks B MR LAWS L A mem md p n (x - u E b) HMR Hp ltac:(lia)) as (Q1 & _ & _ & Q2).
  pose proof (ax_blocks_img AXr L A mem md p n (x - u E b) HMR Hp ltac:(lia)) as Q3.
  rewrite Hpa in Q1, Q2, Q3. replace (u E b + (x - u E b)) with x in Q1, Q2, Q3 by lia. auto. }
assert (PD : forall x, d <= x < d + 424 -> present mem x /\ ~ owned B L A x /\ ~ in_img B x).
{ intros x Hx. apply (PR bd od pd sd x Hpd1 Hpda); lia. }
assert (PS : forall x, s <= x < s + 424 -> present mem x /\ ~ owned B L A x /\ ~ in_img B x).
{ intros x Hx. apply (PR bs os ps ss' x Hps1 Hpsa); lia. }
exists (d, s). split.
{ unfold Gmv. rewrite R10, R11, Ed, Es. reflexivity. }
split.
2:{ intros h' x []. }
unfold cstate. split; [split; [exact Hfrm | split; [|exact Hcpre]]|split].
- intros i v Hn Hi. cbn [sc_a S_mvref] in Hn.
  destruct i as [|[|i]]; cbn [nth_error] in Hn; try (destruct i; discriminate); injection Hn as <-; cbn [s_regs].
  + replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity). symmetry. apply Z_to_bv_bv_unsigned.
  + replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) by (apply bv_eq; reflexivity). symmetry. apply Z_to_bv_bv_unsigned.
- intros x Hx Hs0'. cbn [sc_fp S_mvref mv_fp hs s_L s_A s_mem s_md s_regs] in Hx. unfold scratch_k in Hs0'. cbn [s_regs] in Hs0'.
  unfold spZ in Hs0'. fold regs in Hs0'. cbn [sc_stk S_mvref] in Hs0', Hsplo. unfold MV_STK in Hs0', Hsplo.
  destruct Hs0' as [Hs0'|Hs0']; [destruct Hx; lia|].
  pose proof (proj1 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFRel.errno_r_img x Hs0')) as Hi.
  destruct Hx as [Hx|Hx]; [exact (proj2 (proj2 (PD x Hx)) Hi) | exact (proj2 (proj2 (PS x Hx)) Hi)].
- cbn [sc_pre S_mvref hs s_L s_A s_mem s_md]. unfold h8. cbn [h_mem h_L h_A].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [intros i Hi; apply (present_writable B); exact (proj1 (PD (d + i) ltac:(lia)))|].
  split; [intros i Hi; exact (proj1 (proj2 (PD (d + i) ltac:(lia))))|].
  split; [intros i Hi; apply (present_writable B); exact (proj1 (PS (s + i) ltac:(lia)))|].
  split; [intros i Hi; exact (proj1 (proj2 (PS (s + i) ltac:(lia))))|].
  split; [intros i Hi; destruct (proj1 (PS (s + i) ltac:(lia))) as [b Hb']; exists b; cbn [hs h_mem s_mem]; unfold mbyte; change (ms_mem ms) with mem; rewrite Hb'; reflexivity|].
  split; [|exact Hid].
  pose proof (cval8 E mem _ _ _ _ HM C96) as F. cbn [base_val] in F. fold (u E bs) in F.
  assert (UV : U E (SOff bs os) = u E bs + os) by (unfold U; rewrite u_den; cbn [zden]; rewrite !(zc_small (u E bs + os)) by lia; reflexivity).
  rewrite UV, <- Es in F. replace (s + 96) with (u E bs + (os + 96)) by lia. exact F.
Qed.

(* the adapter: the memory of the call's return fits mv_mem's pattern *)
Lemma mv3_zs : zs_ok API (Z * Z) S_mvref MV_ENTRY Gmv N3_mvref (sc_ret S_mvref).
Proof.
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a HIW Hpc Hsp2 Hsp Hns HGl Hfpre.
pose proof HIW as (((HS & HSA & HMR & HW & HB & HH) & Hid) & _).
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & HM & HG).
pose proof Hfpre as (_ & _ & Hpre). cbn [to_fc fc_pre] in Hpre.
cbn [zs_chk N3_mvref] in Hns. unfold mv3_chk in Hns. apply andb_prop in Hns as [Hsome Hns].
destruct (mv_mem ss (ss_mem ss)) as [rs'|] eqn:Hmv; [|discriminate].
unfold Gmv in HGl.
destruct (sr_get (ss_regs ss) 10) as [| bd od | | | | | | | | | ] eqn:R10; try discriminate; try contradiction.
destruct (sr_get (ss_regs ss) 11) as [| bs os | | | | | | | | | ] eqn:R11; try discriminate; try contradiction.
subst a.
repeat rewrite andb_true_iff in Hns. destruct Hns as (((((Hne & _) & _) & _) & Hv96) & Hni).
apply negb_true_iff, Nat.eqb_neq in Hne.
cbn [sc_pre S_mvref hs cstate s_L s_A s_mem s_md] in Hpre.
destruct Hpre as (Hd0 & Hs0 & Hd1 & Hs1 & Hdisj & _).
set (d := u E bd + od) in *. set (s := u E bs + os) in *.
pose proof (mv_mem_skel _ _ _ Hmv) as Sk.
(* the two frames are in the write ranges of the call state's pattern *)
assert (FW : forall x, d <= x < d + 424 \/ s <= x < s + 424 -> in_wrange E (ss_mem ss) x).
{ pose proof Hmv as Hm2. unfold mv_mem in Hm2. rewrite R10, R11 in Hm2. cbn [sv_ptr] in Hm2.
  rewrite (proj2 (Nat.eqb_neq bd bs) Hne) in Hm2.
  destruct (List.find (covers (Some bs) os) (ss_mem ss)) as [rsrc|] eqn:Fs; [|discriminate].
  destruct (List.find (covers (Some bd) od) (ss_mem ss)) as [rdst|] eqn:Fd; [|discriminate].
  intros x [Hx|Hx]; [exact (find_wrange E _ bd od rdst x Fd Hx) | exact (find_wrange E _ bs os rsrc x Fs Hx)]. }
cbn [zs_mem zs_res N3_mvref]. rewrite Hmv.
split; [apply wdom_skel; exact Sk|].
intros h' r Hcase. cbn [sc_ret S_mvref] in Hcase.
destruct Hcase as ((HL & HA & Hmd & Hsm) & Wd & Ws & Hcp & Hx8 & Hdef). cbn [h_L h_A h_md h_mem] in HL, HA, Hmd, Hsm.
split; [exact HL|]. split; [exact HA|]. split; [exact Hmd|]. split; [exact I|].
assert (WR : forall x, 0 <= x < 2 ^ 64 -> writable_at zsegs (ms_mem ms) x -> writable_at zsegs (h_mem h') x).
{ intros x Hx Hw. destruct (classic (d <= x < d + 424)) as [F|F].
  { replace x with (d + (x - d)) by lia. apply Wd. lia. }
  destruct (classic (s <= x < s + 424)) as [G|G].
  { replace x with (s + (x - s)) by lia. apply Ws. lia. }
  apply (proj2 (Hsm x Hx ltac:(intros [Q|Q]; [exact (F Q) | exact (G Q)]))). exact Hw. }
exists (h_mem h'). split.
{ apply (mv_mem_okm E (ms_mem ms) (h_mem h') ss bd od bs os rs' d s R10 R11 Hmv HM Hne Hni Hv96 eq_refl eq_refl
    Hd0 Hd1 Hs0 Hs1).
  - intros x Hx N1 N2. exact (proj1 (Hsm x Hx ltac:(intros [Q|Q]; [exact (N1 Q) | exact (N2 Q)]))).
  - exact WR.
  - exact Hcp.
  - exact Hx8.
  - exact (Hdef E). }
split.
{ intros x Hx Hnw. assert (Hnf : ~ mv_fp (d, s) x) by (intros Q; exact (Hnw (FW x Q))).
  destruct (Hsm x Hx Hnf) as [M1 M2]. split; [exact M1 | exact M2]. }
split; [exact WR|].
intros x _ _. split; [reflexivity | tauto].
Qed.

(* ---------- THE RULE IS SOUND (no premise) ---------- *)
Theorem R3_mvref_ok : mruleL_ok API [R3_mvref].
Proof.
exact (zrule_ok API AXr (Z * Z) S_mvref MV_ENTRY Gmv N3_mvref 0%nat HMV
         ltac:(cbn; unfold MV_STK; lia) mv3_pre mv3_zs).
Qed.
End m.
End NativeWorldImage.
