(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YI04.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YI04.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YI04.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YI04.v: the statement of its U_lit, renamed U_lit7, with another proof. *)
(* Modified by Trevor Hansen, 2026-11: copied from DrvJ2Sound.v (the contributor's ANULL proof, not in this repository) for VNULL's kit, in VNULL's namespace. *)
(* LibCrop: PROVED given callee contract: R3_crop_okP (premises S_cropP fmt desc at CR_ENTRY, HF, HDI); defines S_cropP.
   Content: soundness of DecCanonLibU.R3_crop (zero crop at the record's format and descriptor) from the generic
   zero-crop contract S_cropP fmt desc of av_frame_apply_cropping.
   Template of the contributor's canonical decode-rule set (not in this repository), rendered for this decoder by
   stage_canon.py (logical name NativeWorld.Exp.Canon.LibCrop); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).
   Revision 3: source LibCrop.v.in, written by
   the script edit_lib.py from an earlier candidate of the same name
   (none of them in this repository).  No Admitted / Axiom; assumptions: Rocq
   primitives, Classical_Prop.classic, FunctionalExtensionality.functional_extensionality_dep (the latter two
   only through the root allocator proofs). *)

(* CCropRule411 (2026-11-22): CROP411, the format-7 crop rule of RULES_C, kernel-checked. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import SiteZero SiteAlloc PatFacts LinkLib.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VRulesBase ZERO12VRules.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvJCGDefs DrvJCGSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import RuleQ DecCanon.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import DecCanonLibU.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import Crop.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CropEnt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import Crop.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
Local Notation TAPI rc := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx rc) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

(* ---- the zero-crop contract of av_frame_apply_cropping at format fmt and descriptor entry desc (three planes):
   CCrop411.crop_pre7 / S_crop7 with the literal 7 -> fmt and CR_DESC7 -> desc.  At fmt 7, desc CR_DESC7 it is
   S_crop7 by conversion.  Its proof at a format is a callee obligation (CLJR: CCrop411.crop7_holds). ---- *)
Section spec. Context {rc : RunCeil}.
Variables (fmt desc : Z).
Definition crop_preP (h : hstate) (a : CropArgs) : Prop :=
  let '(f, fl, d0, d1, d2, l0, l1, l2, w, ht) := a in
  0 <= f /\ f + 376 < 2 ^ 64 /\ 0 <= fl < 2 ^ 64 /\
  1 <= d0 < 2 ^ 64 /\ 1 <= d1 < 2 ^ 64 /\ 1 <= d2 < 2 ^ 64 /\
  0 <= l0 < 2 ^ 32 /\ 0 <= l1 < 2 ^ 32 /\ 0 <= l2 < 2 ^ 32 /\ 1 <= w < 2 ^ 31 /\ 1 <= ht < 2 ^ 31 /\
  h8 h f d0 /\ h8 h (f + 8) d1 /\ h8 h (f + 16) d2 /\ h8 h (f + 24) 0 /\
  h4 h (f + 64) l0 /\ h4 h (f + 68) l1 /\ h4 h (f + 72) l2 /\
  h4 h (f + 104) w /\ h4 h (f + 108) ht /\ h4 h (f + 116) fmt /\
  h8 h (f + 344) 0 /\ h8 h (f + 352) 0 /\ h8 h (f + 360) 0 /\ h8 h (f + 368) 0 /\
  (forall x, crop_W f x -> writable_at zsegs (h_mem h) x /\ ~ owned B (h_L h) (h_A h) x) /\
  img_same h desc 112 /\
  (f + 376 <= desc \/ desc + 112 <= f).
Definition S_cropP : scontract CropArgs :=
  SC 512 (fun a => let '(f, fl, _, _, _, _, _, _, _, _) := a in [f; fl])
     (fun _ a x => let '(f, _, _, _, _, _, _, _, _, _) := a in f <= x < f + 376)
     crop_preP
     (fun h a h' r => r = 0 /\ hsame (fun _ => False) h h')
     s_noexit.
End spec.

Variable cp : canon_p.
Hypothesis HF : 0 <= cp_fmt cp < 2 ^ 32.
Hypothesis HDI : forall i, 0 <= i < 112 -> in_img B (cp_desc cp + i).
Local Notation SCP := (S_cropP (cp_fmt cp) (cp_desc cp)) (only parsing).

(* ================= CROP411: the format-7 crop rule CRulesC.R3_crop411 is sound =================
   R3_crop411 (CRulesC) is Targa's CropRule.R3_crop with frame->format the literal 7 and the descriptor bytes at
   (cp_desc cp) = av_pix_fmt_descriptors[7].  Its soundness is the same_rule_ok instance over the format-7 contract
   CCrop411.S_crop7 (crop7_holds, over the engine runs CCropEnt411.Lcr7) with the precondition adapter crop411_pre
   (Targa's crop3_pre with 47 -> 7 and CR_DESC -> (cp_desc cp)); the proof text is Targa's CropRule / QOI's
   QoiCropRule (helpers copied, renamed with a 7 suffix). *)

(* copied: TargaShortClosed.img_chk_sound (for CDecRules.img_chk, the same definition) *)
Lemma img_chk_sound7 : forall E m rs a n, mem_ok zsegs E m rs -> img_chk rs a n = true ->
  forall i, 0 <= i < n -> exists b, seg_rom zsegs (Z_to_bv 64 (a + i)) = Some b /\ mbyte zsegs m (a + i) = Some b.
Proof.
intros E m rs a n (_ & Hok & _) H i Hi. unfold img_chk in H. apply existsb_exists in H as (r & Hr & H).
apply andb_prop in H as [Hb H]. apply existsb_exists in H as (c & Hc & H).
destruct (c_val c) as [| |l|] eqn:Hcv; try discriminate. apply andb_prop in H as [H1 H2].
apply Z.leb_le in H1. apply Z.leb_le in H2. apply obase_eqb_eq in Hb.
rewrite Forall_forall in Hok. destruct (Hok r Hr) as (_ & _ & _ & Hch). rewrite Forall_forall in Hch.
destruct (Hch c Hc (a + i - c_off c) ltac:(unfold c_len; rewrite Hcv; cbn [cv_len]; lia)) as (b & B1 & B2).
rewrite Hcv in B1. cbn [cbyte] in B1. unfold img_byte in B1. rewrite Hb in B1, B2. cbn [base_val] in B1, B2.
replace (0 + c_off c + (a + i - c_off c)) with (a + i) in B1, B2 by lia. exists b. split; assumption.
Qed.

(* ---------- helpers (CropRule.v): a readable cell holds some value ---------- *)
Ltac ofnc := repeat match goal with |- context [Z.of_nat ?n] => let c := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with c end.
Ltac pow2c := repeat match goal with |- context [2 ^ ?e] => let c := eval vm_compute in (2 ^ e) in change (2 ^ e) with c end.
Lemma bytes_word4_7 : forall (m : word -> option byte) a, (forall i, 0 <= i < 4 -> exists b, mbyte zsegs m (a + i) = Some b) ->
  exists v, 0 <= v < 2 ^ 32 /\ fld4 m a v.
Proof.
intros m a H.
destruct (H 0 ltac:(lia)) as [b0 H0]. destruct (H 1 ltac:(lia)) as [b1 H1]. destruct (H 2 ltac:(lia)) as [b2 H2].
destruct (H 3 ltac:(lia)) as [b3 H3].
pose proof (bv_unsigned_in_range 8 b0) as R0. pose proof (bv_unsigned_in_range 8 b1) as R1. pose proof (bv_unsigned_in_range 8 b2) as R2.
pose proof (bv_unsigned_in_range 8 b3) as R3.
change (bv_modulus 8) with 256 in *.
set (x0 := bv_unsigned b0) in *. set (x1 := bv_unsigned b1) in *. set (x2 := bv_unsigned b2) in *. set (x3 := bv_unsigned b3) in *.
exists (x0 + 256 * x1 + 256 * 256 * x2 + 16777216 * x3).
split; [pow2c; lia|]. intros k Hk.
assert (BB : forall (b : byte) z, z = bv_unsigned b -> Z_to_bv 8 z = b) by (intros b z ->; apply Z_to_bv_bv_unsigned).
do 4 (destruct k as [|k]; [
  ofnc; first [rewrite H0 | rewrite H1 | rewrite H2 | rewrite H3]; f_equal; symmetry; apply BB;
  unfold le_byte; ofnc; rewrite Z.shiftr_div_pow2 by lia; pow2c; fold x0 x1 x2 x3; Z.div_mod_to_equations; lia |]).
lia.
Qed.
Lemma crz_at_sound7 : forall E m rs b o n, mem_ok zsegs E m rs -> zero_at rs b o n = true ->
  forall i, 0 <= i < n -> mbyte zsegs m (base_val E b + o + i) = Some (Z_to_bv 8 0).
Proof.
intros E m rs b o n (_ & Hok & _) H i Hi. unfold zero_at in H. apply existsb_exists in H as (r & Hr & H).
apply andb_prop in H as [Hb H]. apply existsb_exists in H as (c & Hc & H). apply obase_eqb_eq in Hb.
rewrite Forall_forall in Hok. destruct (Hok r Hr) as (_ & _ & _ & Hch). rewrite Forall_forall in Hch. rewrite Hb in Hch.
destruct (c_val c) as [w v|l| |] eqn:Hcv; try discriminate.
- destruct v as [z| | | | | | | | | |]; try discriminate. destruct z; try discriminate.
  apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2.
  destruct (Hch c Hc i ltac:(unfold c_len; rewrite Hcv; cbn [cv_len]; lia)) as (bb & B1 & B2).
  rewrite Hcv in B1. cbn [cbyte sv_denot] in B1. rewrite H1 in B2. rewrite B2, <- B1.
  unfold byte_of_word. rewrite Z_to_bv_unsigned. change (bv_wrap 64 0) with 0. rewrite Z.shiftr_0_l. reflexivity.
- apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  destruct (Hch c Hc (o + i - c_off c) ltac:(unfold c_len; rewrite Hcv; cbn [cv_len]; lia)) as (bb & B1 & B2).
  rewrite Hcv in B1. cbn [cbyte] in B1. injection B1 as <-.
  replace (base_val E b + c_off c + (o + i - c_off c)) with (base_val E b + o + i) in B2 by lia. exact B2.
Qed.
Lemma crz8_sound7 : forall E m rs b o, mem_ok zsegs E m rs -> zero8 rs b o = true -> fld8 m (base_val E b + o) 0.
Proof.
intros E m rs b o HM H k Hk.
assert (Z0 : Z_to_bv 8 (le_byte 0 8 k) = Z_to_bv 8 0) by (do 8 (destruct k as [|k]; [reflexivity|]); lia).
rewrite Z0. unfold zero8 in H. apply orb_prop in H as [H|H].
- exact (crz_at_sound7 E m rs b o 8 HM H (Z.of_nat k) ltac:(lia)).
- apply andb_prop in H as [H1 H2]. destruct (Z_lt_ge_dec (Z.of_nat k) 4) as [Lo|Hi].
  + exact (crz_at_sound7 E m rs b o 4 HM H1 (Z.of_nat k) ltac:(lia)).
  + pose proof (crz_at_sound7 E m rs b (o + 4) 4 HM H2 (Z.of_nat k - 4) ltac:(lia)) as Q.
    replace (base_val E b + (o + 4) + (Z.of_nat k - 4)) with (base_val E b + o + Z.of_nat k) in Q by lia. exact Q.
Qed.
Lemma U_lit7 : forall E z, 0 <= z < 2 ^ 64 -> U E (SLit z) = z.
Proof. intros E z Hz. unfold U. cbn [sv_denot]. rewrite unsigned_lit, zcanon_small by lia. reflexivity. Qed.
Lemma pos31_ok7 : forall E G v, facts_ok E G -> pos31 G v = true -> 1 <= U E v < 2 ^ 31.
Proof.
intros E G v HG H. unfold pos31 in H. apply orb_prop in H as [H|H].
- destruct v as [z| a o | | | | | | | | |]; try discriminate.
  + apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. rewrite U_lit7 by lia. lia.
  + destruct o; try discriminate. destruct (fact_of (f_atoms G) a) as [fa|] eqn:Hf; [|discriminate].
    apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
    destruct HG as (HGa & _). destruct (fact_of_sound E _ a fa HGa Hf) as (Hr & _).
    unfold U. rewrite OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.FnBaseH.denot_off0. lia.
- apply andb_prop in H as [H1 H2]. pose proof (ltu31_ok E G v HG H1) as R.
  pose proof (dec_true_ok E G _ _ _ HG H2) as Hb. cbn [branch_taken] in Hb. apply negb_true_iff in Hb.
  unfold bv_ltu in Hb. apply Z.ltb_ge in Hb. fold (U E v) (U E (SLit 1)) in Hb. rewrite (U_lit7 E 1) in Hb by lia. lia.
Qed.
(* copied: TargaRules2Sound.same_rule_ok7 ("literal result, nothing changes" rules from any contract that says so) *)
Section same. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Hypothesis AX : AllocExtra B MR.
Theorem same_rule_ok7 : forall Args (S : scontract Args) PC (G : glink Args) chk (z : Z) (step : nat),
  s_holds API S PC -> 0 <= sc_stk S ->
  pre_ok API Args S PC G (fun ss gs ra k =>
     r2_check (zrule (sc_stk S) PC step (ZS chk ss_mem (fun _ => Some (SLit z)))) ss gs ra k && true) ->
  (forall h a h' r, sc_pre S h a -> sc_ret S h a h' r -> Z_to_bv 64 r = Z_to_bv 64 z /\ hsame (fun _ => False) h h') ->
  mruleL_ok API [zrule (sc_stk S) PC step (ZS chk ss_mem (fun _ => Some (SLit z)))].
Proof.
intros Args S PC G chk z step SH STK0 Hpre Hret.
apply (mrule_of_outcomes API Args S PC G
  [(zrule (sc_stk S) PC step (ZS chk ss_mem (fun _ => Some (SLit z))),
    fun h (_ : Args) h' r => Z_to_bv 64 r = Z_to_bv 64 z /\ hsame (fun _ => False) h h')] SH).
- constructor; [|constructor]. intros k. cbn [fst zrule r2_k]. lia.
- exact Hpre.
- intros h a h' r Hp Hr. constructor. exact (Hret h a h' r Hp Hr).
- constructor; [|constructor]. exact (zrule_same_real API AX Args S PC G chk z step STK0).
Qed.
End same.
Section m. Context {rc : RunCeil}.
Local Notation API := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx rc) (only parsing).
Local Notation AXr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.vnull_AX native_image_ctx rc) (only parsing).
Let MR := aa_MR API.
Let LAWS := aa_laws API.

Lemma plane_ok7 : forall E L A m md G gs k rs bF o, facts_ok E G -> HeapInv E L A (gbx E gs) k -> MR L A m md ->
  mem_ok zsegs E m rs -> plane_chk G gs rs bF o = true -> exists d, 1 <= d < 2 ^ 64 /\ fld8 m (u E bF + o) d.
Proof.
intros E L A m md G gs k rs bF o HG HH HMR HM H. unfold plane_chk in H.
destruct (cval_at rs (Some bF) o 8) as [v|] eqn:C; [|discriminate].
destruct v as [| bd od | | | | | | | | |]; try discriminate.
destruct (in_blk_ok API E L A m md G gs k bd od od HG HH HMR H) as (p & s & _ & _ & Ho0 & Ho1 & Hl & Hh).
pose proof YM05.alloc_ceiling_val as ACV.
pose proof (cval8 E m rs _ _ _ HM C) as F. cbn [base_val] in F. fold (u E bF) in F.
assert (UV : U E (SOff bd od) = u E bd + od) by (unfold U; rewrite u_den; cbn [zden]; rewrite !(zc_small (u E bd + od)) by lia; reflexivity).
rewrite UV in F. exists (u E bd + od). split; [lia | exact F].
Qed.

Definition GtrueC7 : glink CropArgs := fun _ _ _ _ _ _ _ _ _ => True.
Lemma crop411_pre :
  pre_ok API CropArgs SCP CR_ENTRY GtrueC7
    (fun ss gs ra k => zcheck (sc_stk SCP) CR_ENTRY (N3_crop cp) ss gs ra (zsp ss) k && true).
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
assert (STK0 : 0 <= sc_stk SCP) by (cbn; lia).
destruct (@call_pre_intro_k (fp_of ms) rc B MR (sc_stk SCP) STK0 E ss ms L A md (zsp ss) HSl HSA HMR HW HB
  ltac:(intros Hf; rewrite Hid in Hf; discriminate) Hcpk) as (Hcpre & Hsp & Hsplo).
set (regs := ms_regs ms) in *. set (mem := ms_mem ms) in *.
split.
{ unfold f_entry, f_at, cstate. cbn [s_fx s_regs s_mem s_md]. rewrite Hshape at 1. reflexivity. }
split.
{ unfold regs. rewrite (Hregs 1%bv). change (sr_get (ss_regs ss) 1%bv) with (sr_get (ss_regs ss) 1). rewrite Hra. reflexivity. }
cbn [zs_chk N3_crop] in Hns. unfold crop_chk3 in Hns. apply andb_prop in Hns as [_ Hns].
destruct (sr_get (ss_regs ss) 10) as [| bF oF | | | | | | | | | ] eqn:R10; try discriminate.
cbv zeta in Hns. repeat rewrite andb_true_iff in Hns.
destruct Hns as ((((((((((Hb & P0) & P1) & P2) & Z3) & Hwhf) & C0) & C1) & C2) & C3) & Himg).
destruct (cval_at (ss_mem ss) (Some bF) (oF + 104) 4) as [vw|] eqn:Cw; [|discriminate].
destruct (cval_at (ss_mem ss) (Some bF) (oF + 108) 4) as [vh|] eqn:Ch; [|discriminate].
destruct (cval_at (ss_mem ss) (Some bF) (oF + 116) 4) as [vf|] eqn:Cf; [|discriminate].
destruct vf as [zf| | | | | | | | | |]; try discriminate.
repeat rewrite andb_true_iff in Hwhf. destruct Hwhf as ((Hzf & Pw) & Ph). apply Z.eqb_eq in Hzf. subst zf.
pose proof YM05.alloc_ceiling_val as ACV.
destruct (in_blk_ok API E L A mem md _ gs k bF oF (oF + 376) HG HH HMR Hb) as (pf & sf & Hpf1 & Hpfa & Ho0 & Ho1 & Hcl & Hch).
set (f := bv_unsigned (getr regs 10%bv)). set (fl := bv_unsigned (getr regs 11%bv)).
assert (Ef : f = u E bF + oF).
{ unfold f, regs. rewrite (Hregs 10%bv). change (sr_get (ss_regs ss) 10%bv) with (sr_get (ss_regs ss) 10). rewrite R10.
  rewrite u_den. cbn [zden]. rewrite !(zc_small (u E bF + oF)) by lia. reflexivity. }
assert (PRES : forall x, f <= x < f + 376 -> present mem x /\ ~ owned B L A x).
{ intros x Hx. destruct (mr_blocks B MR LAWS L A mem md pf sf (x - u E bF) HMR Hpf1 ltac:(lia)) as (Q1 & _ & _ & Q2).
  rewrite Hpfa in Q1, Q2. replace (u E bF + (x - u E bF)) with x in Q1, Q2 by lia. split; assumption. }
assert (RD : forall x, f <= x < f + 376 -> exists b, mbyte zsegs mem x = Some b).
{ intros x Hx. destruct (proj1 (PRES x Hx)) as [b Hb']. exists b. unfold mbyte. rewrite Hb'. reflexivity. }
assert (NIMG : forall x, f <= x < f + 376 -> ~ in_img B x).
{ intros x Hx. pose proof (ax_blocks_img AXr L A mem md pf sf (x - u E bF) HMR Hpf1 ltac:(lia)) as Q.
  rewrite Hpfa in Q. replace (u E bF + (x - u E bF)) with x in Q by lia. exact Q. }
destruct (plane_ok7 E L A mem md _ gs k _ bF oF HG HH HMR HM P0) as (d0 & Rd0 & Fd0).
destruct (plane_ok7 E L A mem md _ gs k _ bF (oF + 8) HG HH HMR HM P1) as (d1 & Rd1 & Fd1).
destruct (plane_ok7 E L A mem md _ gs k _ bF (oF + 16) HG HH HMR HM P2) as (d2 & Rd2 & Fd2).
destruct (bytes_word4_7 mem (f + 64) ltac:(intros i Hi; apply RD; lia)) as (l0 & Rl0 & Fl0).
destruct (bytes_word4_7 mem (f + 68) ltac:(intros i Hi; apply RD; lia)) as (l1 & Rl1 & Fl1).
destruct (bytes_word4_7 mem (f + 72) ltac:(intros i Hi; apply RD; lia)) as (l2 & Rl2 & Fl2).
pose proof (pos31_ok7 E _ _ HG Pw) as Rw. pose proof (pos31_ok7 E _ _ HG Ph) as Rh.
assert (ZF : forall o, zero8 (ss_mem ss) (Some bF) (oF + o) = true -> fld8 mem (f + o) 0).
{ intros o Hz. pose proof (crz8_sound7 E mem _ _ _ HM Hz) as F. cbn [base_val] in F. fold (u E bF) in F.
  replace (f + o) with (u E bF + (oF + o)) by lia. exact F. }
assert (C4 : forall o v, cval_at (ss_mem ss) (Some bF) (oF + o) 4 = Some v -> U E v < 2 ^ 32 -> fld4 mem (f + o) (U E v)).
{ intros o v Hc Hv. pose proof (cval4 E mem _ _ _ _ HM Hc Hv) as F. cbn [base_val] in F. fold (u E bF) in F.
  replace (f + o) with (u E bF + (oF + o)) by lia. exact F. }
exists (f, fl, d0, d1, d2, l0, l1, l2, U E vw, U E vh). split; [exact I|]. split.
2:{ intros h' x []. }
unfold cstate. split; [split; [exact Hfrm | split; [|exact Hcpre]]|split].
- intros i v Hn Hi. cbn [sc_a S_cropP] in Hn.
  destruct i as [|[|i]]; cbn [nth_error] in Hn; try (destruct i; discriminate); injection Hn as <-; cbn [s_regs].
  + replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity). symmetry. apply Z_to_bv_bv_unsigned.
  + replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) by (apply bv_eq; reflexivity). symmetry. apply Z_to_bv_bv_unsigned.
- intros x Hx Hs0. cbn [sc_fp S_cropP hs s_L s_A s_mem s_md s_regs] in Hx. unfold scratch_k in Hs0. cbn [s_regs] in Hs0.
  unfold spZ in Hs0. fold regs in Hs0. cbn [sc_stk S_cropP] in Hs0, Hsplo.
  destruct Hs0 as [Hs0|Hs0]; [lia|].
  exact (NIMG x Hx (proj1 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFRel.errno_r_img x Hs0))).
- cbn [sc_pre S_cropP crop_preP hs s_L s_A s_mem s_md]. unfold h8, h4. cbn [h_mem h_L h_A].
  pose proof (bv_unsigned_in_range 64 (getr regs 11%bv)) as Rfl. change (bv_modulus 64) with (2 ^ 64) in Rfl. fold fl in Rfl.
  split; [lia|]. split; [lia|]. split; [exact Rfl|].
  split; [exact Rd0|]. split; [exact Rd1|]. split; [exact Rd2|]. split; [exact Rl0|]. split; [exact Rl1|]. split; [exact Rl2|].
  split; [exact Rw|]. split; [exact Rh|].
  split; [replace f with (u E bF + oF) by lia; exact Fd0|].
  split; [replace (f + 8) with (u E bF + (oF + 8)) by lia; exact Fd1|].
  split; [replace (f + 16) with (u E bF + (oF + 16)) by lia; exact Fd2|].
  split; [exact (ZF 24 Z3)|].
  split; [exact Fl0|]. split; [exact Fl1|]. split; [exact Fl2|].
  split; [exact (C4 104 vw Cw ltac:(lia))|]. split; [exact (C4 108 vh Ch ltac:(lia))|].
  split; [pose proof (C4 116 (SLit (cp_fmt cp)) Cf ltac:(rewrite U_lit7 by lia; lia)) as F; rewrite U_lit7 in F by lia; exact F|].
  split; [exact (ZF 344 C0)|]. split; [exact (ZF 352 C1)|]. split; [exact (ZF 360 C2)|]. split; [exact (ZF 368 C3)|].
  split.
  { intros x Hx. unfold crop_W in Hx. destruct (PRES x ltac:(lia)) as [Q1 Q2]. split; [apply (present_writable B); exact Q1 | exact Q2]. }
  split.
  { intros i Hi. cbn [h_mem]. destruct (img_chk_sound7 E mem _ _ _ HM Himg i Hi) as (bb & R & M). unfold img_byte. rewrite R. exact M. }
  destruct (Z_le_gt_dec (f + 376) (cp_desc cp)) as [|G1]; [left; assumption|].
    destruct (Z_le_gt_dec ((cp_desc cp) + 112) f) as [|G2]; [right; assumption|]. exfalso.
    apply (NIMG (Z.max f (cp_desc cp)) ltac:(lia)). replace (Z.max f (cp_desc cp)) with ((cp_desc cp) + (Z.max f (cp_desc cp) - (cp_desc cp))) by lia. apply HDI. lia.
Qed.

(* ---------- THE RULE IS SOUND (no premise) ---------- *)
Hypothesis HCROP : s_holds API SCP CR_ENTRY.
Theorem R3_crop_okP : mruleL_ok API [R3_crop cp].
Proof.
exact (same_rule_ok7 API AXr CropArgs SCP CR_ENTRY GtrueC7 (crop_chk3 cp) 0 0%nat HCROP
         ltac:(cbn; lia) crop411_pre
         (fun h a h' r _ Hr => conj (f_equal (Z_to_bv 64) (proj1 Hr)) (proj2 Hr))).
Qed.
End m.
End NativeWorldImage.
