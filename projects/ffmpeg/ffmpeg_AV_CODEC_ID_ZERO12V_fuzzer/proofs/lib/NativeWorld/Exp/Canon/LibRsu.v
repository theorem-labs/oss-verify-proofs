(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from DrvJ2Sound.v (the ANULL run dir's tmp/t) for VNULL's kit, in VNULL's namespace. *)
(* LibRsu: PROVED given callee contracts: R5_rsu_ok, R4_rsu_ok (premises S_refstruct_unref1, S_rsu_null).
   Content: soundness of DecCanonLibU.R4_rsu (av_refstruct_unref, null and live arms).
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/LibRsu.v (logical NativeWorld.Exp.Canon.LibRsu); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).
   Stage D of revision 3 (runs/sets-rev3b, B068 link 2): source runs/sets-rev3/canon/src/lib/LibRsu.v.in, written by
   runs/sets-rev3/canon/scripts/edit_lib.py from the candidate runs/lib-rules2/templates/LibRsu.v.in (job lib-rules2;
   scratch modules of runs/cljr-control-root/theories/LibRules).  No Admitted / Axiom; assumptions: Rocq
   primitives, Classical_Prop.classic, FunctionalExtensionality.functional_extensionality_dep (the latter two
   only through the root allocator proofs). *)

(* QOI port (2026-11-20, scratch) of the Targa root's Codec/Link/RsuRule4.v: av_refstruct_unref, both branches, as one
   closed harness call rule R4_rsu (NULL path CRsuNullRule.R3_rsu_null; free path R5_rsu over SiteFree.frule and
   Alloc/RsUn.S_refstruct_unref1).  av_refstruct_unref is code-identical in both binaries (Targa 0x9c0a4, QOI 0x99d94).
   Preamble: Link/RuleQ.v's.  Changes from the Targa text besides namespaces:
     - lit_at (Dec4Chk), bow0 / lit_at_bytes / lit8 (Dec4ChkS) and bytes_word8 with its two tactics (CropRule) are
       copied here verbatim (their Targa modules are decoder modules);
     - codec_IMG_64 (TargaCodecFacts) is restated as rsu_IMG_64 (QoiCodec.codec_IMG64's proof);
     - the decoder table RULES4Y (DEC4 and the other library rules) is not ported;
     - the closed form P2f4_refstruct_unref_holds is stated for every side condition Q rather than Dec4Room.Q4. *)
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
From Stdlib Require Import Classical_Prop.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvJCDefs DrvJCSound DrvJCGDefs DrvJCGSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.FnBaseH.
From LinuxProcessSemantics.Riscv Require Import Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvLRSoundW.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ZdenBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang Conseq.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import RuleQ.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216.Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import SiteZero SiteAlloc.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.
Local Notation InvLW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRSoundW.InvLW native_image_ctx) (only parsing).
Local Notation pblk_disj := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.pblk_disj native_image_ctx) (only parsing).
Local Notation gbx := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.gbx (only parsing).
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import LinkLib SiteHeap SiteFree WinPat RsuNull.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import LibRsuNull.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import LibRulesEnt ZERO12VRulesBase ZERO12VRules.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FrRun UnRun RsRun.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import FreeChain Fr RsUn.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFRel.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YO10.

(* ---- from the Targa root's Dec4Chk / Dec4ChkS (decoder-neutral, verbatim): literal cells ---- *)
Definition lit_at (rs : smem) (b : option nat) (o n v : Z) : bool :=
  existsb (fun r => obase_eqb (r_base r) b &&
    existsb (fun c => match c_val c with
                      | CVal w (SLit z) => (c_off c =? o) && (Z.of_N w =? n) && (z =? v)
                      | CZero l => (v =? 0) && (c_off c <=? o) && (o + n <=? c_off c + l)
                      | _ => false end) (r_chunks r)) rs.
Lemma bow0 : forall i, byte_of_word (Z_to_bv 64 0) i = Z_to_bv 8 0.
Proof. intros i. unfold byte_of_word. rewrite unsigned_lit, zcanon_small by lia. rewrite Z.shiftr_0_l. reflexivity. Qed.
Lemma lit_at_bytes : forall E m rs b o n v, mem_ok zsegs E m rs -> lit_at rs b o n v = true ->
  forall i, 0 <= i < n -> mbyte zsegs m (base_val E b + o + i) = Some (byte_of_word (Z_to_bv 64 v) i).
Proof.
intros E m rs b o n v (_ & Hok & _) H i Hi. unfold lit_at in H. apply existsb_exists in H as (r & Hr & H).
apply andb_prop in H as [Hb H]. apply existsb_exists in H as (c & Hc & H). apply obase_eqb_eq in Hb.
rewrite Forall_forall in Hok. destruct (Hok r Hr) as (_ & _ & _ & Hch). rewrite Forall_forall in Hch. rewrite Hb in Hch.
destruct (c_val c) as [w sv0|l| |] eqn:Hcv; try discriminate.
- destruct sv0 as [z| | | | | | | | | |]; try discriminate.
  repeat rewrite andb_true_iff in H. destruct H as ((H1 & H2) & H3). apply Z.eqb_eq in H1, H2, H3. subst z.
  destruct (Hch c Hc i ltac:(unfold c_len; rewrite Hcv; cbn [cv_len]; lia)) as (bb & B1 & B2).
  rewrite Hcv in B1. cbn [cbyte sv_denot] in B1. injection B1 as <-. rewrite H1 in B2. exact B2.
- repeat rewrite andb_true_iff in H. destruct H as ((H1 & H2) & H3). apply Z.eqb_eq in H1. apply Z.leb_le in H2, H3. subst v.
  destruct (Hch c Hc (o + i - c_off c) ltac:(unfold c_len; rewrite Hcv; cbn [cv_len]; lia)) as (bb & B1 & B2).
  rewrite Hcv in B1. cbn [cbyte] in B1. injection B1 as <-.
  replace (base_val E b + c_off c + (o + i - c_off c)) with (base_val E b + o + i) in B2 by lia. rewrite B2, bow0. reflexivity.
Qed.
Lemma lit8 : forall E m rs b o v, mem_ok zsegs E m rs -> lit_at rs b o 8 v = true -> 0 <= v < 2 ^ 64 ->
  fld8 m (base_val E b + o) v.
Proof.
intros E m rs b o v HM H Hv k Hk. unfold fld8, word_mem. rewrite (lit_at_bytes E m rs b o 8 v HM H (Z.of_nat k) ltac:(lia)).
rewrite byte8 by lia. reflexivity.
Qed.

(* ---- from the Targa root's CropRule (decoder-neutral, verbatim): a readable cell holds some value ---- *)
Ltac ofnc := repeat match goal with |- context [Z.of_nat ?n] => let c := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with c end.
Ltac pow2c := repeat match goal with |- context [2 ^ ?e] => let c := eval vm_compute in (2 ^ e) in change (2 ^ e) with c end.
Lemma bytes_word8 : forall (m : word -> option byte) a, (forall i, 0 <= i < 8 -> exists b, mbyte zsegs m (a + i) = Some b) ->
  exists v, 0 <= v < 2 ^ 64 /\ fld8 m a v.
Proof.
intros m a H.
destruct (H 0 ltac:(lia)) as [b0 H0]. destruct (H 1 ltac:(lia)) as [b1 H1]. destruct (H 2 ltac:(lia)) as [b2 H2].
destruct (H 3 ltac:(lia)) as [b3 H3]. destruct (H 4 ltac:(lia)) as [b4 H4]. destruct (H 5 ltac:(lia)) as [b5 H5].
destruct (H 6 ltac:(lia)) as [b6 H6]. destruct (H 7 ltac:(lia)) as [b7 H7].
pose proof (bv_unsigned_in_range 8 b0) as R0. pose proof (bv_unsigned_in_range 8 b1) as R1. pose proof (bv_unsigned_in_range 8 b2) as R2.
pose proof (bv_unsigned_in_range 8 b3) as R3. pose proof (bv_unsigned_in_range 8 b4) as R4. pose proof (bv_unsigned_in_range 8 b5) as R5.
pose proof (bv_unsigned_in_range 8 b6) as R6. pose proof (bv_unsigned_in_range 8 b7) as R7.
change (bv_modulus 8) with 256 in *.
set (x0 := bv_unsigned b0) in *. set (x1 := bv_unsigned b1) in *. set (x2 := bv_unsigned b2) in *. set (x3 := bv_unsigned b3) in *.
set (x4 := bv_unsigned b4) in *. set (x5 := bv_unsigned b5) in *. set (x6 := bv_unsigned b6) in *. set (x7 := bv_unsigned b7) in *.
exists (x0 + 256 * x1 + 256 * 256 * x2 + 16777216 * x3 + 4294967296 * x4 + 1099511627776 * x5 + 281474976710656 * x6 + 72057594037927936 * x7).
split; [pow2c; lia|]. intros k Hk.
assert (BB : forall (b : byte) z, z = bv_unsigned b -> Z_to_bv 8 z = b) by (intros b z ->; apply Z_to_bv_bv_unsigned).
do 8 (destruct k as [|k]; [
  ofnc; first [rewrite H0 | rewrite H1 | rewrite H2 | rewrite H3 | rewrite H4 | rewrite H5 | rewrite H6 | rewrite H7]; f_equal; symmetry; apply BB;
  unfold le_byte; ofnc; rewrite Z.shiftr_div_pow2 by lia; pow2c; fold x0 x1 x2 x3 x4 x5 x6 x7; Z.div_mod_to_equations; lia |]).
lia.
Qed.

(* ---- TargaCodecFacts.codec_IMG_64, for this image (QoiCodec.codec_IMG64's proof) ---- *)
Lemma rsu_IMG_64 : forall a, in_img B a -> 0 <= a < 2 ^ 64.
Proof. intros a H. pose proof (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.B1_img_range native_image_ctx a H). lia. Qed.

(* ================= av_refstruct_unref, both branches, closed (2026-11-19) =================
   R4_rsu replaces TargaRules.R_rsu2 in the frames-class table.  Its check is R_rsu2's check (rsu_check2) and, by the
   branch of the pointer cell *objp (rsu_isnull: the cell is a zero chunk):
     NULL      CRsuNullRule.R3_rsu_null's check (the cell lies in a live ghost block; 256 bytes of stack, S_rsu_null);
     non-NULL  R5_rsu's check: SiteFree.frule at 8,192 bytes of stack (Alloc/RsUn.S_refstruct_unref1 reaches av_free
               and free) over the site N5_rsu: *objp an exact 8-byte chunk SOff f 32, the cell in a live ghost block
               other than f, f a ghost block of exactly 72 bytes, the RefCount header literal (refcount 1, free_cb =
               decode_data_free, free = av_free, the object's hwaccel_priv_free (f + 64) NULL), and the return pattern:
               f's regions dropped, the cell stored 0; the ghost entry f dropped.
   Return state, ghost list and counter follow the branch.  Relation to R_rsu2: R4_rsu_R2. *)
Definition RSU1_STK : Z := 8192.
Definition rsu_parts (ss : sstate) : option (nat * Z * nat) :=
  match sr_get (ss_regs ss) 10 with
  | SOff bo oo => match val_at (ss_mem ss) (Some bo) oo with Some (SOff f 32) => Some (bo, oo, f) | _ => None end
  | _ => None end.
Definition rsu_fb (ss : sstate) : nat := match rsu_parts ss with Some (_, _, f) => f | None => 0%nat end.
Definition rsu_m0 (ss : sstate) (f : nat) : smem := List.filter (fun r => negb (obase_eqb (r_base r) (Some f))) (ss_mem ss).
Definition rsu_mem5 (ss : sstate) : smem :=
  match rsu_parts ss with
  | Some (bo, oo, f) => match sstore (rsu_m0 ss f) (Some bo) oo SZ8 (SLit 0) with Some m1 => m1 | None => ss_mem ss end
  | None => ss_mem ss end.
Definition rsu_chk5 (ss : sstate) (gs : list (nat * sv)) (k : nat) : bool :=
  match rsu_parts ss with
  | Some (bo, oo, f) =>
    match cval_at (ss_mem ss) (Some bo) oo 8 with Some (SOff f' o') => Nat.eqb f' f && (o' =? 32) | _ => false end &&
    in_blk_chk (ss_facts ss) gs bo oo (oo + 8) && negb (Nat.eqb bo f) &&
    match gs_size gs f with Some (SLit z) => z =? 72 | _ => false end &&
    lit_at (ss_mem ss) (Some f) 0 8 1 && lit_at (ss_mem ss) (Some f) 16 8 DECODE_DATA_FREE &&
    lit_at (ss_mem ss) (Some f) 24 8 AV_FREE && lit_at (ss_mem ss) (Some f) 64 8 0 &&
    match sstore (rsu_m0 ss f) (Some bo) oo SZ8 (SLit 0) with Some _ => true | None => false end
  | None => false end.
Definition N5_rsu : zsite := ZS rsu_chk5 rsu_mem5 (fun _ => None).
Definition R5_rsu : srule2 := frule RSU1_STK RSU_PC N5_rsu rsu_fb.
Definition rsu_isnull (ss : sstate) : bool :=
  match sr_get (ss_regs ss) 10 with SOff bo oo => zero8 (ss_mem ss) (Some bo) oo | _ => false end.
Definition R4_rsu : srule2 :=
  MkRule2 RSU_PC
    (fun ss gs ra k => rsu_check2 ss gs ra k &&
       (if rsu_isnull ss then r2_check R3_rsu_null ss gs ra k else r2_check R5_rsu ss gs ra k))
    (fun ss ra k => if rsu_isnull ss then r2_state R3_rsu_null ss ra k else r2_state R5_rsu ss ra k)
    (fun ss k gs => if rsu_isnull ss then gs else drop_gs (rsu_fb ss) gs)
    (fun k => (k + KSTEP)%nat) (fun _ => None).
(* (Targa's RULES4Y, the frames-class table with this rule, is decoder-specific and not ported.) *)

(* ---------- computations ---------- *)
Lemma rsu_parts_spec : forall ss bo oo f, rsu_parts ss = Some (bo, oo, f) ->
  sr_get (ss_regs ss) 10 = SOff bo oo /\ val_at (ss_mem ss) (Some bo) oo = Some (SOff f 32).
Proof.
intros ss bo oo f H. unfold rsu_parts in H.
destruct (sr_get (ss_regs ss) 10) as [| b o | | | | | | | | |]; try discriminate.
destruct (val_at (ss_mem ss) (Some b) o) as [v|] eqn:Hv; [|discriminate].
destruct v as [| x y | | | | | | | | |]; try discriminate.
destruct y as [|y|y]; try discriminate; repeat (destruct y as [y|y|]; try discriminate).
injection H as <- <- <-. split; [reflexivity | exact Hv].
Qed.
Lemma gs_size_In : forall gs f s, gs_size gs f = Some s -> In (f, s) gs.
Proof.
induction gs as [|[b v] t IH]; intros f s H; cbn [gs_size] in H; [discriminate|].
destruct (Nat.eqb f b) eqn:Ef; [injection H as <-; apply Nat.eqb_eq in Ef; subst; left; reflexivity | right; exact (IH f s H)].
Qed.
Lemma rsu_chk5_parts : forall ss gs k, rsu_chk5 ss gs k = true -> exists bo oo f,
  rsu_parts ss = Some (bo, oo, f) /\ cval_at (ss_mem ss) (Some bo) oo 8 = Some (SOff f 32) /\
  in_blk_chk (ss_facts ss) gs bo oo (oo + 8) = true /\ bo <> f /\ gs_size gs f = Some (SLit 72) /\
  lit_at (ss_mem ss) (Some f) 0 8 1 = true /\ lit_at (ss_mem ss) (Some f) 16 8 DECODE_DATA_FREE = true /\
  lit_at (ss_mem ss) (Some f) 24 8 AV_FREE = true /\ lit_at (ss_mem ss) (Some f) 64 8 0 = true /\
  exists m1, sstore (rsu_m0 ss f) (Some bo) oo SZ8 (SLit 0) = Some m1 /\ rsu_mem5 ss = m1.
Proof.
intros ss gs k H. unfold rsu_chk5 in H. destruct (rsu_parts ss) as [[[bo oo] f]|] eqn:Hp; [|discriminate].
repeat rewrite andb_true_iff in H.
destruct H as ((((((((Hc & Hb) & Hne) & Hg) & H0) & H16) & H24) & H64) & Hs).
exists bo, oo, f. split; [reflexivity|].
split.
{ destruct (cval_at (ss_mem ss) (Some bo) oo 8) as [v|]; [|discriminate]. destruct v as [| x y | | | | | | | | |]; try discriminate.
  apply andb_prop in Hc as [H1 H2]. apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2. subst. reflexivity. }
split; [exact Hb|]. split; [apply negb_true_iff, Nat.eqb_neq in Hne; exact Hne|].
split.
{ destruct (gs_size gs f) as [s|]; [|discriminate]. destruct s as [z| | | | | | | | | |]; try discriminate.
  apply Z.eqb_eq in Hg. subst. reflexivity. }
split; [exact H0|]. split; [exact H16|]. split; [exact H24|]. split; [exact H64|].
destruct (sstore (rsu_m0 ss f) (Some bo) oo SZ8 (SLit 0)) as [m1|] eqn:Hs1; [|discriminate].
exists m1. split; [reflexivity|]. unfold rsu_mem5. rewrite Hp, Hs1. reflexivity.
Qed.

(* ---------- relation to the old rule TargaRules.R_rsu2 ----------
   R4_rsu's check implies R_rsu2's; counter and ghost list are R_rsu2's; the return state has R_rsu2's pc and facts,
   and on the NULL branch R_rsu2's memory.  The differences: the caller-saved registers (R4_rsu makes a0 fresh too:
   the function is void; fresh atoms are therefore numbered differently), and on the non-NULL branch the memory
   (R4_rsu cuts the callee's 8,192 bytes below sp out of the pattern, R_rsu2 256). *)
Lemma R4_rsu_R2 : forall ss gs ra k, r2_check R4_rsu ss gs ra k = true ->
  r2_check R_rsu2 ss gs ra k = true /\ r2_k R4_rsu k = r2_k R_rsu2 k /\
  r2_gs R4_rsu ss k gs = r2_gs R_rsu2 ss k gs /\
  ss_pc (r2_state R4_rsu ss ra k) = ss_pc (r2_state R_rsu2 ss ra k) /\
  ss_facts (r2_state R4_rsu ss ra k) = ss_facts (r2_state R_rsu2 ss ra k) /\
  (rsu_isnull ss = true -> ss_mem (r2_state R4_rsu ss ra k) = ss_mem (r2_state R_rsu2 ss ra k)).
Proof.
intros ss gs ra k H. cbn [R4_rsu r2_check] in H. apply andb_prop in H as [H2 H]. split; [exact H2|]. split; [reflexivity|].
cbn [R4_rsu R_rsu2 r2_gs r2_state].
pose proof H2 as H2'. unfold rsu_check2 in H2'. apply andb_prop in H2' as [_ H2'].
destruct (rsu_isnull ss) eqn:Hn.
- unfold rsu_isnull in Hn.
  destruct (sr_get (ss_regs ss) 10) as [| bo oo | | | | | | | | |] eqn:R10; try discriminate.
  unfold rsu_post2 in *. rewrite R10 in *. cbn [sv_ptr] in *. rewrite Hn in *.
  destruct (sp_of (sr_get (ss_regs ss) 2)) as [sp|] eqn:Hsp; [|discriminate].
  cbn [R3_rsu_null zrule r2_state zstate ss_pc ss_facts ss_mem].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros _. unfold z_l1, zsp. rewrite Hsp. reflexivity.
- cbn [R5_rsu frule r2_check] in H. unfold fcheck, zcheck in H. repeat rewrite andb_true_iff in H.
  destruct H as (((((((((((((((_ & _) & _) & _) & _) & _) & _) & _) & _) & _) & _) & _) & _) & Hns) & _) & _).
  cbn [zs_chk N5_rsu] in Hns.
  destruct (rsu_chk5_parts ss gs k Hns) as (bo & oo & f & Hrp & _ & _ & _ & _ & _ & _ & _ & _ & _).
  destruct (rsu_parts_spec ss bo oo f Hrp) as [R10 Hv].
  assert (Hfb : rsu_fb ss = f) by (unfold rsu_fb; rewrite Hrp; reflexivity).
  unfold rsu_isnull in Hn. rewrite R10 in Hn.
  unfold rsu_post2 in *. rewrite R10 in *. cbn [sv_ptr] in *. rewrite Hn, Hv in *.
  destruct (sp_of (sr_get (ss_regs ss) 2)) as [sp|] eqn:Hsp; [|discriminate].
  destruct (rsu_hdr_ok (ss_mem ss) f); [|discriminate].
  destruct (sstore (List.filter (fun r => negb (obase_eqb (r_base r) (Some f))) (map snd (precall DKEEP sp RSU_STK (ss_mem ss))))
    (Some bo) oo SZ8 (SLit 0)); [|discriminate].
  cbn [R5_rsu frule r2_state zstate ss_pc ss_facts]. rewrite Hfb.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros X; discriminate X.
Qed.

Section m. Context {rc : RunCeil}.
Local Notation API := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx rc) (only parsing).
Local Notation AXr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.vnull_AX native_image_ctx rc) (only parsing).
Let MR := aa_MR API.
Let LAWS := aa_laws API.

Hypothesis S5_holds : s_holds API S_refstruct_unref1 RU_ENTRY.
Hypothesis HRSU0 : s_holds API S_rsu_null RU_ENTRY.

(* the ghost link: the contract's first two arguments are the cell address and the RefCount block address *)
Definition G5 : glink (Z * Z * Z * rbound) := fun E ss _ _ _ _ _ _ x =>
  let '(a, f, _, _) := x in
  match rsu_parts ss with Some (bo, oo, fb) => a = u E bo + oo /\ f = u E fb | None => False end.

Lemma U_soff : forall E b o, 0 <= u E b + o < 2 ^ 64 -> U E (SOff b o) = u E b + o.
Proof. intros E b o H. unfold U. rewrite u_den. cbn [zden]. rewrite !(zc_small (u E b + o)) by lia. reflexivity. Qed.
Lemma U72 : forall E, U E (SLit 72) = 72.
Proof. intros E. reflexivity. Qed.
Lemma mb_eq1 : forall (m m' : word -> option byte) a, m' (Z_to_bv 64 a) = m (Z_to_bv 64 a) ->
  mbyte zsegs m' a = mbyte zsegs m a /\ (writable_at zsegs m a <-> writable_at zsegs m' a).
Proof. intros m m' a H. split; [unfold mbyte; rewrite H; reflexivity|]. unfold writable_at, wview. rewrite H. tauto. Qed.
Lemma U64w : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a.
Proof. intros a Ha. rewrite unsigned_lit, zcanon_small by exact Ha. reflexivity. Qed.

(* the facts both adapters need: the cell's block, the RefCount block, apart *)
Lemma rsu5_blocks : forall E L A m md G gs k bo oo f,
  facts_ok E G -> HeapInv E L A (gbx E gs) k -> MR L A m md ->
  in_blk_chk G gs bo oo (oo + 8) = true -> bo <> f -> gs_size gs f = Some (SLit 72) ->
  exists pc sc p, In (pc, sc) (user_blocks A) /\ ptr_addr L pc <= u E bo + oo /\ u E bo + oo + 8 <= ptr_addr L pc + sc /\
    4096 <= u E bo /\ 0 <= oo /\ ptr_addr L pc + sc <= alloc_ceiling /\
    In (p, 72) (user_blocks A) /\ ptr_addr L p = u E f /\ pc <> p /\
    (u E bo + oo + 8 <= u E f \/ u E f + 72 <= u E bo + oo).
Proof.
intros E L A m md G gs k bo oo f HG HH HMR Hib Hbf Hgs.
pose proof YM05.alloc_ceiling_val as ACV.
destruct (in_blk_ok API E L A m md G gs k bo oo (oo + 8) HG HH HMR Hib) as (pc & sc & Hpc1 & Hpca & Ho0 & Ho1 & Hcl & Hch).
assert (Hbo : exists s, In (bo, s) (gbx E gs)).
{ unfold in_blk_chk in Hib. destruct (gb_lo (gbL G gs) bo) as [n0|] eqn:Hn0; [|discriminate].
  destruct (gb_lo_le _ _ bo n0 (gbL_le E G gs HG) Hn0) as (s & Hin & _). exists s. exact Hin. }
destruct Hbo as (sbo & Hbo).
assert (Hfin : In (f, 72) (gbx E gs)).
{ pose proof (in_map (fun p => (fst p, U E (snd p))) gs (f, SLit 72) (gs_size_In gs f _ Hgs)) as X.
  cbn [fst snd] in X. rewrite U72 in X. exact X. }
pose proof HH as (HH1 & _ & HDA).
destruct (HH1 f 72 Hfin) as (_ & _ & p & Hp & Hpa).
pose proof (HDA bo sbo f 72 Hbo Hfin Hbf) as Hd.
assert (Hne : pc <> p) by (intros ->; apply Hd; unfold u in Hpca; rewrite <- Hpca, <- Hpa; reflexivity).
exists pc, sc, p. split; [exact Hpc1|]. split; [lia|]. split; [lia|]. split; [exact Hcl|]. split; [exact Ho0|]. split; [lia|].
split; [exact Hp|]. split; [exact Hpa|]. split; [exact Hne|].
destruct (Z_le_gt_dec (u E bo + oo + 8) (u E f)) as [X|X]; [left; exact X|].
destruct (Z_le_gt_dec (u E f + 72) (u E bo + oo)) as [Y|Y]; [right; exact Y|]. exfalso.
apply (pblk_disj API L A m md p 72 pc sc (Z.max (u E bo + oo) (u E f)) HMR Hp Hpc1 (fun Q => Hne (eq_sym Q))); unfold u in *; lia.
Qed.

(* ---------- the precondition adapter (with the resource context: res_ok from RK and rctx) ---------- *)
Lemma rsu5_pre : forall Q, pre_okR API (Z * Z * Z * rbound) S_refstruct_unref1 RU_ENTRY G5 Q 0 [R5_rsu].
Proof.
intros Q E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N _ HI Hk Hchk Hrc HR Hlen.
apply Forall_inv in Hchk as [Hck _].
cbn [R5_rsu frule r2_check] in Hck. unfold fcheck in Hck.
apply andb_prop in Hck as [Hck _]. apply andb_prop in Hck as [Hck _].
destruct HI as ((HI2 & HP) & HRL & HSV & HKL & HCN).
pose proof HI2 as ((HS & HSA & HMR & HW & HB & HH) & Hid).
pose proof Hck as Hc. unfold zcheck in Hc. repeat rewrite andb_true_iff in Hc.
destruct Hc as (((((((((((((Hpc & Hrv) & Hra) & Hcpk) & _) & _) & _) & _) & _) & _) & _) & _) & _) & Hns).
apply Z.eqb_eq in Hpc. apply sv_eqb_eq in Hra.
destruct (ss_resv ss) eqn:Hrv'; [discriminate|]. clear Hrv.
pose proof HS as (_ & _ & _ & _ & Hfrm & _ & Hregs & HM & HG).
pose proof (st_okF_mkst zsegs E ss ms HS Hrv') as Hshape. rewrite Hpc in Hshape.
pose proof (st_okF_to_legacy zsegs E ss ms HS) as HSl.
assert (STK0 : 0 <= sc_stk S_refstruct_unref1) by (cbn; lia).
destruct (@call_pre_intro_k (fp_of ms) rc B MR (sc_stk S_refstruct_unref1) STK0 E ss ms L A md (zsp ss) HSl HSA HMR HW HB
  ltac:(intros Hf; rewrite Hid in Hf; discriminate) Hcpk) as (Hcpre & Hsp & Hsplo).
set (regs := ms_regs ms) in *. set (mem := ms_mem ms) in *.
split.
{ unfold f_entry, f_at, cstate. cbn [s_fx s_regs s_mem s_md]. rewrite Hshape at 1. reflexivity. }
split.
{ unfold regs. rewrite (Hregs 1%bv). change (sr_get (ss_regs ss) 1%bv) with (sr_get (ss_regs ss) 1). rewrite Hra. reflexivity. }
cbn [zs_chk N5_rsu] in Hns.
destruct (rsu_chk5_parts ss gs k Hns) as (bo & oo & f & Hrp & Hcv & Hib & Hbf & Hgs & H0 & H16 & H24 & H64 & m1 & Hst & Hm1).
destruct (rsu_parts_spec ss bo oo f Hrp) as [R10 _].
pose proof YM05.alloc_ceiling_val as ACV.
destruct (rsu5_blocks E L A mem md _ gs k bo oo f HG HH HMR Hib Hbf Hgs)
  as (pc & sc & p & Hpc1 & Hc1 & Hc2 & Hcl & Ho0 & Hch & Hp & Hpa & Hne & Hdj).
destruct (mr_blocks B MR LAWS L A mem md p 72 0 HMR Hp ltac:(lia)) as (_ & Hplo & Hphi & _).
set (a := bv_unsigned (getr regs 10%bv)).
assert (Ea : a = u E bo + oo).
{ unfold a, regs. rewrite (Hregs 10%bv). change (sr_get (ss_regs ss) 10%bv) with (sr_get (ss_regs ss) 10). rewrite R10.
  rewrite u_den. cbn [zden]. rewrite !(zc_small (u E bo + oo)) by lia. reflexivity. }
assert (Hby : forall i, 0 <= i < 8 -> exists b0, mbyte zsegs mem (u E f + 8 + i) = Some b0).
{ intros i Hi. destruct (mr_blocks B MR LAWS L A mem md p 72 (8 + i) HMR Hp ltac:(lia)) as ([b0 Hb0] & _).
  replace (ptr_addr L p + (8 + i)) with (u E f + 8 + i) in Hb0 by lia. exists b0. unfold mbyte. rewrite Hb0. reflexivity. }
destruct (bytes_word8 mem (u E f + 8) Hby) as (opq & Hopq & Bopq).
exists (a, u E f, opq, SmallMapBudget.bnd_small (Ub + length gs) hmax Lm sb).
split.
{ unfold G5. rewrite Hrp. split; [exact Ea | reflexivity]. }
split.
2:{ intros h' x []. }
unfold cstate. split; [split; [exact Hfrm | split; [|exact Hcpre]]|split].
- intros i v Hn Hi. cbn [sc_a S_refstruct_unref1] in Hn.
  destruct i as [|i]; cbn [nth_error] in Hn; [|destruct i; discriminate]. injection Hn as <-. cbn [s_regs].
  replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity). symmetry. apply Z_to_bv_bv_unsigned.
- intros x Hx Hs0. cbn [sc_fp S_refstruct_unref1 hs s_L s_A s_mem s_md s_regs] in Hx. unfold scratch_k in Hs0. cbn [s_regs] in Hs0.
  unfold spZ in Hs0. fold regs in Hs0. cbn [sc_stk S_refstruct_unref1] in Hs0, Hsplo.
  destruct Hs0 as [Hs0|Hs0]; [lia|].
  apply (ax_blocks_img AXr L A mem md pc sc (x - ptr_addr L pc) HMR Hpc1 ltac:(lia)).
  replace (ptr_addr L pc + (x - ptr_addr L pc)) with x by lia. exact (proj1 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFRel.errno_r_img x Hs0)).
- cbn [sc_pre S_refstruct_unref1 hs s_L s_A s_mem s_md]. unfold h8. cbn [h_mem h_A h_L].
  assert (Bf : base_val E (Some f) = u E f) by reflexivity.
  split; [lia|]. split; [exact Hopq|].
  split; [exists p; split; [exact Hp | exact Hpa]|].
  split.
  { pose proof (cval8 E mem _ (Some bo) oo (SOff f 32) HM Hcv) as F. cbn [base_val] in F. fold (u E bo) in F.
    rewrite (U_soff E f 32) in F by lia. rewrite Ea. exact F. }
  split.
  { pose proof (lit8 E mem _ (Some f) 0 1 HM H0 ltac:(lia)) as F. rewrite Bf, Z.add_0_r in F. exact F. }
  split; [exact Bopq|].
  split.
  { pose proof (lit8 E mem _ (Some f) 16 DECODE_DATA_FREE HM H16 ltac:(unfold DECODE_DATA_FREE; lia)) as F. rewrite Bf in F. exact F. }
  split.
  { pose proof (lit8 E mem _ (Some f) 24 AV_FREE HM H24 ltac:(unfold AV_FREE; lia)) as F. rewrite Bf in F. exact F. }
  split.
  { pose proof (lit8 E mem _ (Some f) 64 0 HM H64 ltac:(lia)) as F. rewrite Bf in F. exact F. }
  split.
  { intros i Hi. destruct (mr_blocks B MR LAWS L A mem md pc sc (a + i - ptr_addr L pc) HMR Hpc1 ltac:(lia)) as (Hpr & _).
    replace (ptr_addr L pc + (a + i - ptr_addr L pc)) with (a + i) in Hpr by lia. exact (present_writable B _ _ Hpr). }
  split.
  { unfold cell_in. cbn [h_A h_L hs s_L s_A]. right. exists pc, sc. split; [exact Hpc1|]. rewrite Ea. split; [exact Hc1 | exact Hc2]. }
  split; [lia|].
  destruct HR as (HW1 & HE1 & HK1 & HSM1 & Hl1). destruct Hrc as (HLm & _ & Hsb & Hsbh & _ & _).
  apply (struct_res_small hmax Lm sb (Ub + length gs) A Hsb Hsbh ltac:(lia) HW1 HE1 HK1 HSM1 Hl1).
Qed.

(* ---------- the outcome adapter (SiteFree.fs_ok) ---------- *)
Lemma rsu5_fs : fs_ok API (Z * Z * Z * rbound) S_refstruct_unref1 RU_ENTRY G5 N5_rsu rsu_fb (sc_ret S_refstruct_unref1).
Proof.
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp [[[a fv] opq] b] HIW Hpc Hsp2 Hsp Hns Hfb HGl Hfpre.
cbn [zs_chk N5_rsu] in Hns.
destruct (rsu_chk5_parts ss gs k Hns) as (bo & oo & f & Hrp & Hcv & Hib & Hbf & Hgs & H0 & H16 & H24 & H64 & m1 & Hst & Hm1).
unfold G5 in HGl. rewrite Hrp in HGl. destruct HGl as [Ea Ef].
assert (Hfb' : rsu_fb ss = f) by (unfold rsu_fb; rewrite Hrp; reflexivity).
pose proof HIW as (((HS & HSA & HMR & HW & HB & HH) & Hid) & HRL & HSV & HKL & HCN).
pose proof HS as (_ & _ & _ & _ & _ & _ & Hregs & HM & HG).
pose proof YM05.alloc_ceiling_val as ACV.
destruct (rsu5_blocks E L A (ms_mem ms) md _ gs k bo oo f HG HH HMR Hib Hbf Hgs)
  as (pc & sc & p & Hpc1 & Hc1 & Hc2 & Hcl & Ho0 & Hch & Hp & Hpa & Hne & Hdj).
rewrite <- Ea in Hc1, Hc2, Hdj. rewrite <- Ef in Hpa, Hdj.
destruct (mr_blocks B MR LAWS L A (ms_mem ms) md p 72 0 HMR Hp ltac:(lia)) as (_ & Hplo & Hphi & _).
cbn [zs_mem N5_rsu]. rewrite Hm1.
split.
{ apply (wdom_trans m1 (rsu_m0 ss f) (ss_mem ss)).
  - apply wdom_skel. unfold sstore in Hst. exact (store_region_skeleton _ _ _ _ _ _ Hst).
  - apply wdom_filter. }
intros h' r Hret HWB.
cbn [sc_ret S_refstruct_unref1 h_A h_L h_mem h_md] in Hret.
destruct Hret as (p' & l1 & l2 & E1 & E2 & Hpa' & _ & Hfs & Hhf & Hz).
assert (Hp' : In (p', 72) (user_blocks A)) by (rewrite E1; apply in_or_app; right; left; reflexivity).
assert (Ep : p' = p).
{ destruct (Classical_Prop.classic (p' = p)) as [X|X]; [exact X|]. exfalso.
  apply (pblk_disj API L A (ms_mem ms) md p' 72 p 72 fv HMR Hp' Hp X); lia. }
subst p'. clear Hpa'.
assert (HND : List.NoDup (map fst (user_blocks A))) by exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YO10.user_block_ptrs_NoDup A HW).
rewrite E1, map_app in HND. cbn [map fst] in HND. apply List.NoDup_remove_2 in HND. rewrite <- map_app in HND.
assert (Hkp : forall q sz, In (q, sz) (user_blocks A) -> q <> p -> In (q, sz) (user_blocks (h_A h'))).
{ intros q sz Hq Hqp. destruct (proj1 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.split_in (user_blocks (h_A h')) (user_blocks A) l1 l2 (p, 72) E1 E2 (q, sz)) Hq)
    as [Eq|Hin]; [injection Eq as -> _; exfalso; exact (Hqp eq_refl) | exact Hin]. }
assert (Hqp' : forall q sz, In (q, sz) (user_blocks (h_A h')) -> q <> p).
{ intros q sz Hq ->. apply HND. rewrite E2 in Hq. exact (in_map fst _ (p, sz) Hq). }
split; [exact I|].
split.
{ destruct Hfs as (_ & (tr & Hcp) & _). exact (free_keeps_init_done (Some p) A tr tt (h_A h') Hid (cpath_yields _ _ _ (cpath04_cpath _ _ _ Hcp))). }
exists p, 72. split; [exact Hp|]. split; [lia|]. split; [rewrite Hfb'; rewrite Hpa, Ef; reflexivity|].
split; [exact Hkp|].
split; [rewrite E1, E2, !length_app; cbn [length]; lia|].
split.
{ intros hmax Lm Ub g HRK. pose proof (RK_fchain hmax Lm Ub A [(p, 72)] (h_A h') (fchain_one _ _ _ _ Hfs) g HRK) as X.
  cbn [length] in X. rewrite Nat.sub_1_r in X. exact X. }
(* the footprint memory: the call memory, the cell as returned *)
destruct Hhf as (HW' & HB' & Hly & Hstab & Hvm & Hfrm & Hbkh). cbn [h_A h_L h_mem h_md] in HW', HB', Hly, Hstab, Hvm, Hfrm, Hbkh.
assert (Hpch : In (pc, sc) (user_blocks (h_A h'))) by exact (Hkp pc sc Hpc1 Hne).
assert (Wc : forall x, a <= x < a + 8 -> writable_at zsegs (h_mem h') x).
{ intros x Hx. pose proof (HWB pc sc (x - ptr_addr L pc) Hpch ltac:(lia)) as X.
  rewrite (Hstab pc sc Hpc1 Hpch) in X. replace (ptr_addr L pc + (x - ptr_addr L pc)) with x in X by lia. exact X. }
set (cellb := fun x : Z => (a <=? x) && (x <? a + 8)).
assert (Cb : forall x, cellb x = true <-> a <= x < a + 8).
{ intros x. unfold cellb. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. tauto. }
set (mem1 := fun w : word => if cellb (bv_unsigned w) then h_mem h' w else ms_mem ms w).
assert (MI : forall x, 0 <= x < 2 ^ 64 -> a <= x < a + 8 -> mem1 (Z_to_bv 64 x) = h_mem h' (Z_to_bv 64 x)).
{ intros x Hx Hc. unfold mem1. rewrite U64w by exact Hx. rewrite (proj2 (Cb x) Hc). reflexivity. }
assert (MO : forall x, 0 <= x < 2 ^ 64 -> ~ (a <= x < a + 8) -> mem1 (Z_to_bv 64 x) = ms_mem ms (Z_to_bv 64 x)).
{ intros x Hx Hc. unfold mem1. rewrite U64w by exact Hx. destruct (cellb x) eqn:Hcb; [exfalso; exact (Hc (proj1 (Cb x) Hcb)) | reflexivity]. }
assert (WR1 : forall x, 0 <= x < 2 ^ 64 -> writable_at zsegs (ms_mem ms) x -> writable_at zsegs mem1 x).
{ intros x Hx Hw. destruct (Z_le_gt_dec a x) as [X1|X1]; [destruct (Z_lt_ge_dec x (a + 8)) as [X2|X2]|].
  - apply (proj1 (proj2 (mb_eq1 (h_mem h') mem1 x (MI x Hx ltac:(lia))))). exact (Wc x ltac:(lia)).
  - apply (proj1 (proj2 (mb_eq1 (ms_mem ms) mem1 x (MO x Hx ltac:(lia))))). exact Hw.
  - apply (proj1 (proj2 (mb_eq1 (ms_mem ms) mem1 x (MO x Hx ltac:(lia))))). exact Hw. }
assert (Hcin : forall x, a <= x < a + 8 -> in_wrange E (ss_mem ss) x).
{ intros x Hx. unfold sstore in Hst. destruct (store_region_shape _ _ _ _ _ _ Hst) as (l1' & r0 & l2' & Em0 & _ & Hb0 & _ & _ & Hw1 & Hw2).
  assert (Hr0 : In r0 (rsu_m0 ss f)) by (rewrite Em0; apply in_or_app; right; left; reflexivity).
  unfold rsu_m0 in Hr0. apply filter_In in Hr0 as [Hr0 _].
  exists r0. split; [exact Hr0|]. rewrite Hb0. cbn [base_val nbytes] in *. unfold u in Ea. cbn in Hw2. lia. }
exists mem1.
split.
{ (* the pattern: the filtered call pattern, then the store of 0 at the cell *)
  pose proof (mem_ok_filter zsegs E (ms_mem ms) (fun r => negb (obase_eqb (r_base r) (Some f))) (ss_mem ss) HM) as HM0.
  assert (HMh : mem_okh E mem1 (fun x => a <= x < a + 8) (rsu_m0 ss f)).
  { destruct HM0 as (Hwf & Hok & Hpd). split; [exact Hwf|]. split; [|exact Hpd].
    rewrite Forall_forall in Hok |- *. intros r0 Hr0. destruct (Hok r0 Hr0) as (R1 & R2 & R3 & R4).
    pose proof (regions_wf_In _ r0 Hwf Hr0) as Wr. apply region_wf_facts in Wr as (W1 & W2 & Wc0).
    split; [exact R1|]. split; [exact R2|]. split.
    - intros o Ho. apply WR1; [destruct W2 as [W2|W2]; lia | exact (R3 o Ho)].
    - rewrite Forall_forall in R4 |- *. intros c Hc i Hi Hni. destruct (R4 c Hc i Hi) as (bb & B1 & B2).
      pose proof (proj1 (forallb_forall _ _) Wc0 c Hc) as Hci. apply chunk_inside_facts in Hci.
      exists bb. split; [exact B1|].
      rewrite (proj1 (mb_eq1 (ms_mem ms) mem1 (base_val E (r_base r0) + c_off c + i) (MO (base_val E (r_base r0) + c_off c + i) ltac:(lia) Hni))). exact B2. }
  pose proof (sstore_okh E mem1 _ (rsu_m0 ss f) (Some bo) oo SZ8 (SLit 0) m1 HMh Hst) as HMs.
  assert (HN : chunk_ok zsegs E mem1 (base_val E (Some bo)) (mkChunk oo (CVal (N.of_nat (nbytes SZ8)) (SLit 0)))).
  { intros i Hi. cbn [c_len c_val cv_len nbytes] in Hi. unfold c_len in Hi. cbn in Hi.
    exists (Z_to_bv 8 0). split.
    + cbn [cbyte c_val sv_denot]. rewrite bow0. reflexivity.
    + cbn [base_val c_off]. fold (u E bo).
      rewrite (proj1 (mb_eq1 (h_mem h') mem1 (u E bo + oo + i) (MI (u E bo + oo + i) ltac:(unfold u in *; lia) ltac:(lia)))).
      pose proof (Hz (Z.to_nat i) ltac:(lia)) as Z1. rewrite Z2Nat.id in Z1 by lia. rewrite <- Ea. rewrite Z1.
      rewrite le_byte0. reflexivity. }
  apply (mem_okh_ok E mem1 _ m1 (HMs HN)).
  intros x [X1 X2]. apply X2. cbn [base_val nbytes]. fold (u E bo). lia. }
split.
{ intros x Hx Hnw. destruct (Z_le_gt_dec a x) as [X1|X1]; [destruct (Z_lt_ge_dec x (a + 8)) as [X2|X2]|].
  - exfalso. exact (Hnw (Hcin x ltac:(lia))).
  - destruct (mb_eq1 (ms_mem ms) mem1 x (MO x Hx ltac:(lia))) as [P1 P2]. split; [exact P1 | exact P2].
  - destruct (mb_eq1 (ms_mem ms) mem1 x (MO x Hx ltac:(lia))) as [P1 P2]. split; [exact P1 | exact P2]. }
split; [exact WR1|].
split.
{ apply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216.Y216Impl0.MR_after API AXr L A (ms_mem ms) mem1 md (fun x => a <= x < a + 8) HMR).
  - intros x. destruct (Z_le_gt_dec a x); [destruct (Z_lt_ge_dec x (a + 8))|]; [left; lia | right; lia | right; lia].
  - intros w Hw. unfold mem1. destruct (cellb (bv_unsigned w)) eqn:Hcb; [exfalso; exact (Hw (proj1 (Cb _) Hcb)) | reflexivity].
  - intros x Hx Ho. destruct (mr_blocks B MR LAWS L A (ms_mem ms) md pc sc (x - ptr_addr L pc) HMR Hpc1 ltac:(lia)) as (_ & _ & _ & Hno).
    replace (ptr_addr L pc + (x - ptr_addr L pc)) with x in Hno by lia. exact (Hno Ho).
  - intros x Hx _. apply (proj1 (proj2 (mb_eq1 (h_mem h') mem1 x (MI x ltac:(lia) Hx)))). exact (Wc x Hx). }
(* libc's call post relative to mem1 *)
split; [exact HW'|]. split; [exact HB'|]. split; [exact Hly|]. split; [exact Hstab|]. split; [exact Hvm|]. split.
- intros x Hx No1 No2 _ _. cbn [h_mem h_L h_A] in *.
  assert (Hr : 0 <= x < 2 ^ 64).
  { destruct Hx as [Hx|Hx]; [lia|]. exact (rsu_IMG_64 x Hx). }
  destruct (Z_le_gt_dec a x) as [X1|X1]; [destruct (Z_lt_ge_dec x (a + 8)) as [X2|X2]|].
  + exact (mb_eq1 mem1 (h_mem h') x (eq_sym (MI x Hr ltac:(lia)))).
  + assert (Nb : ~ (fv <= x < fv + 72)).
    { intros Xb. pose proof (ax_blocks_img AXr L A (ms_mem ms) md p 72 (x - fv) HMR Hp ltac:(lia)) as Hni.
      destruct (mr_blocks B MR LAWS L A (ms_mem ms) md p 72 (x - fv) HMR Hp ltac:(lia)) as (_ & _ & Hhi & _).
      rewrite Hpa in Hni, Hhi. replace (fv + (x - fv)) with x in Hni by lia.
      destruct Hx as [Hx|Hx]; [lia | exact (Hni Hx)]. }
    destruct (Hfrm x Hx No1 No2 (fun F => F) ltac:(intros [Y|Y]; lia)) as [P1 P2].
    destruct (mb_eq1 (ms_mem ms) mem1 x (MO x Hr ltac:(lia))) as [Q1 Q2].
    split; [rewrite Q1; exact P1 | rewrite <- Q2; exact P2].
  + assert (Nb : ~ (fv <= x < fv + 72)).
    { intros Xb. pose proof (ax_blocks_img AXr L A (ms_mem ms) md p 72 (x - fv) HMR Hp ltac:(lia)) as Hni.
      destruct (mr_blocks B MR LAWS L A (ms_mem ms) md p 72 (x - fv) HMR Hp ltac:(lia)) as (_ & _ & Hhi & _).
      rewrite Hpa in Hni, Hhi. replace (fv + (x - fv)) with x in Hni by lia.
      destruct Hx as [Hx|Hx]; [lia | exact (Hni Hx)]. }
    destruct (Hfrm x Hx No1 No2 (fun F => F) ltac:(intros [Y|Y]; lia)) as [P1 P2].
    destruct (mb_eq1 (ms_mem ms) mem1 x (MO x Hr ltac:(lia))) as [Q1 Q2].
    split; [rewrite Q1; exact P1 | rewrite <- Q2; exact P2].
- intros q n0 i Hq Hq' Hi _. cbn [h_mem h_L h_A] in *.
  destruct (mr_blocks B MR LAWS L A (ms_mem ms) md q n0 i HMR Hq Hi) as (_ & Hqlo & Hqhi & _).
  pose proof (Hqp' q n0 Hq') as Hqp.
  assert (Nb : ~ (fv <= ptr_addr L q + i < fv + 72)).
  { intros Xb. apply (pblk_disj API L A (ms_mem ms) md p 72 q n0 (ptr_addr L q + i) HMR Hp Hq (fun Q => Hqp (eq_sym Q))); lia. }
  destruct (Z_le_gt_dec a (ptr_addr L q + i)) as [X1|X1]; [destruct (Z_lt_ge_dec (ptr_addr L q + i) (a + 8)) as [X2|X2]|].
  + exact (proj1 (mb_eq1 mem1 (h_mem h') (ptr_addr L q + i) (eq_sym (MI (ptr_addr L q + i) ltac:(lia) ltac:(lia))))).
  + rewrite (Hbkh q n0 i Hq Hq' Hi ltac:(intros [Y|Y]; lia)). symmetry. exact (proj1 (mb_eq1 (ms_mem ms) mem1 (ptr_addr L q + i) (MO (ptr_addr L q + i) ltac:(lia) ltac:(lia)))).
  + rewrite (Hbkh q n0 i Hq Hq' Hi ltac:(intros [Y|Y]; lia)). symmetry. exact (proj1 (mb_eq1 (ms_mem ms) mem1 (ptr_addr L q + i) (MO (ptr_addr L q + i) ltac:(lia) ltac:(lia)))).
Qed.

(* ---------- THE NON-NULL RULE IS SOUND (no premise; every resource context) ---------- *)
Theorem R5_rsu_ok : forall Q, mruleL_okGQ Q API 0 [R5_rsu].
Proof.
intros Q.
apply (mrule_of_outcomesGR API (Z * Z * Z * rbound) S_refstruct_unref1 RU_ENTRY G5 Q 0
  [(R5_rsu, sc_ret S_refstruct_unref1)] S5_holds).
- constructor; [|constructor]. intros k. cbn [fst R5_rsu frule r2_k]. lia.
- exact (rsu5_pre Q).
- intros h a h' r _ Hr. constructor. exact Hr.
- constructor; [|constructor]. apply out_real_G.
  exact (fsite_out_real API AXr _ S_refstruct_unref1 RU_ENTRY G5 N5_rsu rsu_fb _ ltac:(cbn; lia) rsu5_fs).
Qed.

(* ---------- BOTH BRANCHES: the rule R4_rsu is sound (no premise) ---------- *)
Theorem R4_rsu_ok : forall Q, mruleL_okGQ Q API 0 [R4_rsu].
Proof.
intros Q.
destruct (mruleL_okG_Q Q API 0 _ (mruleL_ok_G API 0 _ (R3_rsu_null_ok HRSU0))) as [_ H3].
destruct (R5_rsu_ok Q) as [_ H5].
split; [constructor; [intros k; cbn [R4_rsu r2_k]; lia | constructor]|].
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra T hmax Lm sb Ub Mg N HQ HI Hk Hchk Hrc HR Hlen HK.
apply Forall_inv in Hchk as [Hc Hrq]. apply Forall_inv in HK.
cbn [R4_rsu r2_check r2_state r2_gs r2_k r2_req] in Hc, Hrq, HK.
apply andb_prop in Hc as [_ Hc].
destruct (rsu_isnull ss).
- apply (H3 E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra T hmax Lm sb Ub Mg N HQ HI Hk); [| exact Hrc | exact HR | exact Hlen |].
  + constructor; [split; [exact Hc | exact Hrq] | constructor].
  + constructor; [|constructor]. intros E' ms' md' L' A' HA HI' HR'. apply (HK E' ms' md' L' A' HA); [|exact HR'].
    cbn [R3_rsu_null zrule r2_state r2_k r2_gs] in HI'. rewrite Nat.add_0_r in HI'. exact HI'.
- apply (H5 E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra T hmax Lm sb Ub Mg N HQ HI Hk); [| exact Hrc | exact HR | exact Hlen |].
  + constructor; [split; [exact Hc | exact Hrq] | constructor].
  + constructor; [|constructor]. intros E' ms' md' L' A' HA HI' HR'. apply (HK E' ms' md' L' A' HA); [|exact HR'].
    cbn [R5_rsu frule r2_state r2_k r2_gs] in HI'. exact HI'.
Qed.
End m.
End NativeWorldImage.
