(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from DrvJ2Sound.v (the ANULL run dir's tmp/t) for VNULL's kit, in VNULL's namespace. *)
(* PreP: PROVED: canon_preP3, canon_preP (derived), cpreF3_cpreF.
   Content: the precondition adapter: CANON_PRE (pre_okR on DEC_CANON p) from the decoder facts HSTK, STKR, PADR,
   ARGS, FPR, PRER (cpreF3 -> sc_pre), NOEXIT, IMGV, DIMSV; defines cpreF3 (revision 3: heap endpoints below the run's
   allocator ceiling) and keeps the revision-1 cpreF; canon_preP (PRER over cpreF) is derived through cpreF3_cpreF.
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/PreP.v (logical NativeWorld.Exp.Canon.PreP); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).  The decoder-local inputs it imports
   (NativeWorld.Exp.Canon.Params: FMT, CODEC, WAK, STEP, CS, VS, PIXDESC, AL_JT, pf) are written per decoder.
   Generated from runs/canon-template3/src/gen/PreP.v by runs/canon-template3/scripts/mk_templates.py
   (history: runs/canon-adapters{,2,3}, runs/canon-template{,2,3}, runs/canon-widen).
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 against the
   R210 image with CLJR's get_buffer chain renamed onto it.  No Admitted / Axiom; assumptions of the end theorems:
   Rocq primitives, Classical_Prop.classic, FunctionalExtensionality.functional_extensionality_dep.
   Revision 3 (runs/sets-rev3, B068): this module changed; source runs/sets-rev3/canon/src/gen/PreP.v from the recorded
   edits runs/sets-rev3/canon/scripts/edit_src.py over the revision-1 source.  Revision-1 statements kept, derived. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import SmallMapBudget.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2SpecN FfgbSpec FgbEinval FgbProps FgbUnrefN FgbCsNeg FgbEinv4 FgbOkLem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbEnomem2 FgbFail5.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbOkPre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbSok OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbSok3.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0k OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbG2d OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.RoomChain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import OkHelpP OkAdP ChkP FfgbEP RuleQ.
(* PreP: the precondition adapter CANON_PRE, generic *)
(* ---- CCropRule411.bytes_word8_7 / bytes_word4_7 (format-independent byte lemmas, copied verbatim) ---- *)
Ltac ofnc := repeat match goal with |- context [Z.of_nat ?n] => let c := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with c end.
Ltac pow2c := repeat match goal with |- context [2 ^ ?e] => let c := eval vm_compute in (2 ^ e) in change (2 ^ e) with c end.
Lemma bytes_word8_7 : forall (m : word -> option byte) a, (forall i, 0 <= i < 8 -> exists b, mbyte zsegs m (a + i) = Some b) ->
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
(* geuL5_ok at the record's packet padding (generic replacement of CDecPreK.geuL5_ok; LIFT-EDIT) *)
Lemma geuL_pad_ok : forall (PAD : Z) E G a v, 0 <= PAD < 2 ^ 31 -> facts_ok E G -> geuL G a (SAlu ALU_ADD v (SLit PAD)) = true -> 0 <= U E v < 2 ^ 31 ->
  U E v + PAD <= U E a.
Proof.
intros PAD E G a v HP HG H Hv. pose proof (geuL_ok E G _ _ HG H) as Hb.
unfold U in Hb, Hv |- *. cbn [sv_denot] in Hb. unfold alu64, alu in Hb. rewrite bv_add_unsigned in Hb.
change (bv_unsigned (sv_denot E (SLit PAD))) with (bv_unsigned (Z_to_bv 64 PAD)) in Hb. rewrite Z_to_bv_unsigned in Hb.
unfold bv_wrap, bv_modulus in Hb. change (2 ^ Z.of_N 64) with (2 ^ 64) in Hb. rewrite (Z.mod_small PAD) in Hb by lia.
rewrite Z.mod_small in Hb by lia. lia.
Qed.
(* ===================================================================================================================
   THE GENERIC SECTION (runs/canon-template) of the precondition adapter.  Decoder parameters as OkAdP's, plus the
   stack bound GBS of ff_get_buffer's EINVAL class (a parameter of its contract only).  Format: X3.Params, n = 3.
   The canonical FULL precondition [cpreF] is CLJR's cljr_pre with: CLJR_PAD := PAD, the get_buffer footprint
   GBfp_e2 / GBX_e, av_log's precondition unconditional (CLJR: under cljr_bad), and ff_get_buffer's class
   precondition the generic joined one (FfgbEP.GBpre_jP: EINVAL \/ ENOMEM \/ success at the record).
   The decoder supplies (besides the parameters):
     HSTK  sc_stk Sd = STKd;   STKR 0 <= STKd;   PADR 0 <= PAD < 2^31;
     ARGS  its argument registers are a0..a3 = (c, f, g, p);
     FPR   its footprint is inside the canonical footprint (reverse of OkAdP's FPV);
     PRER  THE REVERSE PRE FACT: the canonical full precondition implies its own precondition;
     NOEXIT it has no exit outcome (CLJR, R210: s_noexit);
     IMGV  the record's image ranges are the format's descriptor and align-switch entries (X3.Params);
     DIMSV its dims check is sound for dims_g (X1's default: ChkP.dimg_ok_sound).
   =================================================================================================================== *)
(* the eleven disjointness conjuncts of cpreF from the four blocks' pairwise separation (runs/canon-template step 1:
   replaces CDecPreK's final `repeat split; lia` over the whole context, 107-240 s, by this context-free lemma) *)
Lemma disj_canon : forall CT FS c f g p d sz PAD uc Sc oc uF SF oF up SP op Sz K,
  120 <= CT -> 76 <= FS ->
  c = uc + oc -> 0 <= oc -> oc + CT <= Sc ->
  f = uF + oF -> 0 <= oF -> oF + FS <= SF ->
  p = up + op -> 0 <= op -> op + 36 <= SP ->
  0 <= sz + PAD -> sz + PAD <= Sz ->
  uc + Sc <= K -> uF + SF <= K -> up + SP <= K -> d + Sz <= K -> K <= g ->
  (uc + Sc <= uF \/ uF + SF <= uc) -> (up + SP <= uc \/ uc + Sc <= up) -> (up + SP <= uF \/ uF + SF <= up) ->
  (uc + Sc <= d \/ d + Sz <= uc) -> (uF + SF <= d \/ d + Sz <= uF) -> (up + SP <= d \/ d + Sz <= up) ->
  disj f 24 g 4 /\ disj f 24 (c + 112) 8 /\ disj f 24 (p + 32) 4 /\
  disj (f + 64) 12 g 4 /\ disj (f + 64) 12 (c + 112) 8 /\ disj (f + 64) 12 (p + 32) 4 /\
  disj d (sz + PAD) g 4 /\ disj d (sz + PAD) (c + 112) 8 /\ disj d (sz + PAD) (p + 32) 4 /\
  disj d (sz + PAD) f 24 /\ disj d (sz + PAD) (f + 64) 12.
Proof.
intros CT FS c f g p d sz PAD uc Sc oc uF SF oF up SP op Sz K HCT HFS Ec Hoc HcS Ef HoF HFS' Ep Hop HpS Hsz HSz Kc KF KP KD Kg
  Dcf Dpc Dpf Dcd Dfd Dpd.
unfold disj. repeat split.
all: try (clear Dcf Dpc Dpf Dcd Dfd Dpd; lia).
all: first [ destruct Dcf; clear Dpc Dpf Dcd Dfd Dpd; lia | destruct Dpf; clear Dcf Dpc Dcd Dfd Dpd; lia
           | destruct Dcd; clear Dcf Dpc Dpf Dfd Dpd; lia | destruct Dpd; clear Dcf Dpc Dpf Dcd Dfd; lia
           | destruct Dfd; clear Dcf Dpc Dpf Dcd Dpd; lia ].
Qed.
Definition cpreF {rc : RunCeil} (PAD GBS : Z) (h : hstate) (a : Args8) : Prop :=
  let '(c, f, g, p, sz, w, ht, d) := a in
  h4 h (c + 112) w /\ h4 h (c + 116) ht /\ dims_g w ht /\
  h8 h (p + 24) d /\ h4 h (p + 32) sz /\ 0 <= sz < 2 ^ 31 /\
  hrange h g 4 /\ (g + 4 <= c + 112 \/ c + 120 <= g) /\ (g + 4 <= p + 24 \/ p + 36 <= g) /\
  (c + 120 <= p + 24 \/ p + 36 <= c + 112) /\ 0 <= c /\ 4096 <= p /\ p + 36 <= 2 ^ 47 /\ c + 120 <= 2 ^ 64 /\
  4096 <= d /\ d + sz + PAD <= 2 ^ 47 /\
  (forall i, 0 <= i < sz + PAD -> exists b, mbyte zsegs (h_mem h) (d + i) = Some b) /\
  (forall x, (y216_cells c g p x \/ d <= x < d + sz + PAD) -> ~ GBfp_e2 (c, f) x /\ ~ GBX_e (c, f) x) /\
  st_init_done (h_A h) = true /\ av_log_pre h c /\ GBpre_jP (@csn_pre native_image_ctx) av_log_pre fu_pre_n GBS h (c, f) /\
  alloc_ceiling <= g /\ g + 4 <= 2 ^ 47 /\
  (forall x, (p + 32 <= x < p + 36 \/ d <= x < d + sz + PAD) -> in_blk h x) /\
  0 <= f /\ f + 76 <= 2 ^ 64 /\ (forall x, (y216_fcells f x \/ c + 112 <= x < c + 120) -> in_blk h x) /\
  disj f 24 g 4 /\ disj f 24 (c + 112) 8 /\ disj f 24 (p + 32) 4 /\
  disj (f + 64) 12 g 4 /\ disj (f + 64) 12 (c + 112) 8 /\ disj (f + 64) 12 (p + 32) 4 /\
  disj d (sz + PAD) g 4 /\ disj d (sz + PAD) (c + 112) 8 /\ disj d (sz + PAD) (p + 32) 4 /\
  disj d (sz + PAD) f 24 /\ disj d (sz + PAD) (f + 64) 12.
(* revision 3 (rule 14): cpreF3 is cpreF with the packet and payload endpoints bounded by the run's allocator
   ceiling instead of the fixed 2^47.  The stack got-frame cell keeps g + 4 <= 2^47: g is a stack cell above the
   ceiling, not a heap pointer, and the bound is the checked rule DecCanon.p4_got's (rule data).  cpreF (revision
   1, verbatim above) follows from cpreF3 under every RunCeil (YM05.alloc_ceiling_lt), so a decoder's reverse
   pre fact for cpreF gives the one for cpreF3 (canon_preP below is derived from canon_preP3 this way). *)
Definition cpreF3 {rc : RunCeil} (PAD GBS : Z) (h : hstate) (a : Args8) : Prop :=
  let '(c, f, g, p, sz, w, ht, d) := a in
  h4 h (c + 112) w /\ h4 h (c + 116) ht /\ dims_g w ht /\
  h8 h (p + 24) d /\ h4 h (p + 32) sz /\ 0 <= sz < 2 ^ 31 /\
  hrange h g 4 /\ (g + 4 <= c + 112 \/ c + 120 <= g) /\ (g + 4 <= p + 24 \/ p + 36 <= g) /\
  (c + 120 <= p + 24 \/ p + 36 <= c + 112) /\ 0 <= c /\ 4096 <= p /\ p + 36 <= alloc_ceiling /\ c + 120 <= 2 ^ 64 /\
  4096 <= d /\ d + sz + PAD <= alloc_ceiling /\
  (forall i, 0 <= i < sz + PAD -> exists b, mbyte zsegs (h_mem h) (d + i) = Some b) /\
  (forall x, (y216_cells c g p x \/ d <= x < d + sz + PAD) -> ~ GBfp_e2 (c, f) x /\ ~ GBX_e (c, f) x) /\
  st_init_done (h_A h) = true /\ av_log_pre h c /\ GBpre_jP (@csn_pre native_image_ctx) av_log_pre fu_pre_n GBS h (c, f) /\
  alloc_ceiling <= g /\ g + 4 <= 2 ^ 47 /\
  (forall x, (p + 32 <= x < p + 36 \/ d <= x < d + sz + PAD) -> in_blk h x) /\
  0 <= f /\ f + 76 <= 2 ^ 64 /\ (forall x, (y216_fcells f x \/ c + 112 <= x < c + 120) -> in_blk h x) /\
  disj f 24 g 4 /\ disj f 24 (c + 112) 8 /\ disj f 24 (p + 32) 4 /\
  disj (f + 64) 12 g 4 /\ disj (f + 64) 12 (c + 112) 8 /\ disj (f + 64) 12 (p + 32) 4 /\
  disj d (sz + PAD) g 4 /\ disj d (sz + PAD) (c + 112) 8 /\ disj d (sz + PAD) (p + 32) 4 /\
  disj d (sz + PAD) f 24 /\ disj d (sz + PAD) (f + 64) 12.
Lemma cpreF3_cpreF {rc : RunCeil} : forall PAD GBS h a, cpreF3 PAD GBS h a -> cpreF PAD GBS h a.
Proof.
intros PAD GBS h [[[[[[[c f] g] p] sz] w] ht] d] H. pose proof alloc_ceiling_lt as Hlt.
unfold cpreF3 in H. unfold cpreF.
destruct H as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14 & X15 & X16 & R).
refine (conj X1 (conj X2 (conj X3 (conj X4 (conj X5 (conj X6 (conj X7 (conj X8 (conj X9 (conj X10 (conj X11
  (conj X12 (conj _ (conj X14 (conj X15 (conj _ R)))))))))))))))); lia.
Qed.
Section genP. Context {rc : RunCeil}.
Local Notation API := (TAPI rc) (only parsing).
Local Notation AXr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.vnull_AX native_image_ctx rc) (only parsing).
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Variables (PC STKd PAD DESC GBS : Z) (IMG : list (Z * Z)) (DIMS : facts -> sv -> sv -> bool).
Variable Sd : scontract Args8.
Local Notation pK := (Canon.DecCanon.CanonP PC STKd FMT CODEC PAD 3 IMG DESC DIMS) (only parsing).
Hypothesis HSTK : sc_stk Sd = STKd.
Hypothesis STKR : 0 <= STKd.
Hypothesis PADR : 0 <= PAD < 2 ^ 31.
Hypothesis ARGS : sc_a Sd = (fun a : Args8 => let '(c, f, g, p, _, _, _, _) := a in [c; f; g; p]).
Hypothesis FPR : forall h a x, sc_fp Sd h a x ->
  let '(c, f, g, p, sz, _, _, d) := a in y216_cells c g p x \/ y216_fcells f x \/ d <= x < d + sz + PAD \/ GBfp_e2 (c, f) x.
Hypothesis PRER : forall h a, cpreF3 PAD GBS h a -> sc_pre Sd h a.
Hypothesis NOEXIT : forall h a h' x, ~ sc_exit Sd h a h' x.
Hypothesis IMGV : IMG = [(PIXDESC, 112); (AL_JT, 4)].
Hypothesis DIMSV : forall E G w h, facts_ok E G -> DIMS G w h = true -> dims_g (U E w) (U E h).
Local Notation GBpre := (GBpre_jP (@csn_pre native_image_ctx) av_log_pre fu_pre_n GBS) (only parsing).
Local Notation DEC_CANON := (Canon.DecCanon.DEC_CANON pK) (only parsing).
Local Notation CANON_GROW := (Canon.DecCanon.CANON_GROW pK) (only parsing).
Local Notation CR_clean := (Canon.DecCanon.CR_clean pK) (only parsing).
Local Notation cdec_chk := (Canon.DecCanon.cdec_chk pK) (only parsing).
Local Notation prec_chk := (Canon.DecCanon.prec_chk pK) (only parsing).
Local Notation dimg_chk := (Canon.DecCanon.dimg_chk pK) (only parsing).
Local Notation p4_ctx := (Canon.DecCanon.p4_ctx pK) (only parsing).
Local Notation p4_pkt := (Canon.DecCanon.p4_pkt pK) (only parsing).
Local Notation p4_img := (Canon.DecCanon.p4_img pK) (only parsing).
Local Notation IMGC := (Canon.DecCanon.IMGC pK) (only parsing).
Local Notation C_LITS := (Canon.DecCanon.C_LITS pK) (only parsing).
Definition CANON_PREP : Prop := pre_okR API Args8 Sd PC Gc OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.Dec4Room.Q4 CANON_GROW DEC_CANON.
(* ---- CDecPreK.v body (CLJR installed text, substituted by scripts/liftP.py) ---- *)
(* CDecPreK (runs/cljr-ck, 2026-11-24): CDecPre over DEC_CANON (GBC_ADAPTER, CDEC_PRE_of with CDecWK.CDEC_PREK); text otherwise verbatim *)
(* ================= CDecPre (Targa BigD/Dec6Pre at CLJR's decode contract) =================
   CDEC_PRE_of: every clause of cljr_pre at a0..a3 follows from CDEC's checks (av_log's precondition at
   AvLog.av_log_pre through CDecChk.cljr_log_adapter; the packet's +5 from p4_pkt), EXCEPT the class precondition
   GBpre of ff_get_buffer, which stays the named premise GBC_ADAPTER.  av_log is fixed to (AL_STK, av_log_pre),
   ff_get_buffer's footprint to GBfp_e2 / GBX_e; GBstk, GBpre, GBfail, GBok' are parameters. *)
(* geuL5_ok: replaced by geuL_pad_ok (generic) *)
Section mPre.

Definition GBC_ADAPTER : Prop :=
  forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N,
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.Dec4Room.Q4 hmax Lm sb Ub Mg N ->
  InvL API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k -> (A_PN < k)%nat ->
  Forall (fun R => r2_check R ss gs ra k = true /\ req_ok (r2_req R ss) N) DEC_CANON ->
  rctx hmax Lm sb Ub Mg N -> RK hmax Lm Ub A (length gs) -> (length gs + CANON_GROW <= Mg)%nat ->
  GBpre (HS L A (ms_mem ms) md)
    (bv_unsigned (getr (ms_regs ms) 10%bv), bv_unsigned (getr (ms_regs ms) 11%bv)).


(* ---- from in-progress-proofs/ffmpeg-targa-main/theories/Codec/BigD/Dec6Pre.v lines 266-500 ---- *)
Definition sepr (a1 e1 a2 e2 : Z) : Prop := e1 <= a2 \/ e2 <= a1.
Lemma gs_size_in : forall gs b v, gs_size gs b = Some v -> In (b, v) gs.
Proof.
induction gs as [|[a s] t IH]; intros b v H; cbn in H; [discriminate|].
destruct (Nat.eqb b a) eqn:E; [injection H as <-; apply Nat.eqb_eq in E; subst; left; reflexivity | right; exact (IH b v H)].
Qed.
Lemma chk_gblk : forall E G gs b lo hi, facts_ok E G -> in_blk_chk G gs b lo hi = true ->
  exists s, In (b, s) (gbx E gs) /\ 0 <= lo /\ hi <= s.
Proof.
intros E G gs b lo hi HG H. unfold in_blk_chk in H.
destruct (gb_lo (gbL G gs) b) as [n|] eqn:Hn; [|discriminate].
destruct (gb_lo_le _ _ b n (gbL_le E G gs HG) Hn) as (s & Hin & Hle).
apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2. exists s. split; [exact Hin | lia].
Qed.
Lemma gblk_sep : forall E L A m md gs k b1 s1 b2 s2, HeapInv E L A (gbx E gs) k -> MR L A m md ->
  In (b1, s1) (gbx E gs) -> In (b2, s2) (gbx E gs) -> b1 <> b2 ->
  u E b1 + s1 <= u E b2 \/ u E b2 + s2 <= u E b1.
Proof.
intros E L A m md gs k b1 s1 b2 s2 (HH1 & _ & HH3) HMR Hin1 Hin2 Hne.
destruct (HH1 b1 s1 Hin1) as (_ & _ & p1 & Hp1 & Hpa1). destruct (HH1 b2 s2 Hin2) as (_ & _ & p2 & Hp2 & Hpa2).
pose proof (HH3 b1 s1 b2 s2 Hin1 Hin2 Hne) as Hd.
assert (Hpn : p1 <> p2) by (intros X; subst p2; apply Hd; rewrite <- Hpa1, <- Hpa2; reflexivity).
pose proof (mr_blocks_disjoint B MR LAWS L A m md HMR) as HD. unfold blocks in HD.
destruct (pairwise_map_two ranges_disjoint (fun b => (ptr_addr L (fst b), snd b)) _ (p1, s1) (p2, s2) HD Hp1 Hp2
  ltac:(intros X; injection X as X _; exact (Hpn X))) as [D|D]; unfold ranges_disjoint in D; cbn [fst snd] in D;
  unfold u; rewrite <- Hpa1, <- Hpa2; lia.
Qed.
(* a live ghost block: its user block, bounds, and its bytes (present, not owned, not image) *)
Lemma gblk_facts : forall E L A m md gs k b s, HeapInv E L A (gbx E gs) k -> MR L A m md -> In (b, s) (gbx E gs) ->
  0 < s /\ 4096 <= u E b /\ u E b + s <= alloc_ceiling /\
  forall x, u E b <= x < u E b + s ->
    present m x /\ ~ owned B L A x /\ ~ in_img B x /\ in_blk (HS L A m md) x.
Proof.
intros E L A m md gs k b s (HH1 & _) HMR Hin. destruct (HH1 b s Hin) as (_ & Hs & p & Hp & Hpa).
destruct (mr_blocks B MR LAWS L A m md p s 0 HMR Hp ltac:(lia)) as (_ & Hlo & Hhi & _).
fold (u E b) in Hpa. split; [exact Hs|]. split; [lia|]. split; [lia|].
intros x Hx. destruct (mr_blocks B MR LAWS L A m md p s (x - u E b) HMR Hp ltac:(lia)) as (Q1 & _ & _ & Q2).
pose proof (ax_blocks_img AXr L A m md p s (x - u E b) HMR Hp ltac:(lia)) as Q3.
rewrite Hpa in Q1, Q2, Q3. replace (u E b + (x - u E b)) with x in Q1, Q2, Q3 by lia.
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|].
exists p, s. cbn [h_A h_L]. split; [exact Hp|]. rewrite Hpa. exact Hx.
Qed.
Lemma wr_at_sound : forall E m rs b o n, mem_ok zsegs E m rs -> wr_at rs b o n = true ->
  forall i, 0 <= i < n -> writable_at zsegs m (base_val E b + o + i).
Proof.
intros E m rs b o n HM H i Hi. unfold wr_at in H. apply existsb_exists in H as (r & Hr & H).
repeat rewrite andb_true_iff in H. destruct H as ((Hb & H1) & H2). apply obase_eqb_eq in Hb.
apply Z.leb_le in H1. apply Z.leb_le in H2.
apply (in_wrange_writable E m rs _ HM). exists r. split; [exact Hr|]. rewrite Hb. lia.
Qed.
Lemma fw2_bound : forall o n, In (o, n) FRAME_W2 -> 0 <= o /\ o + n <= 424.
Proof.
intros o n H. unfold FRAME_W2, FRAME_W in H. cbn [app] in H.
repeat (destruct H as [H|H]; [injection H as <- <-; lia|]). destruct H.
Qed.

Theorem CDEC_PRE_of : GBC_ADAPTER -> CANON_PREP.
Proof.
intros GBA E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk Hc Hrc HR Hlen.
pose proof (GBA E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk Hc Hrc HR Hlen) as HGB.
rewrite Forall_forall in Hc. destruct (Hc (Canon.DecCanon.wchk2 cdec_chk CR_clean) (or_introl eq_refl)) as [Hc0 _]. clear Hc.
cbn [Canon.DecCanon.wchk2 r2_check Canon.DecCanon.CR_clean zrule] in Hc0. apply andb_prop in Hc0 as [Hck Hd4].
unfold Canon.DecCanon.cdec_chk in Hd4. apply andb_prop in Hd4 as [Hdim Hp4].
destruct (dimg_pre API pK DIMSV E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k HI Hdim) as (bc & oc & w & ht & R10 & Fw & Fh & Rd).
destruct HI as ((HI2 & HP) & HRL & HSV & HKL & HCN).
assert (HIW : InvLW API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k) by exact (conj HI2 (conj HRL (conj HSV (conj HKL HCN)))).
pose proof HI2 as ((HS & HSA & HMR & HW & HB & HH) & Hid).
pose proof Hck as Hc1. unfold zcheck in Hc1. repeat rewrite andb_true_iff in Hc1.
destruct Hc1 as (((((((((((((Hpc & Hrv) & Hra) & Hcpk) & _) & _) & _) & _) & _) & _) & _) & _) & _) & _).
apply Z.eqb_eq in Hpc. apply sv_eqb_eq in Hra.
destruct (ss_resv ss) eqn:Hrv'; [discriminate|]. clear Hrv.
pose proof HS as (_ & _ & _ & _ & Hfrm & _ & Hregs & HM & HG).
pose proof (st_okF_mkst zsegs E ss ms HS Hrv') as Hshape. rewrite Hpc in Hshape.
pose proof (st_okF_to_legacy zsegs E ss ms HS) as HSl.
pose proof HSTK as S4_stk.
assert (STK0 : 0 <= sc_stk Sd) by (rewrite S4_stk; exact STKR).
rewrite <- S4_stk in Hcpk.
destruct (@call_pre_intro_k (fp_of ms) rc B MR (sc_stk Sd) STK0 E ss ms L A md (zsp ss) HSl HSA HMR HW HB
  ltac:(intros Hf; rewrite Hid in Hf; discriminate) Hcpk) as (Hcpre & Hsp & Hsplo).
set (regs := ms_regs ms) in *. set (mem := ms_mem ms) in *.
split.
{ unfold f_entry, f_at, cstate. cbn [s_fx s_regs s_mem s_md]. rewrite Hshape at 1. reflexivity. }
split.
{ unfold regs. rewrite (Hregs 1%bv). change (sr_get (ss_regs ss) 1%bv) with (sr_get (ss_regs ss) 1). rewrite Hra. reflexivity. }
(* the checks *)
unfold Canon.DecCanon.prec_chk in Hp4. apply andb_prop in Hp4 as [Hp4 Hlog]. apply andb_prop in Hp4 as [Hp4 _].
apply andb_prop in Hp4 as [Hp4 Hgot]. apply andb_prop in Hp4 as [Hp4 Hpk]. apply andb_prop in Hp4 as [Hctx Hfr].
pose proof (cljr_log_adapter E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k HIW Hlog) as HLOG.
unfold Canon.DecCanon.p4_ctx in Hctx. rewrite R10 in Hctx.
destruct (sr_get (ss_regs ss) 11) as [| bF oF | | | | | | | | | ] eqn:R11; try discriminate.
apply andb_prop in Hctx as [Hctx _]. apply andb_prop in Hctx as [Hctx _]. apply andb_prop in Hctx as [Hctx _].
apply andb_prop in Hctx as [Hctx _]. apply andb_prop in Hctx as [Hcb _].
unfold Canon.DecCanon.p4_frame in Hfr. rewrite R10, R11 in Hfr.
apply andb_prop in Hfr as [Hfr _]. apply andb_prop in Hfr as [Hfr _]. apply andb_prop in Hfr as [Hfr _].
apply andb_prop in Hfr as [Hfr _]. apply andb_prop in Hfr as [HneF Hfb]. apply negb_true_iff, Nat.eqb_neq in HneF.
unfold Canon.DecCanon.p4_pkt in Hpk. rewrite R10, R11 in Hpk.
destruct (sr_get (ss_regs ss) 13) as [| bp op | | | | | | | | | ] eqn:R13; try discriminate.
apply andb_prop in Hpk as [Hpk Hpm]. apply andb_prop in Hpk as [Hpk Hn2]. apply andb_prop in Hpk as [Hpb Hn1].
apply negb_true_iff, Nat.eqb_neq in Hn1. apply negb_true_iff, Nat.eqb_neq in Hn2.
destruct (cval_at (ss_mem ss) (Some bp) (op + 32) 4) as [vs|] eqn:Cs; [|discriminate].
destruct (cval_at (ss_mem ss) (Some bp) (op + 24) 8) as [vd|] eqn:Cd; [|discriminate].
destruct vd as [| bd od | | | | | | | | | ]; try discriminate.
apply andb_prop in Hpm as [Hpm Hgsz]. apply andb_prop in Hpm as [Hpm Ho0]. apply andb_prop in Hpm as [Hfa Hlt].
apply Z.eqb_eq in Ho0. subst od.
cbn [forallb] in Hfa. repeat rewrite andb_true_iff in Hfa. destruct Hfa as (Hd1 & Hd2 & Hd3 & _).
apply negb_true_iff, Nat.eqb_neq in Hd1, Hd2, Hd3.
destruct (gs_size gs bd) as [szt|] eqn:Hgs; [|discriminate].
unfold Canon.DecCanon.p4_got in Hgot.
destruct (sr_get (ss_regs ss) 12) as [| bg og | | | | | | | | | ] eqn:R12; try discriminate.
destruct bg as [|bg']; [|discriminate].
apply andb_prop in Hgot as [Hgot Hfac]. apply andb_prop in Hgot as [Hzg Hwr]. apply Z.leb_le in Hzg.
destruct (fact_of (f_atoms (ss_facts ss)) 0) as [f0|] eqn:Hf0; [|discriminate]. apply Z.leb_le in Hfac.
pose proof (fact_of_sound E _ 0%nat f0 (proj1 HG) Hf0) as (Hf0b & _).
pose proof YM05.alloc_ceiling_val as ACV.
(* the blocks *)
destruct (chk_gblk E _ gs bc oc (oc + AVCTX_SIZE) HG Hcb) as (Sc & Ic & Hc0' & Hc1'). unfold AVCTX_SIZE in Hc1'.
destruct (chk_gblk E _ gs bF oF (oF + 424) HG Hfb) as (SF & IF & HF0 & HF1).
destruct (chk_gblk E _ gs bp op (op + 36) HG Hpb) as (SP & IP & HP0 & HP1).
assert (ID : In (bd, U E szt) (gbx E gs)) by (apply in_map_iff; exists (bd, szt); split; [reflexivity | exact (gs_size_in gs bd szt Hgs)]).
destruct (gblk_facts E L A mem md gs k bc Sc HH HMR Ic) as (Kc0 & Kc1 & Kc2 & Kc).
destruct (gblk_facts E L A mem md gs k bF SF HH HMR IF) as (KF0 & KF1 & KF2 & KF).
destruct (gblk_facts E L A mem md gs k bp SP HH HMR IP) as (KP0 & KP1 & KP2 & KP).
destruct (gblk_facts E L A mem md gs k bd (U E szt) HH HMR ID) as (KD0 & KD1 & KD2 & KD).
assert (Dcf : sepr (u E bc) (u E bc + Sc) (u E bF) (u E bF + SF)) by exact (gblk_sep E L A mem md gs k bc Sc bF SF HH HMR Ic IF HneF).
assert (Dpc : sepr (u E bp) (u E bp + SP) (u E bc) (u E bc + Sc)) by exact (gblk_sep E L A mem md gs k bp SP bc Sc HH HMR IP Ic Hn1).
assert (Dpf : sepr (u E bp) (u E bp + SP) (u E bF) (u E bF + SF)) by exact (gblk_sep E L A mem md gs k bp SP bF SF HH HMR IP IF Hn2).
assert (Dcd : sepr (u E bc) (u E bc + Sc) (u E bd) (u E bd + (U E szt))) by exact (gblk_sep E L A mem md gs k bc Sc bd (U E szt) HH HMR Ic ID Hd1).
assert (Dfd : sepr (u E bF) (u E bF + SF) (u E bd) (u E bd + (U E szt))) by exact (gblk_sep E L A mem md gs k bF SF bd (U E szt) HH HMR IF ID Hd2).
assert (Dpd : sepr (u E bp) (u E bp + SP) (u E bd) (u E bd + (U E szt))) by exact (gblk_sep E L A mem md gs k bp SP bd (U E szt) HH HMR IP ID Hd3).
(* the argument values *)
set (c := bv_unsigned (getr regs 10%bv)). set (f := bv_unsigned (getr regs 11%bv)).
set (g := bv_unsigned (getr regs 12%bv)). set (p := bv_unsigned (getr regs 13%bv)).
assert (Ec : c = u E bc + oc).
{ unfold c, regs. rewrite (Hregs 10%bv). change (sr_get (ss_regs ss) 10%bv) with (sr_get (ss_regs ss) 10). rewrite R10.
  rewrite u_den. cbn [zden]. rewrite !(zc_small (u E bc + oc)) by lia. reflexivity. }
assert (Ef : f = u E bF + oF).
{ unfold f, regs. rewrite (Hregs 11%bv). change (sr_get (ss_regs ss) 11%bv) with (sr_get (ss_regs ss) 11). rewrite R11.
  rewrite u_den. cbn [zden]. rewrite !(zc_small (u E bF + oF)) by lia. reflexivity. }
assert (Ep : p = u E bp + op).
{ unfold p, regs. rewrite (Hregs 13%bv). change (sr_get (ss_regs ss) 13%bv) with (sr_get (ss_regs ss) 13). rewrite R13.
  rewrite u_den. cbn [zden]. rewrite !(zc_small (u E bp + op)) by lia. reflexivity. }
assert (Hsp' : spZ regs = u E 0 + zsp ss) by (unfold spZ, regs, u; exact Hsp).
assert (Hsplo' : alloc_ceiling + sc_stk Sd <= spZ regs) by (unfold spZ, regs; exact Hsplo).
assert (Eg : g = u E 0 + og).
{ unfold g, regs. rewrite (Hregs 12%bv). change (sr_get (ss_regs ss) 12%bv) with (sr_get (ss_regs ss) 12). rewrite R12.
  rewrite u_den. cbn [zden]. rewrite !(zc_small (u E 0 + og)) by (unfold u in *; lia). reflexivity. }
assert (Gr : alloc_ceiling + sc_stk Sd <= g /\ g + 4 <= 2 ^ 47) by (unfold u in *; lia).
(* the packet fields *)
pose proof (ltuL31_ok E _ _ HG Hlt) as Hs. set (sz := U E vs) in *.
assert (Fs : fld4 mem (p + 32) sz).
{ pose proof (cval4 E mem _ _ _ _ HM Cs ltac:(fold sz; lia)) as F. cbn [base_val] in F. fold (u E bp) in F.
  replace (p + 32) with (u E bp + (op + 32)) by lia. exact F. }
set (d := u E bd).
assert (Fd : fld8 mem (p + 24) d).
{ pose proof (cval8 E mem _ _ _ _ HM Cd) as F. cbn [base_val] in F. fold (u E bp) in F.
  assert (UV : U E (SOff bd 0) = u E bd) by (unfold U; rewrite u_den; cbn [zden]; rewrite !(zc_small (u E bd + 0)) by lia; unfold u; lia).
  rewrite UV in F. replace (p + 24) with (u E bp + (op + 24)) by lia. exact F. }
assert (Dsz : sz + PAD <= U E szt).
{ pose proof (geuL_pad_ok PAD E _ _ _ PADR HG Hgsz Hs) as Hb. fold sz in Hb. lia. }
(* the footprint cells are outside the callee's stack area and errno *)
assert (NSc : forall x, x < alloc_ceiling -> ~ in_img B x -> ~ scratch_k B (sc_stk Sd) regs x).
{ intros x Hx Hni Hs0. unfold scratch_k in Hs0. destruct Hs0 as [Hs0|Hs0]; [lia | exact (Hni (proj1 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFRel.errno_r_img x Hs0)))]. }
assert (APimg : forall i, 0 <= i < 8 -> in_img B (AP + i)) by (intros i Hi; apply codec_ALLOC_img; lia).
assert (APlow : forall i, 0 <= i < 8 -> AP + i < alloc_ceiling) by (intros i Hi; exact (proj2 (codec_IMG_LOW _ (APimg i Hi)))).
assert (APerr : sepr AP (AP + 8) (errno_addr B) (errno_addr B + 4)).
{ assert (C : ((AP + 8 <=? errno_addr B) || (errno_addr B + 4 <=? AP)) = true) by (vm_compute; reflexivity).
  unfold sepr. apply orb_prop in C as [C|C]; apply Z.leb_le in C; lia. }
assert (ERL : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling) by exact codec_ERRNO_LOW.
(* GBfp_e2 misses every cell of a block other than the frame's and avctx's +140 cell *)
assert (NFP : forall x, ~ (f <= x < f + 424) -> ~ (c + 140 <= x < c + 144) -> ~ in_img B x -> ~ GBfp_e2 (c, f) x).
{ intros x N1 N2 N3 Hx. destruct Hx as [(o & n & Hin & Hx)|[Hx|Hx]].
  - pose proof (fw2_bound o n Hin). lia.
  - lia.
  - apply N3. replace x with (AP + (x - AP)) by lia. apply APimg. change OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.GbHarness.ALLOC_PIXELS with AP in Hx. lia. }
exists (c, f, g, p, sz, w, ht, d). split.
{ cbn [Gc]. repeat split. }
split.
2:{ intros h' x. apply NOEXIT. }
unfold cstate. split; [split; [exact Hfrm | split; [|exact Hcpre]]|split].
- intros i v Hn Hi. rewrite ARGS in Hn. cbn beta iota in Hn.
  destruct i as [|[|[|[|i]]]]; cbn [nth_error] in Hn; try (destruct i; discriminate); injection Hn as <-; cbn [s_regs].
  + replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity). symmetry. apply Z_to_bv_bv_unsigned.
  + replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) by (apply bv_eq; reflexivity). symmetry. apply Z_to_bv_bv_unsigned.
  + replace (Z_to_bv 5 (10 + Z.of_nat 2)) with (12%bv : reg) by (apply bv_eq; reflexivity). symmetry. apply Z_to_bv_bv_unsigned.
  + replace (Z_to_bv 5 (10 + Z.of_nat 3)) with (13%bv : reg) by (apply bv_eq; reflexivity). symmetry. apply Z_to_bv_bv_unsigned.
- intros x Hx Hs0. apply FPR in Hx. cbn beta iota in Hx. cbn [s_regs] in Hs0. fold regs in Hs0.
  unfold y216_cells, y216_fcells in Hx.
  destruct Hx as [[Hx|[Hx|Hx]]|[[Hx|Hx]|[Hx|Hx]]].
  + unfold scratch_k in Hs0. destruct Hs0 as [Hs0|Hs0]; [lia|].
    pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFRel.errno_r_img x Hs0) as Ei. lia.
  + apply (NSc x ltac:(lia) (proj1 (proj2 (proj2 (Kc x ltac:(lia)))))). exact Hs0.
  + apply (NSc x ltac:(lia) (proj1 (proj2 (proj2 (KP x ltac:(lia)))))). exact Hs0.
  + apply (NSc x ltac:(lia) (proj1 (proj2 (proj2 (KF x ltac:(lia)))))). exact Hs0.
  + apply (NSc x ltac:(lia) (proj1 (proj2 (proj2 (KF x ltac:(lia)))))). exact Hs0.
  + apply (NSc x ltac:(lia) (proj1 (proj2 (proj2 (KD x ltac:(unfold d in *; lia)))))). exact Hs0.
  + destruct Hx as [(o & n & Hin & Hx)|[Hx|Hx]].
    * pose proof (fw2_bound o n Hin). apply (NSc x ltac:(lia) (proj1 (proj2 (proj2 (KF x ltac:(lia)))))). exact Hs0.
    * apply (NSc x ltac:(lia) (proj1 (proj2 (proj2 (Kc x ltac:(lia)))))). exact Hs0.
    * change OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.GbHarness.ALLOC_PIXELS with AP in Hx. unfold scratch_k in Hs0. destruct Hs0 as [Hs0|Hs0]; [pose proof (APlow (x - AP) ltac:(lia)); lia | unfold sepr in APerr; lia].
- apply PRER. cbn [hs s_L s_A s_mem s_md]. unfold cpreF3, h4, h8. cbn [h_mem h_A h_L].
  assert (Hw4 : fld4 mem (c + 112) w) by (rewrite Ec; exact Fw).
  assert (Hh4 : fld4 mem (c + 116) ht) by (rewrite Ec; exact Fh).
  split; [exact Hw4|]. split; [exact Hh4|]. split; [exact Rd|].
  split; [exact Fd|]. split; [exact Fs|]. split; [lia|].
  split.
  { unfold hrange. split; [lia|]. split; [lia|]. intros i Hi. split.
    - pose proof (wr_at_sound E mem _ _ _ _ HM Hwr i Hi) as W. cbn [base_val] in W. fold (u E 0) in W.
      replace (g + i) with (u E 0 + og + i) by lia. exact W.
    - intros Ho. pose proof (mr_owned_low B MR LAWS L A mem md (g + i) HMR Ho). lia. }
  split; [lia|]. split; [lia|]. split; [unfold sepr in Dpc; lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [unfold d; lia|]. split; [unfold d in *; lia|].
  split.
  { intros i Hi. destruct (proj1 (KD (d + i) ltac:(unfold d in *; lia))) as [b Hb]. exists b. change (mbyte zsegs mem (d + i) = Some b). unfold mbyte. rewrite Hb. reflexivity. }
  split.
  { intros x Hx. split; [|intros []]. unfold y216_cells in Hx.
    destruct Hx as [[Hx|[Hx|Hx]]|Hx].
    - intros Hf. destruct Hf as [(o & n & Hin & Hf)|[Hf|Hf]]; [pose proof (fw2_bound o n Hin); lia | lia |].
      change OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.GbHarness.ALLOC_PIXELS with AP in Hf. pose proof (APlow (x - AP) ltac:(lia)). lia.
    - apply NFP; [unfold sepr in Dcf; lia | lia | exact (proj1 (proj2 (proj2 (Kc x ltac:(lia)))))].
    - apply NFP; [unfold sepr in Dpf; lia | unfold sepr in Dpc; lia | exact (proj1 (proj2 (proj2 (KP x ltac:(lia)))))].
    - apply NFP; [unfold sepr in Dfd; unfold d in *; lia | unfold sepr in Dcd; unfold d in *; lia | exact (proj1 (proj2 (proj2 (KD x ltac:(unfold d in *; lia)))))]. }
  split; [exact Hid|].
  split; [exact HLOG|].
  split; [exact HGB|].
  split; [lia|]. split; [lia|].
  split.
  { intros x [Hx|Hx]; [exact (proj2 (proj2 (proj2 (KP x ltac:(lia))))) | exact (proj2 (proj2 (proj2 (KD x ltac:(unfold d in *; lia)))))]. }
  split; [lia|]. split; [lia|].
  split.
  { intros x [[Hx|Hx]|Hx]; [exact (proj2 (proj2 (proj2 (KF x ltac:(lia))))) | exact (proj2 (proj2 (proj2 (KF x ltac:(lia))))) |
                            exact (proj2 (proj2 (proj2 (Kc x ltac:(lia)))))]. }
  exact (disj_canon AVCTX_SIZE AVFRAME_SIZE c f g p d sz PAD _ _ _ _ _ _ _ _ _ _ alloc_ceiling ltac:(unfold AVCTX_SIZE; lia) ltac:(unfold AVFRAME_SIZE; lia)
    Ec Hc0' Hc1' Ef HF0 HF1 Ep HP0 HP1 ltac:(lia) Dsz Kc2 KF2 KP2 KD2 ltac:(pose proof STKR; rewrite HSTK in Gr; lia)
    Dcf Dpc Dpf Dcd Dfd Dpd).
Qed.
End mPre.
(* ---- CDecGbK.v body (CLJR installed text, substituted by scripts/liftP.py) ---- *)
(* CDecGbK (runs/cljr-ck, 2026-11-24): CDecGb restated over the K table DEC_CANON (GB_CLASS, gbc_jg); text otherwise verbatim (only the head rule Canon.DecCanon.wchk2 cdec_chk CR_clean is used, which DEC_CANON shares) *)
(* ================= CDecGb (Targa BigD/Dec6Gb parts A and C at CLJR: C_LITS (codec id 36, pix_fmt 7), IMGC without AL_JT47, the pixel budget at pf) ================= *)

(* ---- from in-progress-proofs/ffmpeg-targa-main/theories/Codec/BigD/Dec6Gb.v lines 256-571 ---- *)
(* FFALIGN(w, 8) as the compiled mask, on the int range (proof: the QOI root's GbArithN.land_pow2 / ffalign8_eq) *)
Lemma land_pow2 : forall x k, 0 <= x -> 0 <= k -> Z.land x (- 2 ^ k) = x / 2 ^ k * 2 ^ k.
Proof.
intros x k Hx Hk.
assert (E : - 2 ^ k = Z.lnot (Z.ones k)) by (rewrite Z.ones_equiv; unfold Z.lnot, Z.pred; lia).
rewrite E, <- Z.ldiff_land. rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2 by lia.
rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma ffalign8_eq : forall w, 0 <= w <= 2 ^ 31 - 9 -> ffalign8 w = ffalign w 8.
Proof.
intros w Hw. unfold ffalign8, ffalign. replace (w + 8 - 1) with (w + 7) by ring.
assert (E : Z.land (w + 7) (2 ^ 31 - 8) = Z.land (Z.land (w + 7) (- 2 ^ 3)) (2 ^ 31 - 1)).
{ rewrite <- Z.land_assoc. reflexivity. }
rewrite E, land_pow2 by lia. change (2 ^ 31 - 1) with (Z.ones 31). rewrite Z.land_ones by lia.
apply Z.mod_small. change (2 ^ 3) with 8. split; [apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia|].
assert ((w + 7) / 8 * 8 <= w + 7) by (pose proof (Z.mul_div_le (w + 7) 8); lia). lia.
Qed.
Lemma ffalign8_g : forall w, 0 <= w <= 2 ^ 31 - 9 -> w <= ffalign8 w <= w + 7 /\ (ffalign8 w >= 1 -> 1 <= w).
Proof.
intros w Hw. rewrite (ffalign8_eq w Hw). destruct (ffalign_bounds w 8 ltac:(lia) ltac:(lia)) as [B M].
split; [lia|]. intros H. destruct (Z.eq_dec w 0) as [->|N]; [|lia]. vm_compute in H. lia.
Qed.

(* ================= PART A: what the checks say about the call state =================
   gbc_view: at a call node whose DEC4 check passes, avctx (a0), the frame (a1), avctx->internal and
   internal->last_pkt_props lie in four distinct live user blocks (at least 880 / 424 / 64 / 104 bytes from the
   pointer), apart from each other; the literal and exact cells of p4_ctx / p4_frame / p4_img hold their values. *)
Section m.

Lemma U_off : forall E b o, 0 <= u E b + o < 2 ^ 64 -> U E (SOff b o) = u E b + o.
Proof. intros E b o H. unfold U. rewrite u_den. cbn [zden]. rewrite !(zc_small (u E b + o)) by lia. reflexivity. Qed.
Lemma ptr_at_parts : forall ss gs b o lo hi others b' o', ptr_at ss gs b o lo hi others = Some (b', o') ->
  cval_at (ss_mem ss) b o 8 = Some (SOff b' o') /\ in_blk_chk (ss_facts ss) gs b' (o' + lo) (o' + hi) = true /\
  ~ In b' others.
Proof.
intros ss gs b o lo hi others b' o' H. unfold ptr_at in H.
destruct (cval_at (ss_mem ss) b o 8) as [v|] eqn:Hc; [|discriminate].
destruct v as [| x y | | | | | | | | | ]; try discriminate.
destruct (in_blk_chk (ss_facts ss) gs x (y + lo) (y + hi) && forallb (fun z => negb (Nat.eqb z x)) others) eqn:Hk; [|discriminate].
injection H as <- <-. apply andb_prop in Hk as [Hk1 Hk2]. split; [reflexivity|]. split; [exact Hk1|].
intros Hin. rewrite forallb_forall in Hk2. specialize (Hk2 x Hin). rewrite Nat.eqb_refl in Hk2. discriminate.
Qed.
(* a ghost block from the checks: its user block, and the pointer's window inside it *)
Lemma gblk_user : forall E L A gs k b s, HeapInv E L A (gbx E gs) k -> In (b, s) (gbx E gs) ->
  exists p, In (p, s) (user_blocks A) /\ ptr_addr L p = u E b.
Proof. intros E L A gs k b s (HH1 & _) Hin. destruct (HH1 b s Hin) as (_ & _ & p & Hp & Hpa). exists p. split; [exact Hp | exact Hpa]. Qed.
Definition blk_at (L : layout) (A : astate) (x n : Z) : Prop :=
  exists p s, In (p, s) (user_blocks A) /\ ptr_addr L p <= x /\ x + n <= ptr_addr L p + s.
(* a live user block is disjoint from the loaded image (AllocExtra.ax_blocks_img), which is the contiguous range
   [AX_page_ro, AX_page_end): the block lies entirely below the image's read-only start or entirely above its end.
   This is what the (weakened) placement clauses of the joined contract ask; no bound on where mmap places blocks. *)
(* __malloc_replaced (a .bss int of musl, never written in the static binary) is 0 in the image *)
Lemma rom_repl : forall k, (k < 4)%nat -> seg_rom zsegs (Z_to_bv 64 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL + Z.of_nat k)) = Some (Z_to_bv 8 0).
Proof. intros k Hk. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvLogEnt.rom_of_loader. do 4 (destruct k as [|k]; [vm_compute; reflexivity|]). lia. Qed.
Lemma rom_repl' : forall i, 0 <= i < 4 -> seg_rom zsegs (Z_to_bv 64 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL + i)) = Some (Z_to_bv 8 0).
Proof. intros i Hi. rewrite <- (Z2Nat.id i) by lia. apply rom_repl. lia. Qed.
Lemma blk_off_img : forall L A m md p n, MR L A m md -> In (p, n) (user_blocks A) -> 0 < n ->
  ptr_addr L p + n <= AX_page_ro \/ AX_page_end <= ptr_addr L p.
Proof.
intros L A m md p n HMR Hin Hn.
destruct (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0k.img_gap native_image_ctx AX_page_ro (AX_page_end - AX_page_ro) (ptr_addr L p) n
  ltac:(intros x Hx; unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.in_img1; lia) ltac:(lia)
  ltac:(intros x Hx; replace x with (ptr_addr L p + (x - ptr_addr L p)) by lia; exact (ax_blocks_img AXr L A m md p n (x - ptr_addr L p) HMR Hin ltac:(lia)))
  Hn) as [H|H]; lia.
Qed.

(* a structure inside a block that is entirely below or above the image is itself below or above it *)
Lemma place_of_blk : forall P S x n, P + S <= AX_page_ro \/ AX_page_end <= P -> 4096 <= P <= x -> x + n <= P + S ->
  AX_page_end <= x \/ 4096 <= x /\ x + n <= AX_page_ro.
Proof. intros P S x n H1 H2 H3. lia. Qed.

Theorem gbc_view : forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k,
  InvL API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k -> cdec_chk ss gs k = true ->
  let m := ms_mem ms in let c := bv_unsigned (getr (ms_regs ms) 10%bv) in let f := bv_unsigned (getr (ms_regs ms) 11%bv) in
  exists avci lpp w ht maxp pt fl Lc Lf Li Ll,
    (* placement: four live user blocks, apart *)
    MR L A m md /\ st_init_done A = true /\
    blk_at L A c 880 /\ blk_at L A f 424 /\ blk_at L A avci 64 /\ blk_at L A lpp 104 /\
    4096 <= Lc <= c /\ c + 880 <= alloc_ceiling /\ 4096 <= Lf <= f /\ f + 424 <= alloc_ceiling /\
    4096 <= Li <= avci /\ avci + 64 <= alloc_ceiling /\ 4096 <= Ll <= lpp /\ lpp + 104 <= alloc_ceiling /\
    (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) /\ (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) /\
    (AX_page_end <= avci \/ 4096 <= avci /\ avci + 64 <= AX_page_ro) /\ (AX_page_end <= lpp \/ 4096 <= lpp /\ lpp + 104 <= AX_page_ro) /\
    (c + 880 <= f \/ f + 424 <= c) /\ (c + 880 <= avci \/ avci + 64 <= c) /\ (c + 880 <= lpp \/ lpp + 104 <= c) /\
    (f + 424 <= avci \/ avci + 64 <= f) /\ (f + 424 <= lpp \/ lpp + 104 <= f) /\ (avci + 64 <= lpp \/ lpp + 104 <= avci) /\
    (* avctx's cells *)
    fld4 m (c + 12) 0 /\ fld8 m (c + 16) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_DECODER /\ fld4 m (c + 24) CODEC /\ fld4 m (c + 64) 0 /\
    fld8 m (c + 128) (2 ^ 32) /\ fld4 m (c + 136) FMT /\ fld8 m (c + 408) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec.FGB2 /\
    fld8 m (c + 536) 0 /\ fld4 m (c + 720) 0 /\ fld4 m (c + 784) 0 /\ fld4 m (c + 856) 0 /\
    fld4 m (c + 112) w /\ fld4 m (c + 116) ht /\ fld4 m (c + 120) w /\ fld4 m (c + 124) ht /\ dims_g w ht /\ 0 <= w < 2 ^ 21 /\ 0 <= ht < 2 ^ 21 /\
    fld8 m (c + 792) maxp /\ 0 <= maxp <= 2 ^ 24 /\
    (exists v1 v2 v3 v4 v5 v6, fld4 m (c + 144) v1 /\ fld4 m (c + 148) v2 /\ fld4 m (c + 152) v3 /\ fld4 m (c + 156) v4 /\
       fld4 m (c + 160) v5 /\ fld4 m (c + 860) v6 /\ 0 <= v1 < 2 ^ 31 /\ 0 <= v2 < 2 ^ 31 /\ 0 <= v3 < 2 ^ 31 /\
       0 <= v4 < 2 ^ 31 /\ 0 <= v5 < 2 ^ 31 /\ 0 <= v6 < 2 ^ 31) /\
    fld8 m (c + 40) avci /\ fld8 m (avci + 56) lpp /\ fld4 m (lpp + 56) 0 /\
    (* the frame *)
    (forall E', Forall (chunk_ok zsegs E' m f) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbEinv4.fdx_chunks) /\ fld8 m (f + 96) f /\
    fld4 m (f + 120) pt /\ fld4 m (f + 276) fl /\ 0 <= pt < 2 ^ 32 /\ 0 <= fl < 2 ^ 31 /\
    (* the image cells *)
    IMG_RO IMGC (HS L A m md) /\
    (forall i, 0 <= i < 4 -> mbyte zsegs m (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL + i) = Some (Z_to_bv 8 0)) /\
    av_log_pre (HS L A m md) c.
Proof.
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k HI Hd m c f.
pose proof HI as ((HI2 & _) & _ & _ & _ & _). pose proof HI2 as ((HS & HSA & HMR & HW & HB & HH) & Hid).
pose proof HS as (_ & _ & _ & _ & _ & _ & Hregs & HM & HG).
assert (HIW : InvLW API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k).
{ destruct HI as ((X1 & X2) & X3 & X4 & X5 & X6). exact (conj X1 (conj X3 (conj X4 (conj X5 X6)))). }
pose proof YM05.alloc_ceiling_val as ACV.
unfold Canon.DecCanon.cdec_chk in Hd. apply andb_prop in Hd as [Hdim Hp4].
unfold Canon.DecCanon.prec_chk in Hp4. repeat rewrite andb_true_iff in Hp4. destruct Hp4 as (((((Hctx & Hfr) & _) & _) & Himg) & Hlog).
pose proof (cljr_log_adapter E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k HIW Hlog) as HLOG.
(* dimensions *)
unfold Canon.DecCanon.dimg_chk in Hdim. destruct (sr_get (ss_regs ss) 10) as [| bc oc | | | | | | | | | ] eqn:R10; try discriminate.
destruct (cval_at (ss_mem ss) (Some bc) (oc + 112) 4) as [vw|] eqn:Cw; [|discriminate].
destruct (cval_at (ss_mem ss) (Some bc) (oc + 116) 4) as [vh|] eqn:Ch; [|discriminate].
pose proof (DIMSV E _ vw vh HG Hdim) as Rd. pose proof (dims_g_rng _ _ Rd) as (Rw & Rh).
(* p4_ctx *)
unfold Canon.DecCanon.p4_ctx in Hctx. rewrite R10 in Hctx.
destruct (sr_get (ss_regs ss) 11) as [| bF oF | | | | | | | | | ] eqn:R11; try discriminate.
rewrite Cw, Ch in Hctx.
apply andb_prop in Hctx as [Hctx Hptr]. apply andb_prop in Hctx as [Hctx Hv31]. apply andb_prop in Hctx as [Hctx Hmx].
apply andb_prop in Hctx as [Hctx Hcod]. apply andb_prop in Hctx as [Hcb Hlits].
destruct (cval_at (ss_mem ss) (Some bc) (oc + 120) 4) as [vcw|] eqn:Ccw; [|discriminate].
destruct (cval_at (ss_mem ss) (Some bc) (oc + 124) 4) as [vch|] eqn:Cch; [|discriminate].
apply andb_prop in Hcod as [Ecw Ech]. pose proof (eqv4_ok E _ _ _ HG Ecw) as Ucw. pose proof (eqv4_ok E _ _ _ HG Ech) as Uch.
destruct (cval_at (ss_mem ss) (Some bc) (oc + 792) 8) as [vm|] eqn:Cm; [|discriminate].
pose proof (leu_ok E _ vm MAXP_BOUND HG Hmx ltac:(unfold MAXP_BOUND; lia)) as Rm. unfold MAXP_BOUND in Rm.
destruct (ptr_at ss gs (Some bc) (oc + 40) 0 64 [bc; bF]) as [[bi oi]|] eqn:Pi; [|discriminate].
destruct (ptr_at ss gs (Some bi) (oi + 56) 0 104 [bc; bF; bi]) as [[bl ol]|] eqn:Pl; [|discriminate].
rename Hptr into H56.
destruct (ptr_at_parts _ _ _ _ _ _ _ _ _ Pi) as (Ci & Bi & Ni). destruct (ptr_at_parts _ _ _ _ _ _ _ _ _ Pl) as (Cl & Bl & Nl).
(* p4_frame *)
unfold Canon.DecCanon.p4_frame in Hfr. rewrite R10, R11 in Hfr.
apply andb_prop in Hfr as [Hfr Hfl]. apply andb_prop in Hfr as [Hfr Hpt]. apply andb_prop in Hfr as [Hfr H96].
apply andb_prop in Hfr as [Hfr Hfdx]. apply andb_prop in Hfr as [HneF Hfb]. apply negb_true_iff, Nat.eqb_neq in HneF.
destruct (cval_at (ss_mem ss) (Some bF) (oF + 96) 8) as [v96|] eqn:C96; [|discriminate]. apply sv_eqb_eq in H96. subst v96.
(* the blocks *)
destruct (chk_gblk E _ gs bc oc (oc + AVCTX_SIZE) HG Hcb) as (Sc & Ic & Hc0 & Hc1). unfold AVCTX_SIZE in Hc1.
destruct (chk_gblk E _ gs bF oF (oF + 424) HG Hfb) as (SF & IF & HF0 & HF1).
destruct (chk_gblk E _ gs bi (oi + 0) (oi + 64) HG Bi) as (SI & II & HI0 & HI1).
destruct (chk_gblk E _ gs bl (ol + 0) (ol + 104) HG Bl) as (SL & IL & HL0 & HL1).
destruct (gblk_facts E L A m md gs k bc Sc HH HMR Ic) as (Kc0 & Kc1 & Kc2 & Kc).
destruct (gblk_facts E L A m md gs k bF SF HH HMR IF) as (KF0 & KF1 & KF2 & KF).
destruct (gblk_facts E L A m md gs k bi SI HH HMR II) as (KI0 & KI1 & KI2 & KI).
destruct (gblk_facts E L A m md gs k bl SL HH HMR IL) as (KL0 & KL1 & KL2 & KL).
assert (Nci : bc <> bi) by (intros X; apply Ni; left; exact X). assert (NFi : bF <> bi) by (intros X; apply Ni; right; left; exact X).
assert (Ncl : bc <> bl) by (intros X; apply Nl; left; exact X). assert (NFl : bF <> bl) by (intros X; apply Nl; right; left; exact X).
assert (Nil : bi <> bl) by (intros X; apply Nl; right; right; left; exact X).
pose proof (gblk_sep E L A m md gs k bc Sc bF SF HH HMR Ic IF HneF) as D1.
pose proof (gblk_sep E L A m md gs k bc Sc bi SI HH HMR Ic II Nci) as D2.
pose proof (gblk_sep E L A m md gs k bc Sc bl SL HH HMR Ic IL Ncl) as D3.
pose proof (gblk_sep E L A m md gs k bF SF bi SI HH HMR IF II NFi) as D4.
pose proof (gblk_sep E L A m md gs k bF SF bl SL HH HMR IF IL NFl) as D5.
pose proof (gblk_sep E L A m md gs k bi SI bl SL HH HMR II IL Nil) as D6.
destruct (gblk_user E L A gs k bc Sc HH Ic) as (pc & Upc & Apc).
destruct (gblk_user E L A gs k bF SF HH IF) as (pF & UpF & ApF).
destruct (gblk_user E L A gs k bi SI HH II) as (pI & UpI & ApI).
destruct (gblk_user E L A gs k bl SL HH IL) as (pL & UpL & ApL).
(* the pointer values *)
assert (Ec : c = u E bc + oc).
{ unfold c. rewrite (Hregs 10%bv). change (sr_get (ss_regs ss) 10%bv) with (sr_get (ss_regs ss) 10). rewrite R10.
  rewrite u_den. cbn [zden]. rewrite !(zc_small (u E bc + oc)) by lia. reflexivity. }
assert (Ef : f = u E bF + oF).
{ unfold f. rewrite (Hregs 11%bv). change (sr_get (ss_regs ss) 11%bv) with (sr_get (ss_regs ss) 11). rewrite R11.
  rewrite u_den. cbn [zden]. rewrite !(zc_small (u E bF + oF)) by lia. reflexivity. }
set (avci := u E bi + oi). set (lpp := u E bl + ol).
assert (Fi : fld8 m (c + 40) avci).
{ pose proof (cval8 E m _ _ _ _ HM Ci) as F. cbn [base_val] in F. fold (u E bc) in F. rewrite U_off in F by lia.
  rewrite Ec. replace (u E bc + oc + 40) with (u E bc + (oc + 40)) by lia. exact F. }
assert (Fl : fld8 m (avci + 56) lpp).
{ pose proof (cval8 E m _ _ _ _ HM Cl) as F. cbn [base_val] in F. fold (u E bi) in F. rewrite U_off in F by lia.
  unfold avci. replace (u E bi + oi + 56) with (u E bi + (oi + 56)) by lia. exact F. }
assert (F56 : fld4 m (lpp + 56) 0).
{ pose proof (lit4 E m _ _ _ 0 HM H56 ltac:(lia)) as F. cbn [base_val] in F. fold (u E bl) in F.
  unfold lpp. replace (u E bl + ol + 56) with (u E bl + (ol + 56)) by lia. exact F. }
(* the literal cells *)
cbn [forallb Canon.DecCanon.C_LITS] in Hlits. repeat rewrite andb_true_iff in Hlits.
destruct Hlits as (L12 & L16 & L24 & L64 & L128 & L136 & L408 & L536 & L720 & L784 & L856 & _).
assert (LC4 : forall o v, lit_at (ss_mem ss) (Some bc) (oc + o) 4 v = true -> 0 <= v < 2 ^ 32 -> fld4 m (c + o) v).
{ intros o v Hl Hv. pose proof (lit4 E m _ _ _ v HM Hl Hv) as F. cbn [base_val] in F. fold (u E bc) in F.
  rewrite Ec. replace (u E bc + oc + o) with (u E bc + (oc + o)) by lia. exact F. }
assert (LC8 : forall o v, lit_at (ss_mem ss) (Some bc) (oc + o) 8 v = true -> 0 <= v < 2 ^ 64 -> fld8 m (c + o) v).
{ intros o v Hl Hv. pose proof (lit8 E m _ _ _ v HM Hl Hv) as F. cbn [base_val] in F. fold (u E bc) in F.
  rewrite Ec. replace (u E bc + oc + o) with (u E bc + (oc + o)) by lia. exact F. }
assert (CC4 : forall o v, cval_at (ss_mem ss) (Some bc) (oc + o) 4 = Some v -> U E v < 2 ^ 32 -> fld4 m (c + o) (U E v)).
{ intros o v Hl Hv. pose proof (cval4 E m _ _ _ v HM Hl Hv) as F. cbn [base_val] in F. fold (u E bc) in F.
  rewrite Ec. replace (u E bc + oc + o) with (u E bc + (oc + o)) by lia. exact F. }
(* the int fields *)
cbn [forallb C_V31] in Hv31. repeat rewrite andb_true_iff in Hv31. destruct Hv31 as (X1 & X2 & X3 & X4 & X5 & X6 & _).
assert (EX4 : forall o, exact4 ss (Some bc) (oc + o) (2 ^ 31) = true -> exists v, fld4 m (c + o) v /\ 0 <= v < 2 ^ 31).
{ intros o Hx. destruct (exact4_sound E m ss _ _ _ HM HG Hx ltac:(lia)) as (v & F & Hv). cbn [base_val] in F. fold (u E bc) in F.
  exists v. split; [|exact Hv]. rewrite Ec. replace (u E bc + oc + o) with (u E bc + (oc + o)) by lia. exact F. }
destruct (EX4 144 X1) as (v1 & F1 & R1). destruct (EX4 148 X2) as (v2 & F2 & R2). destruct (EX4 152 X3) as (v3 & F3 & R3).
destruct (EX4 156 X4) as (v4 & F4 & R4). destruct (EX4 160 X5) as (v5 & F5 & R5). destruct (EX4 860 X6) as (v6 & F6 & R6).
(* the frame's cells *)
assert (EXF : forall o n, exact4 ss (Some bF) (oF + o) n = true -> 0 < n <= 2 ^ 32 -> exists v, fld4 m (f + o) v /\ 0 <= v < n).
{ intros o n Hx Hn. destruct (exact4_sound E m ss _ _ _ HM HG Hx Hn) as (v & F & Hv). cbn [base_val] in F. fold (u E bF) in F.
  exists v. split; [|exact Hv]. rewrite Ef. replace (u E bF + oF + o) with (u E bF + (oF + o)) by lia. exact F. }
destruct (EXF 120 (2 ^ 32) Hpt ltac:(lia)) as (pt & Fpt & Rpt). destruct (EXF 276 (2 ^ 31) Hfl ltac:(lia)) as (fl & Ffl & Rfl).
(* p4_img *)
unfold Canon.DecCanon.p4_img in Himg. apply andb_prop in Himg as [Himg Hrepl].
exists avci, lpp, (U E vw), (U E vh), (U E vm), pt, fl, (u E bc), (u E bF), (u E bi), (u E bl).
split; [exact HMR|]. split; [exact (init_done_of_block A (pc, Sc) (mr_wf B MR LAWS L A m md HMR) Upc)|].
split; [exists pc, Sc; split; [exact Upc | rewrite Apc; lia]|].
split; [exists pF, SF; split; [exact UpF | rewrite ApF; lia]|].
split; [exists pI, SI; split; [exact UpI | rewrite ApI; unfold avci; lia]|].
split; [exists pL, SL; split; [exact UpL | rewrite ApL; unfold lpp; lia]|].
split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [unfold avci; lia|]. split; [unfold avci; lia|].
split; [unfold lpp; lia|]. split; [unfold lpp; lia|].
assert (Q1 : 0 < Sc /\ 4096 <= u E bc <= c /\ c + 880 <= u E bc + Sc) by lia.
assert (Q2 : 0 < SF /\ 4096 <= u E bF <= f /\ f + 424 <= u E bF + SF) by lia.
assert (Q3 : 0 < SI /\ 4096 <= u E bi <= avci /\ avci + 64 <= u E bi + SI) by (unfold avci; lia).
assert (Q4 : 0 < SL /\ 4096 <= u E bl <= lpp /\ lpp + 104 <= u E bl + SL) by (unfold lpp; lia).
pose proof (blk_off_img L A m md pc Sc HMR Upc (proj1 Q1)) as B1. pose proof (blk_off_img L A m md pF SF HMR UpF (proj1 Q2)) as B2.
pose proof (blk_off_img L A m md pI SI HMR UpI (proj1 Q3)) as B3. pose proof (blk_off_img L A m md pL SL HMR UpL (proj1 Q4)) as B4.
rewrite Apc in B1. rewrite ApF in B2. rewrite ApI in B3. rewrite ApL in B4.
split; [exact (place_of_blk _ _ _ _ B1 (proj1 (proj2 Q1)) (proj2 (proj2 Q1)))|].
split; [exact (place_of_blk _ _ _ _ B2 (proj1 (proj2 Q2)) (proj2 (proj2 Q2)))|].
split; [exact (place_of_blk _ _ _ _ B3 (proj1 (proj2 Q3)) (proj2 (proj2 Q3)))|].
split; [exact (place_of_blk _ _ _ _ B4 (proj1 (proj2 Q4)) (proj2 (proj2 Q4)))|].
clear B1 B2 B3 B4 Q1 Q2 Q3 Q4.
split; [unfold sepr in D1; lia|]. split; [unfold sepr in D2; unfold avci; lia|]. split; [unfold sepr in D3; unfold lpp; lia|].
split; [unfold sepr in D4; unfold avci; lia|]. split; [unfold sepr in D5; unfold lpp; lia|]. split; [unfold sepr in D6; unfold avci, lpp; lia|].
split; [exact (LC4 12 0 L12 ltac:(lia))|]. split; [exact (LC8 16 _ L16 ltac:(unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_DECODER; lia))|].
split; [exact (LC4 24 CODEC L24 ltac:(lia))|]. split; [exact (LC4 64 0 L64 ltac:(lia))|].
split; [exact (LC8 128 _ L128 ltac:(lia))|]. split; [exact (LC4 136 FMT L136 ltac:(lia))|].
split; [exact (LC8 408 _ L408 ltac:(unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec.FGB2; cbn; lia))|].
split; [exact (LC8 536 0 L536 ltac:(lia))|]. split; [exact (LC4 720 0 L720 ltac:(lia))|].
split; [exact (LC4 784 0 L784 ltac:(lia))|]. split; [exact (LC4 856 0 L856 ltac:(lia))|].
split; [exact (CC4 112 vw Cw ltac:(lia))|]. split; [exact (CC4 116 vh Ch ltac:(lia))|].
split; [rewrite Ucw; exact (CC4 120 vcw Ccw ltac:(lia))|]. split; [rewrite Uch; exact (CC4 124 vch Cch ltac:(lia))|].
split; [exact Rd|]. split; [lia|]. split; [lia|].
split.
{ pose proof (cval8 E m _ _ _ _ HM Cm) as F. cbn [base_val] in F. fold (u E bc) in F.
  rewrite Ec. replace (u E bc + oc + 792) with (u E bc + (oc + 792)) by lia. exact F. }
split; [lia|].
split; [exists v1, v2, v3, v4, v5, v6; repeat split; assumption || lia|].
split; [exact Fi|]. split; [exact Fl|]. split; [exact F56|].
split.
{ intros E'. rewrite Forall_forall. intros ch Hch. rewrite forallb_forall in Hfdx. pose proof (chunk_lit_sound E m _ _ _ ch HM (Hfdx ch Hch) E') as Q.
  cbn [base_val] in Q. fold (u E bF) in Q. rewrite <- Ef in Q. exact Q. }
split.
{ pose proof (cval8 E m _ _ _ _ HM C96) as F. cbn [base_val] in F. fold (u E bF) in F. rewrite U_off in F by lia.
  rewrite Ef. replace (u E bF + oF + 96) with (u E bF + (oF + 96)) by lia. exact F. }
split; [exact Fpt|]. split; [exact Ffl|]. split; [lia|]. split; [lia|].
split; [exact (img_ro_of_chk IMGC E m (ss_mem ss) L A md HM Himg)|].
split.
{ intros i Hi. apply orb_prop in Hrepl as [Hrepl|Hrepl].
  2:{ destruct (img_chk_sound E m (ss_mem ss) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL 4 HM Hrepl i Hi) as (b & B1 & B2). rewrite B2.
      rewrite (rom_repl' i Hi) in B1. congruence. }
  pose proof (lit4 E m _ None _ 0 HM Hrepl ltac:(lia)) as F. cbn [base_val] in F.
  pose proof (F (Z.to_nat i) ltac:(lia)) as Q. rewrite Z2Nat.id in Q by lia. rewrite Z.add_0_l in Q. rewrite Q.
  f_equal. unfold le_byte. rewrite Z.shiftr_0_l, Zmod_0_l. reflexivity. }
exact HLOG.
Qed.

(* ================= PART B: helpers ================= *)
Lemma fld8_pair : forall m a w ht, 0 <= w < 2 ^ 32 -> 0 <= ht < 2 ^ 32 -> fld4 m a w -> fld4 m (a + 4) ht ->
  fld8 m a (w + 2 ^ 32 * ht).
Proof.
intros m a w ht Rw Rh H1 H2. unfold fld8, word_mem. intros k Hk.
assert (E : forall j, (j < 4)%nat -> le_byte (w + 2 ^ 32 * ht) 8 j = le_byte w 4 j /\ le_byte (w + 2 ^ 32 * ht) 8 (4 + j) = le_byte ht 4 j).
{ intros j Hj. unfold le_byte. change (8 * Z.of_nat 8) with 64. change (8 * Z.of_nat 4) with 32.
  rewrite (Z.mod_small (w + 2 ^ 32 * ht) (2 ^ 64)) by lia. rewrite (Z.mod_small w (2 ^ 32)) by lia. rewrite (Z.mod_small ht (2 ^ 32)) by lia.
  rewrite !Z.shiftr_div_pow2 by lia.
  destruct j as [|[|[|[|j]]]]; [| | | |lia]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ Z.mul]; split; Z.div_mod_to_equations; lia. }
destruct (Nat.lt_ge_cases k 4) as [Hk4|Hk4].
- rewrite (H1 k Hk4). rewrite (proj1 (E k Hk4)). reflexivity.
- replace k with (4 + (k - 4))%nat by lia. rewrite (proj2 (E (k - 4)%nat ltac:(lia))).
  replace (a + Z.of_nat (4 + (k - 4))) with (a + 4 + Z.of_nat (k - 4)) by lia. exact (H2 (k - 4)%nat ltac:(lia)).
Qed.
(* the bytes of a live user block are present *)
Lemma blk_bytes : forall L A m md x n, MR L A m md -> blk_at L A x n -> forall i, 0 <= i < n -> exists b, mbyte zsegs m (x + i) = Some b.
Proof.
intros L A m md x n HMR (p & s & Hin & H1 & H2) i Hi.
destruct (mr_blocks B MR LAWS L A m md p s (x - ptr_addr L p + i) HMR Hin ltac:(lia)) as ([b Hb] & _).
replace (ptr_addr L p + (x - ptr_addr L p + i)) with (x + i) in Hb by lia. exists b. unfold mbyte. rewrite Hb. reflexivity.
Qed.
Lemma blk_win : forall L A x n y e, blk_at L A x n -> x <= y -> e <= x + n ->
  exists p s, In (p, s) (user_blocks A) /\ ptr_addr L p <= y /\ e <= ptr_addr L p + s.
Proof. intros L A x n y e (p & s & Hin & H1 & H2) Hy He. exists p, s. split; [exact Hin | lia]. Qed.
(* readable 8 / 4 bytes carry some value *)
Lemma word8_of : forall m a, (forall i, 0 <= i < 8 -> exists b, mbyte zsegs m (a + i) = Some b) -> exists v, 0 <= v < 2 ^ 64 /\ fld8 m a v.
Proof. exact bytes_word8_7. Qed.
Lemma word4_of : forall m a, (forall i, 0 <= i < 4 -> exists b, mbyte zsegs m (a + i) = Some b) -> exists v, 0 <= v < 2 ^ 32 /\ fld4 m a v.
Proof. exact bytes_word4_7. Qed.
(* alloc_pixels / max_alloc_pixels (.bss) are readable in every memory *)
Lemma ap_readable : forall (m : word -> option byte) i, 0 <= i < 16 -> exists b, mbyte zsegs m (AP + i) = Some b.
Proof.
assert (C : forallb (fun k => match img_byte zsegs (AP + Z.of_nat k) with Some _ => true | None => false end) (seq 0 16) = true)
  by (vm_compute; reflexivity).
intros m i Hi. rewrite forallb_forall in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
unfold mbyte. destruct (m (Z_to_bv 64 (AP + i))) as [b|]; [exists b; reflexivity|].
unfold img_byte in C. destruct (seg_rom zsegs (Z_to_bv 64 (AP + i))) as [b|]; [exists b; reflexivity | discriminate C].
Qed.
(* image words *)
Lemma ro_word8 : forall h a v, ro_same h a 8 ->
  forallb (fun k => match img_byte zsegs (a + Z.of_nat k) with Some b => bv_eqb b (Z_to_bv 8 (le_byte v 8 k)) | None => false end) (seq 0 8) = true ->
  fld8 (h_mem h) a v.
Proof.
intros h a v Hr C k Hk. rewrite forallb_forall in C. specialize (C k ltac:(apply in_seq; lia)).
rewrite (Hr (Z.of_nat k) ltac:(lia)). destruct (img_byte zsegs (a + Z.of_nat k)) as [b|]; [|discriminate].
apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3h.bv_eqb_eq in C. rewrite C. reflexivity.
Qed.
Lemma ro_word4 : forall h a v, ro_same h a 4 ->
  forallb (fun k => match img_byte zsegs (a + Z.of_nat k) with Some b => bv_eqb b (Z_to_bv 8 (le_byte v 4 k)) | None => false end) (seq 0 4) = true ->
  fld4 (h_mem h) a v.
Proof.
intros h a v Hr C k Hk. rewrite forallb_forall in C. specialize (C k ltac:(apply in_seq; lia)).
rewrite (Hr (Z.of_nat k) ltac:(lia)). destruct (img_byte zsegs (a + Z.of_nat k)) as [b|]; [|discriminate].
apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3h.bv_eqb_eq in C. rewrite C. reflexivity.
Qed.

Lemma imgc_split : forall h, IMG_RO IMGC h ->
  IMG_RO OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_RO h /\ IMG_RO OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbProps.FP_RO h /\
  ro_same h (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvLogImg.IMG_CLS + 24) 8 /\ ro_same h OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA 8 /\
  ro_same h OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT 8 /\ ro_same h OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BaRun2.FREEP 8.
Proof.
intros h H. unfold Canon.DecCanon.IMGC, IMG_RO in H. cbn [Canon.DecCanon.cp_img] in H. rewrite IMGV in H. apply Forall_app in H as [H1 H2].
assert (F : IMG_RO OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_RO h).
{ unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbProps.FP_RO in H1. apply Forall_app in H1 as [H1 _]. exact H1. }
inversion H2 as [|? ? Q1 T1]; subst. inversion T1 as [|? ? Q2 T2]; subst. inversion T2 as [|? ? Q3 T3]; subst.
inversion T3 as [|? ? Q4 _]; subst. cbn [fst snd] in Q1, Q2, Q3, Q4.
split; [exact F|]. split; [exact H1|]. tauto.
Qed.


(* ---- from in-progress-proofs/ffmpeg-targa-main/theories/Codec/BigD/Dec6Gb.v lines 587-696 ---- *)
(* a wrapper lia does not look into: the placement and disjointness disjunctions are kept out of the context of the
   many lia calls that do not need them (each disjunction in context multiplies lia's work) *)
Definition hide (P : Prop) : Prop := P.
Variables (EVs : Z) (GBem GBok : hstate -> Z * Z -> Prop).
Definition GBJC (h : hstate) (cf : Z * Z) : Prop :=
  GBpre_ev3 (@csn_pre native_image_ctx) av_log_pre fu_pre_n EVs h cf \/ GBem h cf \/ GBok h cf.
(* a class of ff_get_buffer at the decode call, by the values it reads: avctx's width / height, max_pixels,
   alloc_pixels / max_alloc_pixels *)
Definition GB_CLASS (cls : Z -> Z -> Z -> Z -> Z -> Prop) (P : hstate -> Z * Z -> Prop) : Prop :=
  forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N,
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.Dec4Room.Q4 hmax Lm sb Ub Mg N ->
  InvL API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k -> (A_PN < k)%nat ->
  Forall (fun R => r2_check R ss gs ra k = true /\ req_ok (r2_req R ss) N) DEC_CANON ->
  rctx hmax Lm sb Ub Mg N -> RK hmax Lm Ub A (length gs) -> (length gs + CANON_GROW <= Mg)%nat ->
  forall w ht maxp alloc maxa,
  let m := ms_mem ms in let c := bv_unsigned (getr (ms_regs ms) 10%bv) in
  fld4 m (c + 112) w -> fld4 m (c + 116) ht -> fld8 m (c + 792) maxp -> fld8 m AP alloc -> fld8 m MAX_ALLOC_PIXELS_G maxa ->
  0 <= w < 2 ^ 32 -> 0 <= ht < 2 ^ 32 -> 0 <= maxp < 2 ^ 64 -> 0 <= alloc < 2 ^ 64 -> 0 <= maxa < 2 ^ 64 ->
  cls w ht maxp alloc maxa ->
  P (HS L A m md) (c, bv_unsigned (getr (ms_regs ms) 11%bv)).
(* the ENOMEM class: the size check passes, the pixel budget does not *)
Definition em_cls (w ht maxp alloc maxa : Z) : Prop := size2_ok (ffalign8 w) ht maxp /\ maxa < (alloc + GbFmt.pixelsf pf w ht) mod 2 ^ 64.
(* the success class: both pass *)
Definition ok_cls (w ht maxp alloc maxa : Z) : Prop := size2_ok (ffalign8 w) ht maxp /\ (alloc + GbFmt.pixelsf pf w ht) mod 2 ^ 64 <= maxa.
Hypothesis EMA : GB_CLASS em_cls GBem.
Hypothesis OKA : GB_CLASS ok_cls GBok.

Theorem gbc_jg :
  forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N,
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.Dec4Room.Q4 hmax Lm sb Ub Mg N ->
  InvL API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k -> (A_PN < k)%nat ->
  Forall (fun R => r2_check R ss gs ra k = true /\ req_ok (r2_req R ss) N) DEC_CANON ->
  rctx hmax Lm sb Ub Mg N -> RK hmax Lm Ub A (length gs) -> (length gs + CANON_GROW <= Mg)%nat ->
  GBJC (HS L A (ms_mem ms) md) (bv_unsigned (getr (ms_regs ms) 10%bv), bv_unsigned (getr (ms_regs ms) 11%bv)).
Proof.
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk Hc Hrc HR Hlen.
pose proof Hc as HcF. rewrite Forall_forall in Hc. destruct (Hc (Canon.DecCanon.wchk2 cdec_chk CR_clean) (or_introl eq_refl)) as [Hc0 _]. clear Hc.
cbn [Canon.DecCanon.wchk2 r2_check Canon.DecCanon.CR_clean zrule] in Hc0. apply andb_prop in Hc0 as [_ Hd4].
destruct (gbc_view E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k HI Hd4) as (avci & lpp & w & ht & maxp & pt & fl & Lc & Lf & Li & Ll &
  HMR & Hinit & Bc & Bf & Bi & Bl & Pc0 & Pc1 & Pf0 & Pf1 & Pi0 & Pi1 & Pl0 & Pl1 & Hc0 & Hf0 & Hi0 & Hl0 & D1 & D2 & D3 & D4 & D5 & D6 &
  F12 & F16 & F24 & F64 & F128 & F136 & F408 & F536 & F720 & F784 & F856 & Fw & Fh & Fcw & Fch & Rd & Rw & Rh & Fmx & Rmx &
  (v1 & v2 & v3 & v4 & v5 & v6 & V1 & V2 & V3 & V4 & V5 & V6 & R1 & R2 & R3 & R4 & R5 & R6) &
  Fi & Fl & F56 & Fdx & F96 & Fpt & Ffl & Rpt & Rfl & Himg & Hrepl & HLOG).
set (m := ms_mem ms) in *. set (c := bv_unsigned (getr (ms_regs ms) 10%bv)) in *. set (f := bv_unsigned (getr (ms_regs ms) 11%bv)) in *.
assert (PLC : hide ((AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) /\ (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) /\
  (AX_page_end <= avci \/ 4096 <= avci /\ avci + 64 <= AX_page_ro) /\ (AX_page_end <= lpp \/ 4096 <= lpp /\ lpp + 104 <= AX_page_ro) /\
  (c + 880 <= f \/ f + 424 <= c) /\ (c + 880 <= avci \/ avci + 64 <= c) /\ (c + 880 <= lpp \/ lpp + 104 <= c) /\
  (f + 424 <= avci \/ avci + 64 <= f) /\ (f + 424 <= lpp \/ lpp + 104 <= f) /\ (avci + 64 <= lpp \/ lpp + 104 <= avci)))
  by exact (conj Hc0 (conj Hf0 (conj Hi0 (conj Hl0 (conj D1 (conj D2 (conj D3 (conj D4 (conj D5 D6))))))))).
clear Hc0 Hf0 Hi0 Hl0 D1 D2 D3 D4 D5 D6.
pose proof YM05.alloc_ceiling_val as ACV.
assert (EIMG : AX_page_ro <= errno_addr B /\ errno_addr B + 4 <= AX_page_end).
{ pose proof (img_rng (errno_addr B + 3) (errno_img (errno_addr B + 3) ltac:(lia))).
  pose proof (img_rng (errno_addr B) (errno_img (errno_addr B) ltac:(lia))). lia. }
assert (DEC : AX_page_ro <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_DECODER /\ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_DECODER + 192 <= AX_page_end)
  by (unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_DECODER; lia).
destruct (imgc_split (HS L A m md) Himg) as (Hro & Hfro & Icls & Imaxa & Irsgot & Ifreep).
(* alloc_pixels / max_alloc_pixels *)
assert (MAP : MAX_ALLOC_PIXELS_G = AP + 8) by (vm_compute; reflexivity).
destruct (word8_of m AP (fun i Hi => ap_readable m i ltac:(lia))) as (alloc & Ral & Hap).
destruct (word8_of m (AP + 8) (fun i Hi => ltac:(rewrite <- Z.add_assoc; exact (ap_readable m (8 + i) ltac:(lia))))) as (maxa & Rma & Hmap).
rewrite <- MAP in Hmap.
(* block bytes *)
assert (BYc : forall i, 0 <= i < 880 -> exists b, mbyte zsegs m (c + i) = Some b) by exact (blk_bytes L A m md c 880 HMR Bc).
assert (BYl : forall i, 0 <= i < 104 -> exists b, mbyte zsegs m (lpp + i) = Some b) by exact (blk_bytes L A m md lpp 104 HMR Bl).
destruct (word8_of m (c + 776) (fun i Hi => ltac:(rewrite <- Z.add_assoc; exact (BYc (776 + i) ltac:(lia))))) as (sdp & Rsdp & F776).
destruct (word8_of m (lpp + 8) (fun i Hi => ltac:(rewrite <- Z.add_assoc; exact (BYl (8 + i) ltac:(lia))))) as (pts & Rpts & Fpts).
destruct (word8_of m (lpp + 64) (fun i Hi => ltac:(rewrite <- Z.add_assoc; exact (BYl (64 + i) ltac:(lia))))) as (dur & Rdur & Fdur).
destruct (word4_of m (lpp + 40) (fun i Hi => ltac:(rewrite <- Z.add_assoc; exact (BYl (40 + i) ltac:(lia))))) as (pfl & Rpfl & Fpfl).
assert (Fwh : fld8 m (c + 112) (w + 2 ^ 32 * ht)) by (apply fld8_pair; [lia | lia | exact Fw | replace (c + 112 + 4) with (c + 116) by lia; exact Fh]).
assert (FV : fp_vals (HS L A m md) c lpp FMT v1 v2 v3 v4 v5 v6 pts dur pfl).
{ unfold fp_vals, h4, h8. cbn [h_mem]. repeat (split; [assumption|]). repeat split; lia. }
assert (FDX : frame_dflt_x (HS L A m md) f) by (split; [exact Fdx | exact F96]).
assert (CSN : forall x, In x [0; 1; 2; 3] -> True) by (intros; exact I).
(* the class split *)
destruct (classic (size2_ok (ffalign8 w) ht maxp)) as [Hsz|Hnsz].
2:{ (* EINVAL *)
  left. unfold GBpre_ev3. cbn [fst snd]. split; [lia|]. split; [lia|]. split; [exact Bc|]. intros w' ht' Rw' Rh' Hw' Hh'.
  assert (Ew : w' = w) by (exact (h4_inj (HS L A m md) (c + 112) w' w Hw' Fw Rw' ltac:(lia))).
  assert (Eh : ht' = ht) by (exact (h4_inj (HS L A m md) (c + 116) ht' ht Hh' Fh Rh' ltac:(lia))). subst w' ht'.
  split; [|exact FDX].
  cbn [sc_pre S_ffgb_einval]. unfold h4, h8. cbn [h_mem h_A h_L].
  split; [exact Hro|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  pose proof PLC as PLC'. unfold hide in PLC'. destruct PLC' as (P1 & P2 & _ & _ & Q1 & _).
  split; [clear - Q1; lia|]. split; [clear - P1 EIMG; lia|]. split; [clear - P2 EIMG; lia|].
  split; [clear - P1 DEC; lia|]. split; [clear - P2 DEC; lia|]. clear P1 P2 Q1.
  split; [exact F12|]. split; [exact F16|]. split; [exact Fw|]. split; [exact Fh|]. split; [exact F536|].
  split; [lia|]. split; [lia|].
  split; [exists maxp; split; [exact Fmx|]; split; [lia | exact Hnsz]|].
  split.
  { unfold csn_pre, h4, h8. cbn [h_mem h_A]. destruct HLOG as (_ & _ & _ & _ & _ & _ & _ & HCB & HLVL).
    split; [apply (ro_word4 (HS L A m md)); [apply (ro_same_sub (HS L A m md) (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvLogImg.IMG_CLS + 24) 8); [exact Icls | lia | lia] | vm_compute; reflexivity]|].
    split; [apply (ro_word4 (HS L A m md)); [apply (ro_same_sub (HS L A m md) (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvLogImg.IMG_CLS + 24) 8); [exact Icls | lia | lia] | vm_compute; reflexivity]|].
    split; [exact HCB|]. split; [exact HLVL | exact Hinit]. }
  split; [exact HLOG|].
  split.
  { unfold fu_pre_n.
    split; [|split; [pose proof PLC as PLC'; unfold hide in PLC'; destruct PLC' as (_ & P2 & _); clear - P2 EIMG; lia|];
             split; [lia|]; split; [lia | exact Hinit]].
    split; [|exact F96]. intros E'.
    apply (cover_chunks E' E' m f OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbEinv4.fdx_chunks fref0); [vm_compute; reflexivity | exact (Fdx E')]. }
  split; [exact Hinit|].
  exact Bf. }
destruct (Z_lt_le_dec maxa ((alloc + GbFmt.pixelsf pf w ht) mod 2 ^ 64)) as [Hbud|Hbud].
- right; left. exact (EMA E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk HcF Hrc HR Hlen
    w ht maxp alloc maxa Fw Fh Fmx Hap Hmap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (conj Hsz Hbud)).
- right; right. exact (OKA E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk HcF Hrc HR Hlen
    w ht maxp alloc maxa Fw Fh Fmx Hap Hmap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (conj Hsz Hbud)).
Qed.
End m.
(* ---- CDecGbEK.v body (CLJR installed text, substituted by scripts/liftP.py) ---- *)
(* CDecGbEK (runs/cljr-ck, 2026-11-24): CDecGbE over DEC_CANON (IMG7_ADAPTER, img7_adapter, gb_class_em411); text otherwise verbatim *)
(* ================= CDecGbE (Targa BigD/Dec6GbE at 411) ================= *)

(* THE IMAGE-BYTE PREMISE: avcodec_align_dimensions2's YUV411P inputs (pixel descriptor 7, switch-table entry 7) still
   read as image bytes at the call.  CDEC's image list IMGC does not contain these two ranges (rule data, CDecRules), so
   this is not derivable from the checks; with IMGC extended by [(PIXDESC7, 112); (AL_JT7, 4)] it follows from
   img_chk_sound as the other image facts do (notice in runs/handoffs/cljr-rules.md). *)
Section i7.
Definition IMG7_ADAPTER : Prop :=
  forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N,
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.Dec4Room.Q4 hmax Lm sb Ub Mg N ->
  InvL API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k -> (A_PN < k)%nat ->
  Forall (fun R => r2_check R ss gs ra k = true /\ req_ok (r2_req R ss) N) DEC_CANON ->
  rctx hmax Lm sb Ub Mg N -> RK hmax Lm Ub A (length gs) -> (length gs + CANON_GROW <= Mg)%nat ->
  ro_same (HS L A (ms_mem ms) md) PIXDESC 112 /\
  ro_same (HS L A (ms_mem ms) md) AL_JT 4.

(* IMGC's last two entries (the 2026-11-22 extension) *)
Lemma imgc_7 : forall h, IMG_RO IMGC h ->
  ro_same h PIXDESC 112 /\ ro_same h AL_JT 4.
Proof.
intros h H. unfold Canon.DecCanon.IMGC, IMG_RO in H. cbn [Canon.DecCanon.cp_img] in H. rewrite IMGV in H. apply Forall_app in H as [_ H2].
inversion H2 as [|? ? _ T1]; subst. inversion T1 as [|? ? _ T2]; subst. inversion T2 as [|? ? _ T3]; subst.
inversion T3 as [|? ? _ T4]; subst. inversion T4 as [|? ? Q5 T5]; subst. inversion T5 as [|? ? Q6 _]; subst.
cbn [fst snd] in Q5, Q6. split; assumption.
Qed.

(* the adapter, from the image check of CDEC's first rule *)
Theorem img7_adapter : IMG7_ADAPTER.
Proof.
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk Hc Hrc HR Hlen.
rewrite Forall_forall in Hc. destruct (Hc (Canon.DecCanon.wchk2 cdec_chk CR_clean) (or_introl eq_refl)) as [Hc0 _]. clear Hc.
cbn [Canon.DecCanon.wchk2 r2_check Canon.DecCanon.CR_clean zrule] in Hc0. apply andb_prop in Hc0 as [_ Hd4].
destruct (gbc_view E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k HI Hd4) as (avci & lpp & w & ht & maxp & pt & fl & Lc & Lf & Li & Ll &
  HMR & Hinit & Bc & Bf & Bi & Bl & Pc0 & Pc1 & Pf0 & Pf1 & Pi0 & Pi1 & Pl0 & Pl1 & Hc0 & Hf0 & Hi0 & Hl0 & D1 & D2 & D3 & D4 & D5 & D6 &
  F12 & F16 & F24 & F64 & F128 & F136 & F408 & F536 & F720 & F784 & F856 & Fw & Fh & Fcw & Fch & Rd & Rw & Rh & Fmx & Rmx &
  (v1 & v2 & v3 & v4 & v5 & v6 & V1 & V2 & V3 & V4 & V5 & V6 & R1 & R2 & R3 & R4 & R5 & R6) &
  Fi & Fl & F56 & Fdx & F96 & Fpt & Ffl & Rpt & Rfl & Himg & Hrepl & HLOG).
exact (imgc_7 _ Himg).
Qed.
End i7.
(* blk_atH: OkHelpP.blk_atH (identical) *)


(* ---- from in-progress-proofs/ffmpeg-targa-main/theories/Codec/BigD/Dec6GbE.v lines 255-350 ---- *)
Section m.
Variable EMs : Z.
Theorem gb_class_em411 : IMG7_ADAPTER -> GB_CLASS em_cls (GBpre_em3P av_log_pre (AL_PREP PIXDESC AL_JT)).
Proof.
intros HI7 E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk Hc Hrc HR Hlen
  w0 ht0 maxp0 alloc maxa m0 c0 Fw0 Fh0 Fmx0 Hap Hmap Rw0 Rh0 Rmx0 Ral Rma [Hsz Hbud].
subst m0 c0.
pose proof Hc as HcF. rewrite Forall_forall in Hc. destruct (Hc (Canon.DecCanon.wchk2 cdec_chk CR_clean) (or_introl eq_refl)) as [Hc0 _]. clear Hc.
cbn [Canon.DecCanon.wchk2 r2_check Canon.DecCanon.CR_clean zrule] in Hc0. apply andb_prop in Hc0 as [_ Hd4].
destruct (gbc_view E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k HI Hd4) as (avci & lpp & w & ht & maxp & pt & fl & Lc & Lf & Li & Ll &
  HMR & Hinit & Bc & Bf & Bi & Bl & Pc0 & Pc1 & Pf0 & Pf1 & Pi0 & Pi1 & Pl0 & Pl1 & Hc0 & Hf0 & Hi0 & Hl0 & D1 & D2 & D3 & D4 & D5 & D6 &
  F12 & F16 & F24 & F64 & F128 & F136 & F408 & F536 & F720 & F784 & F856 & Fw & Fh & Fcw & Fch & Rd & Rw & Rh & Fmx & Rmx &
  (v1 & v2 & v3 & v4 & v5 & v6 & V1 & V2 & V3 & V4 & V5 & V6 & R1 & R2 & R3 & R4 & R5 & R6) &
  Fi & Fl & F56 & Fdx & F96 & Fpt & Ffl & Rpt & Rfl & Himg & Hrepl & HLOG).
set (m := ms_mem ms) in *. set (c := bv_unsigned (getr (ms_regs ms) 10%bv)) in *. set (f := bv_unsigned (getr (ms_regs ms) 11%bv)) in *.
assert (PLC : hide ((AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) /\ (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) /\
  (AX_page_end <= avci \/ 4096 <= avci /\ avci + 64 <= AX_page_ro) /\ (AX_page_end <= lpp \/ 4096 <= lpp /\ lpp + 104 <= AX_page_ro) /\
  (c + 880 <= f \/ f + 424 <= c) /\ (c + 880 <= avci \/ avci + 64 <= c) /\ (c + 880 <= lpp \/ lpp + 104 <= c) /\
  (f + 424 <= avci \/ avci + 64 <= f) /\ (f + 424 <= lpp \/ lpp + 104 <= f) /\ (avci + 64 <= lpp \/ lpp + 104 <= avci)))
  by exact (conj Hc0 (conj Hf0 (conj Hi0 (conj Hl0 (conj D1 (conj D2 (conj D3 (conj D4 (conj D5 D6))))))))).
clear Hc0 Hf0 Hi0 Hl0 D1 D2 D3 D4 D5 D6.
pose proof YM05.alloc_ceiling_val as ACV.
assert (EIMG : AX_page_ro <= errno_addr B /\ errno_addr B + 4 <= AX_page_end).
{ pose proof (img_rng (errno_addr B + 3) (errno_img (errno_addr B + 3) ltac:(lia))).
  pose proof (img_rng (errno_addr B) (errno_img (errno_addr B) ltac:(lia))). lia. }
assert (DEC : AX_page_ro <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_DECODER /\ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_DECODER + 192 <= AX_page_end)
  by (unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_DECODER; lia).
destruct (imgc_split (HS L A m md) Himg) as (Hro & Hfro & Icls & Imaxa & Irsgot & Ifreep).
destruct (HI7 E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk HcF Hrc HR Hlen) as (Id7 & Ijt).
(* block bytes *)
assert (BYc : forall i, 0 <= i < 880 -> exists b, mbyte zsegs m (c + i) = Some b) by exact (blk_bytes L A m md c 880 HMR Bc).
assert (BYl : forall i, 0 <= i < 104 -> exists b, mbyte zsegs m (lpp + i) = Some b) by exact (blk_bytes L A m md lpp 104 HMR Bl).
destruct (word8_of m (c + 776) (fun i Hi => ltac:(rewrite <- Z.add_assoc; exact (BYc (776 + i) ltac:(lia))))) as (sdp & Rsdp & F776).
destruct (word8_of m (lpp + 8) (fun i Hi => ltac:(rewrite <- Z.add_assoc; exact (BYl (8 + i) ltac:(lia))))) as (pts & Rpts & Fpts).
destruct (word8_of m (lpp + 64) (fun i Hi => ltac:(rewrite <- Z.add_assoc; exact (BYl (64 + i) ltac:(lia))))) as (dur & Rdur & Fdur).
destruct (word4_of m (lpp + 40) (fun i Hi => ltac:(rewrite <- Z.add_assoc; exact (BYl (40 + i) ltac:(lia))))) as (pfl & Rpfl & Fpfl).
assert (Fwh : fld8 m (c + 112) (w + 2 ^ 32 * ht)) by (apply fld8_pair; [lia | lia | exact Fw | replace (c + 112 + 4) with (c + 116) by lia; exact Fh]).
assert (FV : fp_vals (HS L A m md) c lpp FMT v1 v2 v3 v4 v5 v6 pts dur pfl).
{ unfold fp_vals, h4, h8. cbn [h_mem]. repeat (split; [assumption|]). repeat split; lia. }
assert (FDX : frame_dflt_x (HS L A m md) f) by (split; [exact Fdx | exact F96]).
assert (CSN : forall x, In x [0; 1; 2; 3] -> True) by (intros; exact I).
assert (Ew : w0 = w) by (exact (h4_inj (HS L A m md) (c + 112) w0 w Fw0 Fw Rw0 ltac:(lia))).
assert (Eh : ht0 = ht) by (exact (h4_inj (HS L A m md) (c + 116) ht0 ht Fh0 Fh Rh0 ltac:(lia))).
assert (Em : maxp0 = maxp) by (exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbG2d.h8_inj (HS L A m md) (c + 792) maxp0 maxp Fmx0 Fmx Rmx0 ltac:(lia))).
subst w0 ht0 maxp0.
  unfold GBpre_em3P. cbn [fst snd]. split; [lia|]. split; [lia|]. intros w' ht' Rw' Rh' Hw' Hh'.
  assert (Ew : w' = w) by (exact (h4_inj (HS L A m md) (c + 112) w' w Hw' Fw Rw' ltac:(lia))).
  assert (Eh : ht' = ht) by (exact (h4_inj (HS L A m md) (c + 116) ht' ht Hh' Fh Rh' ltac:(lia))). subst w' ht'.
  destruct (ffalign8_g w ltac:(lia)) as (A8 & A8w). destruct Hsz as (S1 & S2 & S3 & S4).
  unfold em_preP. unfold h4, h8. cbn [h_mem h_A h_L].
  split; [exact Hro|].
  pose proof PLC as PLC'. unfold hide in PLC'. destruct PLC' as (P1 & P2 & _ & _ & Q1 & _).
  split; [exact P1|]. split; [exact Pc1|]. split; [exact P2|]. split; [exact Pf1|]. split; [exact Q1|]. clear P1 P2 Q1.
  split; [exact F12|]. split; [exact F16|]. split; [exact Fw|]. split; [exact Fh|]. split; [exact Fcw|]. split; [exact Fch|].
  split; [exact F136|]. split; [exact F408|]. split; [exact F536|]. split; [exact F720|].
  split; [lia|]. split; [lia|].
  split; [exists maxp; split; [exact Fmx | split; [exact S1|]; split; [exact S2|]; split; [exact S3 | exact S4]]|].
  split.
  { exists avci, lpp. unfold fp_ctx, h4, h8. cbn [h_mem h_A h_L].
    split; [exact Hfro|].
    unfold hide in PLC. destruct PLC as (P1 & P2 & P3 & P4 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
    split; [exact P1|]. split; [exact Pc1|]. split; [exact P2|]. split; [exact Pf1|]. split; [exact P3|]. split; [exact Pi1|].
    split; [exact P4|]. split; [exact Pl1|]. split; [exact Q1|]. split; [clear - Q2; lia|]. split; [exact Q3|].
    split; [clear - Q4; lia|]. split; [exact Q5|]. split; [clear - Q6; lia|]. clear P1 P2 P3 P4 Q1 Q2 Q3 Q4 Q5 Q6.
    split; [exact F12|]. split; [exact F16|]. split; [exact Fi|]. split; [exact F64|]. split; [exact F128|].
    split; [exact F784|]. split; [exact F856|]. split; [exists sdp; split; [lia | exact F776]|].
    split; [exact Fl|]. split; [exact F56|]. exists FMT, v1, v2, v3, v4, v5, v6, pts, dur, pfl. exact FV. }
  split.
  { exists CODEC, alloc, maxa. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec.h1. cbn [h_mem].
    split; [exact F24|]. split; [lia|].
    split; [pose proof (img_ro_get OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_RO (HS L A m md) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_DECODER 192 Hro ltac:(right; left; reflexivity) 24 ltac:(lia)) as Q;
            cbn [h_mem] in Q; rewrite Q; vm_compute; reflexivity|].
    split; [exact Hap|]. split; [exact Hmap|]. split; [lia|]. split; [lia | exact Hbud]. }
  split; [intros i Hi; exact (plain_not_owned API AXr L A m md _ HMR (codec_ALLOC_img i ltac:(lia)) (codec_ALLOC_ctx i ltac:(lia)) (codec_ALLOC_static i ltac:(lia)))|].
  split.
  { pose proof PLC as PLC'. unfold hide in PLC'. destruct PLC' as (P1 & _).
    unfold AL_PREP, h4. cbn [h_mem].
    split; [lia|]. split; [lia|]. split; [exact F24|]. split; [exact F136|]. split; [exact F720|].
    split; [exact (ro_img_same _ _ _ Id7)|]. split; [exact (ro_img_same _ _ _ Ijt)|].
    clear - P1.
    assert (Lit : AX_page_ro <= PIXDESC /\ PIXDESC + 112 <= AX_page_end /\
                  AX_page_ro <= AL_JT /\ AL_JT + 4 <= AX_page_end) by (repeat split; apply Z.leb_le; vm_compute; reflexivity).
    lia. }
  split; [exact HLOG|].
  split; [split; [exact FDX | exists fl; split; [lia | exact Ffl]]|].
  split; [exact Hinit|]. split; [exact Bf|]. exact (blk_win L A c 880 (c + 140) (c + 144) Bc ltac:(lia) ltac:(lia)).
Qed.
(* the frame and avctx->sw_pix_fmt in live user blocks (Dec4Closed.GBblk_j5's ENOMEM branch, over S_ffgb_enomem2g) *)
Lemma blk_em411 : forall h c f w ht, GBpre_em3P av_log_pre (AL_PREP PIXDESC AL_JT) h (c, f) ->
  h4 h (c + 112) w -> h4 h (c + 116) ht -> 0 <= w < 2 ^ 32 -> 0 <= ht < 2 ^ 32 -> blk_atH h f 424 /\ blk_atH h (c + 140) 4.
Proof.
intros h c f w ht H Hw Hh Rw Rh. unfold GBpre_em3P in H. destruct H as (_ & _ & Hg).
pose proof (Hg w ht Rw Rh Hw Hh) as Hs. unfold em_preP in Hs.
repeat match type of Hs with _ /\ (_ /\ _) => destruct Hs as [_ Hs] end.
destruct Hs as ((pF & nF & HinF & HF1 & HF2) & (pc & sc & Hpc & Hpc1 & Hpc2)).
split; [exists pF, nF | exists pc, sc]; repeat split; (assumption || lia).
Qed.
End m.
(* ---- CDecGbOK.v body (CLJR installed text, substituted by scripts/liftP.py) ---- *)
(* CDecGbOK (runs/cljr-ck, 2026-11-24): CDecGbO over DEC_CANON (gb_class_ok411); text otherwise verbatim *)
(* ================= CDecGbO (Targa BigD/Dec6GbO at 411) ================= *)

(* the 411 buffer sizes are below the room chain's NMAX in the success class (GbFmt.sz_bounds_g at pf411) *)
Lemma sizes_nmax_P : forall w ht maxp, 1 <= w <= 2 ^ 31 - 9 -> size2_ok (ffalign8 w) ht maxp -> maxp <= 2 ^ 24 ->
  0 <= sz0_P w ht <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.RoomChain.NMAX /\ 0 <= sz12_P w ht <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.RoomChain.NMAX.
Proof.
intros w ht maxp Hw Hs Hm. rewrite (ffalign8_eq w ltac:(lia)) in Hs.
destruct (GbFmt.sz_bounds_g pf pf_ok w ht maxp ltac:(lia) Hs Hm) as (S0 & S1).
unfold sz0_P, sz12_P, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.RoomChain.NMAX. lia.
Qed.
(* the 411 read-only list from FFGB_RO and descriptor 7 *)
Lemma ro411_of : forall h, IMG_RO OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_RO h -> ro_same h PIXDESC 112 ->
  ROP h.
Proof.
intros h H D. unfold ROP, IMG_RO in *. rewrite Forall_forall in *.
intros an Hin. unfold FFGB_ROP in Hin. cbn [In app] in Hin. destruct Hin as [<-|Hin].
- cbn [fst snd]. replace FFGB_DESCP with PIXDESC by (vm_compute; reflexivity). exact D.
- apply H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_RO in *. cbn [app skipn In] in Hin |- *. tauto.
Qed.


(* ---- from in-progress-proofs/ffmpeg-targa-main/theories/Codec/BigD/Dec6GbO.v lines 256-355 ---- *)
Section m.
Theorem gb_class_ok411 : IMG7_ADAPTER -> GB_CLASS ok_cls GBpre_okP.
Proof.
intros HI7 E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk Hc Hrc HR Hlen
  w0 ht0 maxp0 alloc maxa m0 c0 Fw0 Fh0 Fmx0 Hap Hmap Rw0 Rh0 Rmx0 Ral Rma [Hsz Hbud].
subst m0 c0.
pose proof Hc as HcF. rewrite Forall_forall in Hc. destruct (Hc (Canon.DecCanon.wchk2 cdec_chk CR_clean) (or_introl eq_refl)) as [Hc0 _]. clear Hc.
cbn [Canon.DecCanon.wchk2 r2_check Canon.DecCanon.CR_clean zrule] in Hc0. apply andb_prop in Hc0 as [_ Hd4].
destruct (gbc_view E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k HI Hd4) as (avci & lpp & w & ht & maxp & pt & fl & Lc & Lf & Li & Ll &
  HMR & Hinit & Bc & Bf & Bi & Bl & Pc0 & Pc1 & Pf0 & Pf1 & Pi0 & Pi1 & Pl0 & Pl1 & Hc0 & Hf0 & Hi0 & Hl0 & D1 & D2 & D3 & D4 & D5 & D6 &
  F12 & F16 & F24 & F64 & F128 & F136 & F408 & F536 & F720 & F784 & F856 & Fw & Fh & Fcw & Fch & Rd & Rw & Rh & Fmx & Rmx &
  (v1 & v2 & v3 & v4 & v5 & v6 & V1 & V2 & V3 & V4 & V5 & V6 & R1 & R2 & R3 & R4 & R5 & R6) &
  Fi & Fl & F56 & Fdx & F96 & Fpt & Ffl & Rpt & Rfl & Himg & Hrepl & HLOG).
set (m := ms_mem ms) in *. set (c := bv_unsigned (getr (ms_regs ms) 10%bv)) in *. set (f := bv_unsigned (getr (ms_regs ms) 11%bv)) in *.
assert (PLC : hide ((AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) /\ (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) /\
  (AX_page_end <= avci \/ 4096 <= avci /\ avci + 64 <= AX_page_ro) /\ (AX_page_end <= lpp \/ 4096 <= lpp /\ lpp + 104 <= AX_page_ro) /\
  (c + 880 <= f \/ f + 424 <= c) /\ (c + 880 <= avci \/ avci + 64 <= c) /\ (c + 880 <= lpp \/ lpp + 104 <= c) /\
  (f + 424 <= avci \/ avci + 64 <= f) /\ (f + 424 <= lpp \/ lpp + 104 <= f) /\ (avci + 64 <= lpp \/ lpp + 104 <= avci)))
  by exact (conj Hc0 (conj Hf0 (conj Hi0 (conj Hl0 (conj D1 (conj D2 (conj D3 (conj D4 (conj D5 D6))))))))).
clear Hc0 Hf0 Hi0 Hl0 D1 D2 D3 D4 D5 D6.
pose proof YM05.alloc_ceiling_val as ACV.
assert (EIMG : AX_page_ro <= errno_addr B /\ errno_addr B + 4 <= AX_page_end).
{ pose proof (img_rng (errno_addr B + 3) (errno_img (errno_addr B + 3) ltac:(lia))).
  pose proof (img_rng (errno_addr B) (errno_img (errno_addr B) ltac:(lia))). lia. }
assert (DEC : AX_page_ro <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_DECODER /\ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_DECODER + 192 <= AX_page_end)
  by (unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_DECODER; lia).
destruct (imgc_split (HS L A m md) Himg) as (Hro & Hfro & Icls & Imaxa & Irsgot & Ifreep).
destruct (HI7 E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk HcF Hrc HR Hlen) as (Id7 & Ijt).
assert (RO7 : ROP (HS L A m md)) by exact (ro411_of _ Hro Id7).
(* block bytes *)
assert (BYc : forall i, 0 <= i < 880 -> exists b, mbyte zsegs m (c + i) = Some b) by exact (blk_bytes L A m md c 880 HMR Bc).
assert (BYl : forall i, 0 <= i < 104 -> exists b, mbyte zsegs m (lpp + i) = Some b) by exact (blk_bytes L A m md lpp 104 HMR Bl).
destruct (word8_of m (c + 776) (fun i Hi => ltac:(rewrite <- Z.add_assoc; exact (BYc (776 + i) ltac:(lia))))) as (sdp & Rsdp & F776).
destruct (word8_of m (lpp + 8) (fun i Hi => ltac:(rewrite <- Z.add_assoc; exact (BYl (8 + i) ltac:(lia))))) as (pts & Rpts & Fpts).
destruct (word8_of m (lpp + 64) (fun i Hi => ltac:(rewrite <- Z.add_assoc; exact (BYl (64 + i) ltac:(lia))))) as (dur & Rdur & Fdur).
destruct (word4_of m (lpp + 40) (fun i Hi => ltac:(rewrite <- Z.add_assoc; exact (BYl (40 + i) ltac:(lia))))) as (pfl & Rpfl & Fpfl).
assert (Fwh : fld8 m (c + 112) (w + 2 ^ 32 * ht)) by (apply fld8_pair; [lia | lia | exact Fw | replace (c + 112 + 4) with (c + 116) by lia; exact Fh]).
assert (FV : fp_vals (HS L A m md) c lpp FMT v1 v2 v3 v4 v5 v6 pts dur pfl).
{ unfold fp_vals, h4, h8. cbn [h_mem]. repeat (split; [assumption|]). repeat split; lia. }
assert (FDX : frame_dflt_x (HS L A m md) f) by (split; [exact Fdx | exact F96]).
assert (CSN : forall x, In x [0; 1; 2; 3] -> True) by (intros; exact I).
assert (Ew : w0 = w) by (exact (h4_inj (HS L A m md) (c + 112) w0 w Fw0 Fw Rw0 ltac:(lia))).
assert (Eh : ht0 = ht) by (exact (h4_inj (HS L A m md) (c + 116) ht0 ht Fh0 Fh Rh0 ltac:(lia))).
assert (Em : maxp0 = maxp) by (exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbG2d.h8_inj (HS L A m md) (c + 792) maxp0 maxp Fmx0 Fmx Rmx0 ltac:(lia))).
subst w0 ht0 maxp0.
  destruct (ffalign8_g w ltac:(lia)) as (A8 & A8w). pose proof Hsz as (S1 & S2 & S3 & S4).
  assert (Hwh : w * ht <= 2 ^ 24).
  { clear - A8 S2 S4 Rmx Rw Rh. set (a := ffalign8 w) in *. assert (w * ht <= a * ht) by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
  assert (HD8 : (w + 128) * (ht + 128) < 2 ^ 28).
  { clear - A8 S1 S2 S3 Rw. set (a := ffalign8 w) in *. assert ((w + 128) * (ht + 128) <= (a + 128) * (ht + 128)) by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
  destruct Hrc as (HLm & HLN & Hsb & Hsbh & Hhm & ROOM).
  assert (W1 : 1 <= w) by (apply A8w; lia).
  destruct (sizes_nmax_P w ht maxp ltac:(lia) Hsz ltac:(lia)) as (Z0 & Z12).
  destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.Dec4Room.q4_rooms hmax Lm sb Ub Mg N A (length gs) (sz0_P w ht) (sz12_P w ht) (sz12_P w ht) HQ Hsb Hsbh ltac:(lia) HR
    ltac:(unfold Canon.DecCanon.CANON_GROW in Hlen; lia) Z0 Z12 Z12) as (Hres & Hr1 & Hr2 & Hr3 & Hr72).
  exists w, ht, maxp, avci, lpp, pt, fl, alloc, maxa, (bnd_small (Ub + Mg) hmax Lm sb).
  split.
  { unfold sok_preP, h4, h8. cbn [h_mem h_A h_L].
    split; [exact RO7|]. split; [exact Hfro|].
    unfold hide in PLC. destruct PLC as (P1 & P2 & P3 & P4 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
    split; [exact P1|]. split; [exact Pc1|]. split; [exact P2|]. split; [exact Pf1|]. split; [exact P3|]. split; [exact Pi1|].
    split; [exact P4|]. split; [exact Pl1|]. split; [exact Q1|]. split; [clear - Q2; lia|]. split; [exact Q3|].
    split; [clear - Q4; lia|]. split; [exact Q5|]. split; [clear - Q6; lia|]. clear P1 P2 P3 P4 Q1 Q2 Q3 Q4 Q5 Q6.
    split; [exact F12|]. split; [exact F16|]. split; [exact Fw|]. split; [exact Fh|]. split; [exact Fwh|].
    split; [exact Fcw|]. split; [exact Fch|]. split; [exact F136|]. split; [exact F408|]. split; [exact F536|].
    split; [exact F720|]. split; [exact Fmx|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hsz|].
    split; [exact Fi|]. split; [exact F64|]. split; [exact F128|]. split; [exact F784|]. split; [exact F856|].
    split; [exists sdp; split; [lia | exact F776]|]. split; [exact Fl|]. split; [exact F56|].
    split; [exists FMT, v1, v2, v3, v4, v5, v6, pts, dur, pfl; exact FV|].
    split; [split; [exact FDX|]; split; [exact Fpt|]; split; [exact Ffl|]; split; [lia | lia]|].
    split; [exact Bf|]. exact (blk_win L A c 880 (c + 12) (c + 144) Bc ltac:(lia) ltac:(lia)). }
  split.
  { unfold fgb2_clsP, h4, h8. cbn [h_mem h_A h_L].
    split; [exact F24|]. split; [exact Hap|]. split; [exact Hmap|]. split; [lia|]. split; [lia|].
    split; [exact Hbud|]. split; [exact Hwh|]. split; [exact Ijt|].
    split; [exact Hres|]. split; [exact Hr1|]. split; [exact Hr2|]. split; [exact Hr3|].
    split.
    { unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2.consts. split; [|split].
      - apply (ro_word8 (HS L A m md)); [exact Imaxa | vm_compute; reflexivity].
      - exact Hrepl.
      - apply (ro_word8 (HS L A m md)); [exact Ifreep | vm_compute; reflexivity]. }
    exact (blk_win L A c 880 (c + 12) (c + 880) Bc ltac:(lia) ltac:(lia)). }
  split; [exact Hr72|].
  split; [apply (ro_word8 (HS L A m md)); [exact Imaxa | vm_compute; reflexivity]|].
  split; [exact Hrepl|].
  apply (ro_word8 (HS L A m md)); [exact Irsgot | vm_compute; reflexivity].
Qed.
Lemma blk_ok411 : forall h c f w ht, GBpre_okP h (c, f) ->
  h4 h (c + 112) w -> h4 h (c + 116) ht -> 0 <= w < 2 ^ 32 -> 0 <= ht < 2 ^ 32 -> blk_atH h f 424 /\ blk_atH h (c + 140) 4.
Proof.
intros h c f w ht H Hw Hh Rw Rh. unfold GBpre_okP in H.
destruct H as (w' & ht' & maxp & avci & lpp & pt & fl & alloc & maxa & b0 & Hs & _).
unfold sok_preP in Hs.
repeat match type of Hs with _ /\ (_ /\ _) => destruct Hs as [_ Hs] end.
destruct Hs as ((pF & nF & HinF & HF1 & HF2) & (pc & sc & Hpc & Hpc1 & Hpc2)).
split; [exists pF, nF | exists pc, sc]; repeat split; (assumption || lia).
Qed.
End m.
(* ---- CDecPreCK.v body (CLJR installed text, substituted by scripts/liftP.py) ---- *)
(* CDecPreCK (runs/cljr-ck, 2026-11-24): CDecPreC over DEC_CANON: cdec_pre_411K : IMG7_ADAPTER (K) -> CDEC_PREK at the 411 class *)
(* ================= CDecPreC: CDEC_PRE at ff_get_buffer's 411 class precondition =================
   GBpre_j411e at av_log_pre (both av_log parameter sets), check_size2's negative precondition csn_pre and
   frame_unref's fu_pre_n (Targa's instance, Dec6PartsG.GBpre_jg) is CDecGb.GBJC with the ENOMEM class GBpre_em3_411 and
   the success class GBpre_okP (CDecGbE / CDecGbO); the only premise is the image-byte adapter IMG7_ADAPTER. *)
Theorem gbc_adapter_P : IMG7_ADAPTER -> GBC_ADAPTER.
Proof.
intros HI7 E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk Hc Hrc HR Hlen.
exact (gbc_jg GBS _ _ (gb_class_em411 HI7) (gb_class_ok411 HI7)
  E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk Hc Hrc HR Hlen).
Qed.

(* ================= THE GENERIC PRECONDITION ADAPTER (revision 3: PRER over cpreF3) ================= *)
Theorem canon_preP3 : CANON_PREP.
Proof. exact (CDEC_PRE_of (gbc_adapter_P img7_adapter)). Qed.
End genP.
(* the revision-1 adapter, exact revision-1 type (PRER over cpreF), derived from canon_preP3 *)
Section genP1. Context {rc : RunCeil}.
Variables (PC STKd PAD DESC GBS : Z) (IMG : list (Z * Z)) (DIMS : facts -> sv -> sv -> bool).
Variable Sd : scontract Args8.
Hypothesis HSTK : sc_stk Sd = STKd.
Hypothesis STKR : 0 <= STKd.
Hypothesis PADR : 0 <= PAD < 2 ^ 31.
Hypothesis ARGS : sc_a Sd = (fun a : Args8 => let '(c, f, g, p, _, _, _, _) := a in [c; f; g; p]).
Hypothesis FPR : forall h a x, sc_fp Sd h a x ->
  let '(c, f, g, p, sz, _, _, d) := a in y216_cells c g p x \/ y216_fcells f x \/ d <= x < d + sz + PAD \/ GBfp_e2 (c, f) x.
Hypothesis PRER : forall h a, cpreF PAD GBS h a -> sc_pre Sd h a.
Hypothesis NOEXIT : forall h a h' x, ~ sc_exit Sd h a h' x.
Hypothesis IMGV : IMG = [(PIXDESC, 112); (AL_JT, 4)].
Hypothesis DIMSV : forall E G w h, facts_ok E G -> DIMS G w h = true -> dims_g (U E w) (U E h).
Theorem canon_preP : CANON_PREP PC STKd PAD DESC IMG DIMS Sd.
Proof.
exact (canon_preP3 PC STKd PAD DESC GBS IMG DIMS Sd HSTK STKR PADR ARGS FPR
  (fun h a H => PRER h a (cpreF3_cpreF PAD GBS h a H)) NOEXIT IMGV DIMSV).
Qed.
End genP1.
End NativeWorldImage.
