(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from DrvJ2Sound.v (the ANULL run dir's tmp/t) for VNULL's kit, in VNULL's namespace. *)
(* CanonWX: PROVED: pre_okR_widen, canon_soundX, canon_soundX_Gp, canon_preX3, canon_closedX3, canon_closedX3_Gp, canon_preX (derived), canon_closedX, canon_closedX_Gp, dinv_frame, dinv_frame_live.
   Content: the decoder-check widening (G-inv): table-level soundness of
   DEC_CANONX / DEC_CANONX_Gp from canon_sound(_Gp)'s hypotheses with CANON_PRE replaced by its widened form, and at the
   decoder-fact level with PRER / FPR replaced by PRERX (cpreF /\ Dinv -> sc_pre) / FPRX (sc_fp inside the canonical
   footprint or Dfp) plus XCHK (a passing check yields Dinv, Dfp below the ceiling and off errno); re-establishment of a
   read-only (and live) Dinv across every canonical outcome.  Revision 3: canon_preX3 / canon_closedX3(_Gp) over cpreF3 with Dinv / Dfp on the
   four linked fields (lnk4 a = (c, f, g, p)); the revision-1 canon_preX is derived from canon_preX3.
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/CanonWX.v (logical NativeWorld.Exp.Canon.CanonWX); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).  The decoder-local inputs it imports
   (NativeWorld.Exp.Canon.Params: FMT, CODEC, WAK, STEP, CS, VS, PIXDESC, AL_JT, pf) are written per decoder.
   Generated from runs/canon-template3/src/gen/CanonWX.v by runs/canon-template3/scripts/mk_templates.py
   (history: runs/canon-adapters{,2,3}, runs/canon-template{,2,3}, runs/canon-widen).
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 against the
   R210 image with CLJR's get_buffer chain renamed onto it.  No Admitted / Axiom; assumptions of the end theorems:
   Rocq primitives, Classical_Prop.classic, FunctionalExtensionality.functional_extensionality_dep.
   Revision 3 (runs/sets-rev3, B068): this module changed; source runs/sets-rev3/canon/src/gen/CanonWX.v from the recorded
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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import GbSpec3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.Dec4Room.
From Stdlib Require Import Classical_Prop.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import RuleQ FailP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.
Import Canon.CanonV.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import OkHelpP OkAdP ChkP GuardP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWG OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.GuardP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonGp OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonX.
From Stdlib Require Import FunctionalExtensionality.
(* =====================================================================================================================
   CanonWX (runs/canon-widen design, rebased onto the corrected template in runs/canon-template3): the optional
   decoder-chosen check (G-inv) over the canonical tables, unguarded AND guarded.

   Design: the soundness statement mruleL_okGQ fixes the driver invariant InvL and the table reads memory only
   through its checks, so a decoder invariant Dinv (footprint Dfp) can reach the decoder's precondition only through
   a CHECK over the walker's symbolic call state.  G-inv is therefore
     (1) an optional executable check x (DecCanonX.DEC_CANONX p X / DEC_CANONX_Gp p X; X = None IS the narrow
         table by conversion, so every narrow instance is unchanged);
     (2) the decoder fact XCHK: at an InvL state whose check x passes, Dinv holds of the call heap and arguments,
         and Dfp lies below the allocator ceiling and off errno;
     (3) the widened reverse facts PRERX (cpreF /\ Dinv -> decoder pre) and FPRX (decoder footprint inside the
         canonical one \/ Dfp), turned into the table's precondition obligation ONCE, generically (pre_okR_widen,
         canon_preX): PreP's canon_preP is applied unchanged to the canonical contract Scan;
     (4) re-establishment needs no adapter premise: for a read-only Dinv it follows from the canonical outcome
         vocabulary (dinv_frame; dinv_frame_live when Dinv also states liveness of its footprint), and on a walk it is
         the check re-run at the next call.
   Composition with the guard (canon_soundX_Gp): every guarded arm's check is the unguarded arm's check plus the
   record's dims check (CanonGp.arm_guardAp), and x is conjoined outside both; all three checks are pure functions of
   the same call state, and the guard's two conditions are post-state facts that no check reads.  Hence no ordering
   constraint: the widened guarded precondition obligation follows from the widened unguarded one arm by arm.
   ===================================================================================================================== *)
Section g. Context {rc : RunCeil}.
Local Notation API := (TAPI rc) (only parsing).
Local Notation Q4 := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.Dec4Room.Q4 (only parsing).
Local Notation xchk := Canon.DecCanonX.xchk (only parsing).
Local Notation DEC_CANONX := Canon.DecCanonX.DEC_CANONX (only parsing).
Local Notation DEC_CANONX_Gp := Canon.DecCanonX.DEC_CANONX_Gp (only parsing).

(* X = None: the narrow tables, by conversion *)
Lemma dec_canonx_none : forall p, DEC_CANONX p None = Canon.DecCanon.DEC_CANON p.
Proof. reflexivity. Qed.
Lemma dec_canonx_Gp_none : forall p, DEC_CANONX_Gp p None = Canon.DecCanonGp.DEC_CANON_Gp p.
Proof. reflexivity. Qed.

(* ---------------- (3) the generic pre widening: pre_okR is monotone in the contract, given a check for the rest ------ *)
Section w.
Variables (S0 Sd : scontract Args8) (PC : Z) (G : glink Args8) (g : nat) (Rs : list srule2).
Hypothesis HNE : Rs <> [].
Variable x : xchk.
Variables (Dinv : hstate -> Args8 -> Prop) (Dfp : hstate -> Args8 -> Z -> Prop).
Hypothesis HPC : pre_okR API Args8 S0 PC G Q4 g Rs.
Hypothesis HSTK : sc_stk Sd = sc_stk S0.
Hypothesis ARGS : sc_a Sd = sc_a S0.
Hypothesis NOEXIT : forall h a h' y, ~ sc_exit Sd h a h' y.
Hypothesis FPRX : forall h a y, sc_fp Sd h a y -> sc_fp S0 h a y \/ Dfp h a y.
Hypothesis PRERX : forall h a, sc_pre S0 h a -> Dinv h a -> sc_pre Sd h a.
Hypothesis XCHK : forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k a,
  InvL API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k -> x ss gs k = true ->
  G E ss ms md L A gs k a ->
  Dinv (HS L A (ms_mem ms) md) a /\
  (forall y, Dfp (HS L A (ms_mem ms) md) a y -> y < alloc_ceiling /\ ~ (errno_addr B <= y < errno_addr B + 4)).
Theorem pre_okR_widen : pre_okR API Args8 Sd PC G Q4 g (map (Canon.DecCanon.wchk2 x) Rs).
Proof.
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk Hc Hrc HR Hlen.
assert (Hc0 : Forall (fun R => r2_check R ss gs ra k = true /\ req_ok (r2_req R ss) N) Rs).
{ rewrite Forall_map in Hc. revert Hc. apply Forall_impl. intros R [H1 H2].
  cbn [Canon.DecCanon.wchk2 r2_check r2_req] in H1, H2. apply andb_prop in H1 as [H1 _]. exact (conj H1 H2). }
assert (Hx : x ss gs k = true).
{ destruct Rs as [|R0 Rs']; [contradiction|]. cbn [map] in Hc. destruct (Forall_inv Hc) as [H1 _]. cbn [Canon.DecCanon.wchk2 r2_check] in H1.
  apply andb_prop in H1 as [_ H1]. exact H1. }
destruct (HPC E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk Hc0 Hrc HR Hlen)
  as (Hcfg & Hra & a & HG & Hfpre & _).
split; [exact Hcfg|]. split; [exact Hra|]. exists a. split; [exact HG|].
destruct (XCHK E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k a HI Hx HG) as (HD & HDfp).
split; [|intros h' y; apply NOEXIT].
destruct Hfpre as (Habi & Hfp & Hpre).
cbn [to_fc fc_pre hs cstate s_L s_A s_mem s_md s_regs] in Habi, Hfp, Hpre |- *.
split; [|split].
- rewrite HSTK, ARGS. exact Habi.
- intros y Hy. rewrite HSTK. apply FPRX in Hy as [Hy|Hy]; [exact (Hfp y Hy)|].
  destruct (HDfp y Hy) as (Hy1 & Hy2). intros Hs. unfold scratch_k in Hs.
  destruct Habi as (_ & _ & Hcp). unfold call_pre_k in Hcp. destruct Hcp as (_ & _ & _ & _ & _ & Hsp & _).
  change (spZ (s_regs (cstate ms md L A))) with (spZ (ms_regs ms)) in Hsp.
  destruct Hs as [Hs|Hs]; [lia | exact (Hy2 Hs)].
- exact (PRERX _ _ Hpre HD).
Qed.
End w.

(* the canonical contract: PreP's canonical full precondition and footprint; the canonical pre adapter applies to it
   with identity decoder facts, so pre_okR_widen at S0 := Scan turns PreP into the widened adapter *)
Definition canon_fp (PAD : Z) (h : hstate) (a : Args8) (x : Z) : Prop :=
  let '(c, f, g, p, sz, _, _, d) := a in y216_cells c g p x \/ y216_fcells f x \/ d <= x < d + sz + PAD \/ GBfp_e2 (c, f) x.
Definition Scan (STKd PAD GBS : Z) (R : hstate -> Args8 -> hstate -> Z -> Prop) : scontract Args8 :=
  SC STKd (fun a : Args8 => let '(c, f, g, p, _, _, _, _) := a in [c; f; g; p]) (canon_fp PAD) (Canon.PreP.cpreF PAD GBS) R s_noexit.
(* revision 3: the canonical contract over PreP's revision-3 precondition cpreF3 (rule 14) *)
Definition Scan3 (STKd PAD GBS : Z) (R : hstate -> Args8 -> hstate -> Z -> Prop) : scontract Args8 :=
  SC STKd (fun a : Args8 => let '(c, f, g, p, _, _, _, _) := a in [c; f; g; p]) (canon_fp PAD) (Canon.PreP.cpreF3 PAD GBS) R s_noexit.
(* revision 3, hardening (b): the four argument fields the link Gc binds (ctx, frame, got_frame, pkt) *)
Definition lnk4 (a : Args8) : Z * Z * Z * Z := let '(c, f, g, p, _, _, _, _) := a in (c, f, g, p).
Lemma Gc_lnk4 : forall E ss ms md L A gs k c f g p sz w ht d sz' w' ht' d',
  Gc E ss ms md L A gs k (c, f, g, p, sz, w, ht, d) -> Gc E ss ms md L A gs k (c, f, g, p, sz', w', ht', d').
Proof. intros until d'. exact (fun H => H). Qed.
Lemma dec_canon_ne : forall p, Canon.DecCanon.DEC_CANON p <> [].
Proof. intros p. unfold Canon.DecCanon.DEC_CANON, Canon.DecCanon.DEC_CANON_BASE. cbn [map]. discriminate. Qed.
Lemma dec_canon_Gp_ne : forall p, Canon.DecCanonGp.DEC_CANON_Gp p <> [].
Proof. intros p. unfold Canon.DecCanonGp.DEC_CANON_Gp. cbn [map]. discriminate. Qed.

(* ---------------- (1) the compositions with the optional check: unguarded and guarded ---------------- *)
Section s.
Variable D : Canon.CanonV.dec_contract.
Local Notation p := (Canon.CanonV.dc_p D) (only parsing).
Local Notation c_held := (Canon.CanonV.c_held D) (only parsing).
Local Notation c_ok := (Canon.CanonV.c_ok D) (only parsing).
Variable Sd : scontract Args8.
Hypothesis HSTK : sc_stk Sd = Canon.DecCanon.cp_stk p.
Hypothesis STK0 : 0 <= Canon.DecCanon.cp_stk p.
Definition CANON_PREX (X : option xchk) : Prop :=
  pre_okR API Args8 Sd (Canon.DecCanon.cp_pc p) Gc Q4 (Canon.DecCanon.CANON_GROW p) (DEC_CANONX p X).
Theorem canon_soundX : forall X, s_holds API Sd (Canon.DecCanon.cp_pc p) -> Canon.CanonWG.COVER D Sd -> CANON_PREX X ->
  Canon.CanonV.CANON_HELD D Sd -> Canon.CanonV.CANON_OK D Sd false -> Canon.CanonV.CANON_OK D Sd true ->
  mruleL_okGQ Q4 API (Canon.DecCanon.CANON_GROW p) (DEC_CANONX p X).
Proof.
intros [x|] SH CV Hpre AH A4 A5.
2:{ exact (Canon.CanonWG.canon_sound D Sd HSTK STK0 SH CV Hpre AH A4 A5). }
set (cs := map (fun c => (Canon.DecCanon.wchk2 x (fst c), snd c)) (Canon.CanonWG.canon_cases D)).
assert (Ecs : DEC_CANONX p (Some x) = map fst cs).
{ unfold cs, Canon.DecCanonX.DEC_CANONX. rewrite (Canon.CanonWG.canon_cases_eq D), !map_map. reflexivity. }
unfold CANON_PREX in Hpre. rewrite Ecs in Hpre |- *.
apply (mrule_of_outcomesGR API Args8 Sd (Canon.DecCanon.cp_pc p) Gc Q4 (Canon.DecCanon.CANON_GROW p) cs SH).
- unfold cs, Canon.CanonWG.canon_cases. cbn [map]. repeat constructor; intros k;
    cbn [fst Canon.DecCanon.wchk2 r2_k Canon.DecCanon.CR_clean Canon.DecCanon.CR_buf Canon.DecCanon.CR_held Canon.DecCanon.CR_ok zrule arule]; lia.
- exact Hpre.
- intros h a h' r Hp Hr. pose proof (Canon.CanonWG.canon_cov D h a h' r (CV h a h' r Hp Hr)) as E.
  apply Exists_exists in E as (c & Hc & Hcase). apply Exists_exists. exists (Canon.DecCanon.wchk2 x (fst c), snd c).
  split; [apply in_map_iff; exists c; split; [reflexivity | exact Hc] | exact Hcase].
- unfold cs, Canon.CanonWG.canon_cases. cbn [map fst snd].
  constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]];
    apply wchk2_realG; apply wchk2_realG.
  + exact (Canon.CanonWG.out_clean D Sd HSTK STK0).
  + exact (Canon.CanonWG.out_buf D Sd HSTK STK0 (-22)).
  + exact (Canon.CanonWG.out_buf D Sd HSTK STK0 (-12)).
  + exact (Canon.CanonWG.out_alloc D Sd HSTK STK0 (Canon.DecCanon.NC_hugeK p) c_held (fun _ _ => eq_refl) AH).
  + exact (Canon.CanonWG.out_alloc D Sd HSTK STK0 (Canon.DecCanon.NC_tokK p false) (c_ok false) (fun _ _ => eq_refl) A4).
  + exact (Canon.CanonWG.out_alloc D Sd HSTK STK0 (Canon.DecCanon.NC_tokK p true) (c_ok true) (fun _ _ => eq_refl) A5).
Qed.

(* the guarded widened table: its precondition obligation follows from the unguarded widened one, arm by arm *)
Lemma arm_guardApX : forall x N ss gs ra k Nq,
  r2_check (Canon.DecCanon.wchk2 x (Canon.DecCanon.wchk2 (Canon.DecCanon.cdec_chk p)
    (arule (Canon.DecCanon.cp_stk p) (Canon.DecCanon.cp_pc p) (Canon.DecCanonGp.guardAp p N)))) ss gs ra k = true /\
  req_ok (r2_req (Canon.DecCanon.wchk2 x (Canon.DecCanon.wchk2 (Canon.DecCanon.cdec_chk p)
    (arule (Canon.DecCanon.cp_stk p) (Canon.DecCanon.cp_pc p) (Canon.DecCanonGp.guardAp p N)))) ss) Nq ->
  r2_check (Canon.DecCanon.wchk2 x (Canon.DecCanon.wchk2 (Canon.DecCanon.cdec_chk p)
    (arule (Canon.DecCanon.cp_stk p) (Canon.DecCanon.cp_pc p) N))) ss gs ra k = true /\
  req_ok (r2_req (Canon.DecCanon.wchk2 x (Canon.DecCanon.wchk2 (Canon.DecCanon.cdec_chk p)
    (arule (Canon.DecCanon.cp_stk p) (Canon.DecCanon.cp_pc p) N))) ss) Nq.
Proof.
intros x N ss gs ra k Nq [H1 H2]. cbn [Canon.DecCanon.wchk2 r2_check r2_req] in H1, H2 |- *.
apply andb_prop in H1 as [H1 Hx].
destruct (Canon.CanonGp.arm_guardAp D N ss gs ra k Nq (conj H1 H2)) as [H3 H4].
cbn [Canon.DecCanon.wchk2 r2_check r2_req] in H3, H4. rewrite H3, Hx. split; [reflexivity | exact H4].
Qed.
Lemma pre_okR_XGp : forall x, CANON_PREX (Some x) ->
  pre_okR API Args8 Sd (Canon.DecCanon.cp_pc p) Gc Q4 (Canon.DecCanon.CANON_GROW p) (DEC_CANONX_Gp p (Some x)).
Proof.
intros x H E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk HF Hrc HR Hlen.
apply (H E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k ra hmax Lm sb Ub Mg N HQ HI Hk); [|exact Hrc|exact HR|exact Hlen].
unfold Canon.DecCanonX.DEC_CANONX_Gp, Canon.DecCanonGp.DEC_CANON_Gp in HF.
unfold Canon.DecCanonX.DEC_CANONX, Canon.DecCanon.DEC_CANON, Canon.DecCanon.DEC_CANON_BASE.
cbn [map] in HF |- *.
apply Forall_cons_iff in HF as [F1 HF]. apply Forall_cons_iff in HF as [F2 HF]. apply Forall_cons_iff in HF as [F3 HF].
apply Forall_cons_iff in HF as [F4 HF]. apply Forall_cons_iff in HF as [F5 HF]. apply Forall_cons_iff in HF as [F6 _].
repeat apply Forall_cons; [exact F1 | exact F2 | exact F3 | exact (arm_guardApX _ _ _ _ _ _ _ F4)
  | exact (arm_guardApX _ _ _ _ _ _ _ F5) | exact (arm_guardApX _ _ _ _ _ _ _ F6) | constructor].
Qed.

Variable PAD : Z.
Hypothesis PREV : forall h a, sc_pre Sd h a -> cpre PAD h a.
Hypothesis DIMSV : forall E G w h, facts_ok E G -> Canon.DecCanon.cp_dims p G w h = true -> dims_g (U E w) (U E h).
Lemma dims_of_dimsvX : forall E G w h, facts_ok E G -> Canon.DecCanon.cp_dims p G w h = true ->
  0 <= U E w < 2 ^ 31 /\ 0 <= U E h < 2 ^ 31.
Proof. intros E G w h HG H. destruct (dims_g_rng _ _ (DIMSV E G w h HG H)) as [Rw Rh]. lia. Qed.

(* THE TABLE-LEVEL THEOREM for the guarded widened table (X = None: CanonGp.canon_sound_Gp itself) *)
Theorem canon_soundX_Gp : forall X, s_holds API Sd (Canon.DecCanon.cp_pc p) -> Canon.CanonWG.COVER D Sd -> CANON_PREX X ->
  Canon.CanonV.CANON_HELD D Sd -> Canon.CanonV.CANON_OK D Sd false -> Canon.CanonV.CANON_OK D Sd true ->
  mruleL_okGQ Q4 API (Canon.DecCanon.CANON_GROW p) (DEC_CANONX_Gp p X).
Proof.
intros [x|] SH CV Hpre AH A4 A5.
2:{ exact (Canon.CanonGp.canon_sound_Gp D Sd PAD HSTK STK0 PREV DIMSV SH CV Hpre AH A4 A5). }
pose proof (pre_okR_XGp x Hpre) as HpreG.
set (cs := map (fun c => (Canon.DecCanon.wchk2 x (fst c), snd c)) (Canon.CanonGp.canon_cases_Gp D)).
assert (Ecs : DEC_CANONX_Gp p (Some x) = map fst cs).
{ unfold cs, Canon.DecCanonX.DEC_CANONX_Gp. rewrite (Canon.CanonGp.canon_cases_Gp_eq D), !map_map. reflexivity. }
rewrite Ecs in HpreG |- *.
apply (mrule_of_outcomesGR API Args8 Sd (Canon.DecCanon.cp_pc p) Gc Q4 (Canon.DecCanon.CANON_GROW p) cs SH).
- unfold cs, Canon.CanonGp.canon_cases_Gp. cbn [map]. repeat constructor; intros k;
    cbn [fst Canon.DecCanon.wchk2 r2_k Canon.DecCanon.CR_clean Canon.DecCanon.CR_buf zrule arule]; lia.
- exact HpreG.
- intros h a h' r Hp Hr. pose proof (Canon.CanonGp.canon_cov_Gp D h a h' r (CV h a h' r Hp Hr)) as E.
  apply Exists_exists in E as (c & Hc & Hcase). apply Exists_exists. exists (Canon.DecCanon.wchk2 x (fst c), snd c).
  split; [apply in_map_iff; exists c; split; [reflexivity | exact Hc] | exact Hcase].
- unfold cs, Canon.CanonGp.canon_cases_Gp. cbn [map fst snd].
  constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]];
    apply wchk2_realG; apply wchk2_realG.
  + exact (Canon.CanonWG.out_clean D Sd HSTK STK0).
  + exact (Canon.CanonWG.out_buf D Sd HSTK STK0 (-22)).
  + exact (Canon.CanonWG.out_buf D Sd HSTK STK0 (-12)).
  + apply (Canon.CanonWG.out_alloc D Sd HSTK STK0 (Canon.DecCanonGp.guardAp p (Canon.DecCanon.NC_hugeK p)) c_held (fun _ _ => eq_refl)).
    apply GuardP.as_ok_guardAp; [exact AH|]. eapply GuardP.guard_heldP; [exact PREV | exact dims_of_dimsvX].
  + apply (Canon.CanonWG.out_alloc D Sd HSTK STK0 (Canon.DecCanonGp.guardAp p (Canon.DecCanon.NC_tokK p false)) (c_ok false) (fun _ _ => eq_refl)).
    apply GuardP.as_ok_guardAp; [exact A4|]. eapply GuardP.guard_tokP; [exact PREV | exact dims_of_dimsvX].
  + apply (Canon.CanonWG.out_alloc D Sd HSTK STK0 (Canon.DecCanonGp.guardAp p (Canon.DecCanon.NC_tokK p true)) (c_ok true) (fun _ _ => eq_refl)).
    apply GuardP.as_ok_guardAp; [exact A5|]. eapply GuardP.guard_tokP; [exact PREV | exact dims_of_dimsvX].
Qed.
End s.

(* ---------------- revision 3: the decoder-fact level over cpreF3, with the invariant on the linked fields ----------------
   Hardening (b): Dinv / Dfp take only lnk4 a = (c, f, g, p), the fields Gc binds.  XCHK quantifies over every
   completion (sz, w, ht, d) of the linked fields, so an invariant mentioning them could only be met by a check that
   never passes; with this type that invariant cannot be stated.  PRERX3 takes cpreF3 (rule 14). *)
Section px3.
Variables (PC STKd PAD DESC GBS : Z) (IMG : list (Z * Z)) (DIMS : facts -> sv -> sv -> bool).
Local Notation pK := (Canon.DecCanon.CanonP PC STKd FMT CODEC PAD 3 IMG DESC DIMS) (only parsing).
Variable Sd : scontract Args8.
Variable x : xchk.
Variables (Dinv : hstate -> Z * Z * Z * Z -> Prop) (Dfp : hstate -> Z * Z * Z * Z -> Z -> Prop).
Hypothesis HSTK : sc_stk Sd = STKd.
Hypothesis STKR : 0 <= STKd.
Hypothesis PADR : 0 <= PAD < 2 ^ 31.
Hypothesis ARGS : sc_a Sd = (fun a : Args8 => let '(c, f, g, p, _, _, _, _) := a in [c; f; g; p]).
Hypothesis NOEXIT : forall h a h' y, ~ sc_exit Sd h a h' y.
Hypothesis IMGV : IMG = [(PIXDESC, 112); (AL_JT, 4)].
Hypothesis DIMSV : forall E G w h, facts_ok E G -> DIMS G w h = true -> dims_g (U E w) (U E h).
Hypothesis FPRX3 : forall h a y, sc_fp Sd h a y -> canon_fp PAD h a y \/ Dfp h (lnk4 a) y.
Hypothesis PRERX3 : forall h a, Canon.PreP.cpreF3 PAD GBS h a -> Dinv h (lnk4 a) -> sc_pre Sd h a.
Hypothesis XCHK3 : forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k a,
  InvL API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k -> x ss gs k = true ->
  Gc E ss ms md L A gs k a ->
  Dinv (HS L A (ms_mem ms) md) (lnk4 a) /\
  (forall y, Dfp (HS L A (ms_mem ms) md) (lnk4 a) y -> y < alloc_ceiling /\ ~ (errno_addr B <= y < errno_addr B + 4)).
Theorem canon_preX3 : pre_okR API Args8 Sd PC Gc Q4 (Canon.DecCanon.CANON_GROW pK) (DEC_CANONX pK (Some x)).
Proof.
exact (pre_okR_widen (Scan3 STKd PAD GBS (sc_ret Sd)) Sd PC Gc (Canon.DecCanon.CANON_GROW pK) (Canon.DecCanon.DEC_CANON pK)
  (dec_canon_ne pK) x (fun h a => Dinv h (lnk4 a)) (fun h a y => Dfp h (lnk4 a) y)
  (Canon.PreP.canon_preP3 PC STKd PAD DESC GBS IMG DIMS (Scan3 STKd PAD GBS (sc_ret Sd)) eq_refl STKR PADR eq_refl
     (fun h a y H => H) (fun h a H => H) (fun h a h' y H => H) IMGV DIMSV)
  HSTK ARGS NOEXIT FPRX3 PRERX3 XCHK3).
Qed.
Theorem canon_closedX3 : forall D, Canon.CanonV.dc_p D = pK ->
  s_holds API Sd PC -> Canon.CanonWG.COVER D Sd ->
  Canon.CanonV.CANON_HELD D Sd -> Canon.CanonV.CANON_OK D Sd false -> Canon.CanonV.CANON_OK D Sd true ->
  mruleL_okGQ Q4 API (Canon.DecCanon.CANON_GROW pK) (DEC_CANONX pK (Some x)).
Proof.
intros [p0 a1 a2 a3 a4 a5 a6 a7 a8] HP. cbn [Canon.CanonV.dc_p] in HP. subst p0. intros SH CV AH A4 A5.
exact (canon_soundX (Canon.CanonV.DCon pK a1 a2 a3 a4 a5 a6 a7 a8) Sd HSTK STKR (Some x) SH CV canon_preX3 AH A4 A5).
Qed.
Theorem canon_closedX3_Gp : forall D, Canon.CanonV.dc_p D = pK -> (forall h a, sc_pre Sd h a -> cpre PAD h a) ->
  s_holds API Sd PC -> Canon.CanonWG.COVER D Sd ->
  Canon.CanonV.CANON_HELD D Sd -> Canon.CanonV.CANON_OK D Sd false -> Canon.CanonV.CANON_OK D Sd true ->
  mruleL_okGQ Q4 API (Canon.DecCanon.CANON_GROW pK) (DEC_CANONX_Gp pK (Some x)).
Proof.
intros [p0 a1 a2 a3 a4 a5 a6 a7 a8] HP PREV. cbn [Canon.CanonV.dc_p] in HP. subst p0. intros SH CV AH A4 A5.
exact (canon_soundX_Gp (Canon.CanonV.DCon pK a1 a2 a3 a4 a5 a6 a7 a8) Sd HSTK STKR PAD PREV DIMSV (Some x) SH CV canon_preX3
  AH A4 A5).
Qed.
End px3.

(* ---------------- the decoder-fact level: PreP's facts with PRER / FPR replaced by PRERX / FPRX and XCHK ---------------- *)
Section px.
Variables (PC STKd PAD DESC GBS : Z) (IMG : list (Z * Z)) (DIMS : facts -> sv -> sv -> bool).
Local Notation pK := (Canon.DecCanon.CanonP PC STKd FMT CODEC PAD 3 IMG DESC DIMS) (only parsing).
Variable Sd : scontract Args8.
Variable x : xchk.
Variables (Dinv : hstate -> Args8 -> Prop) (Dfp : hstate -> Args8 -> Z -> Prop).
Hypothesis HSTK : sc_stk Sd = STKd.
Hypothesis STKR : 0 <= STKd.
Hypothesis PADR : 0 <= PAD < 2 ^ 31.
Hypothesis ARGS : sc_a Sd = (fun a : Args8 => let '(c, f, g, p, _, _, _, _) := a in [c; f; g; p]).
Hypothesis NOEXIT : forall h a h' y, ~ sc_exit Sd h a h' y.
Hypothesis IMGV : IMG = [(PIXDESC, 112); (AL_JT, 4)].
Hypothesis DIMSV : forall E G w h, facts_ok E G -> DIMS G w h = true -> dims_g (U E w) (U E h).
Hypothesis FPRX : forall h a y, sc_fp Sd h a y -> canon_fp PAD h a y \/ Dfp h a y.
Hypothesis PRERX : forall h a, Canon.PreP.cpreF PAD GBS h a -> Dinv h a -> sc_pre Sd h a.
Hypothesis XCHK : forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k a,
  InvL API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k -> x ss gs k = true ->
  Gc E ss ms md L A gs k a ->
  Dinv (HS L A (ms_mem ms) md) a /\
  (forall y, Dfp (HS L A (ms_mem ms) md) a y -> y < alloc_ceiling /\ ~ (errno_addr B <= y < errno_addr B + 4)).
(* the widened precondition adapter, exact revision-1 type (argument-form Dinv / Dfp, PRERX over cpreF), derived
   from canon_preX3: the linked-field invariant is "Dinv at every completion", the footprint "Dfp at some
   completion"; Gc reads only the linked fields (Gc_lnk4) *)
Theorem canon_preX : pre_okR API Args8 Sd PC Gc Q4 (Canon.DecCanon.CANON_GROW pK) (DEC_CANONX pK (Some x)).
Proof.
apply (canon_preX3 PC STKd PAD DESC GBS IMG DIMS Sd x
  (fun h l => let '(c, f, g, p) := l in forall sz w ht d, Dinv h (c, f, g, p, sz, w, ht, d))
  (fun h l y => let '(c, f, g, p) := l in exists sz w ht d, Dfp h (c, f, g, p, sz, w, ht, d) y)
  HSTK STKR PADR ARGS NOEXIT IMGV DIMSV).
- intros h [[[[[[[c f] g] p] sz] w] ht] d] y H. destruct (FPRX h _ y H) as [H1|H1]; [left; exact H1|].
  right. cbn [lnk4]. exists sz, w, ht, d. exact H1.
- intros h [[[[[[[c f] g] p] sz] w] ht] d] H1 H2. apply PRERX; [exact (Canon.PreP.cpreF3_cpreF PAD GBS h _ H1)|].
  exact (H2 sz w ht d).
- intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k [[[[[[[c f] g] p] sz] w] ht] d] HI Hx HG.
  cbn [lnk4]. split.
  + intros sz' w' ht' d'.
    exact (proj1 (XCHK E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k _ HI Hx (Gc_lnk4 E ss ms md L A gs k c f g p sz w ht d sz' w' ht' d' HG))).
  + intros y (sz' & w' & ht' & d' & Hy).
    exact (proj2 (XCHK E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k _ HI Hx (Gc_lnk4 E ss ms md L A gs k c f g p sz w ht d sz' w' ht' d' HG)) y Hy).
Qed.
(* closures over any decoder record D at the record pK: unguarded and guarded *)
Theorem canon_closedX : forall D, Canon.CanonV.dc_p D = pK ->
  s_holds API Sd PC -> Canon.CanonWG.COVER D Sd ->
  Canon.CanonV.CANON_HELD D Sd -> Canon.CanonV.CANON_OK D Sd false -> Canon.CanonV.CANON_OK D Sd true ->
  mruleL_okGQ Q4 API (Canon.DecCanon.CANON_GROW pK) (DEC_CANONX pK (Some x)).
Proof.
intros [p0 a1 a2 a3 a4 a5 a6 a7 a8] HP. cbn [Canon.CanonV.dc_p] in HP. subst p0. intros SH CV AH A4 A5.
exact (canon_soundX (Canon.CanonV.DCon pK a1 a2 a3 a4 a5 a6 a7 a8) Sd HSTK STKR (Some x) SH CV canon_preX AH A4 A5).
Qed.
Theorem canon_closedX_Gp : forall D, Canon.CanonV.dc_p D = pK -> (forall h a, sc_pre Sd h a -> cpre PAD h a) ->
  s_holds API Sd PC -> Canon.CanonWG.COVER D Sd ->
  Canon.CanonV.CANON_HELD D Sd -> Canon.CanonV.CANON_OK D Sd false -> Canon.CanonV.CANON_OK D Sd true ->
  mruleL_okGQ Q4 API (Canon.DecCanon.CANON_GROW pK) (DEC_CANONX_Gp pK (Some x)).
Proof.
intros [p0 a1 a2 a3 a4 a5 a6 a7 a8] HP PREV. cbn [Canon.CanonV.dc_p] in HP. subst p0. intros SH CV AH A4 A5.
exact (canon_soundX_Gp (Canon.CanonV.DCon pK a1 a2 a3 a4 a5 a6 a7 a8) Sd HSTK STKR PAD PREV DIMSV (Some x) SH CV canon_preX
  AH A4 A5).
Qed.
End px.

(* a trivially true extra check changes nothing (functional extensionality, already in the assumption list) *)
Lemma wchk2_true : forall R, Canon.DecCanon.wchk2 (fun _ _ _ => true) R = R.
Proof.
intros [pc ck st gs kk rq]. unfold Canon.DecCanon.wchk2. cbn [r2_pc r2_check r2_state r2_gs r2_k r2_req]. f_equal.
apply functional_extensionality_dep; intros ss. apply functional_extensionality_dep; intros gs0.
apply functional_extensionality_dep; intros ra. apply functional_extensionality_dep; intros k. apply andb_true_r.
Qed.
Lemma dec_canonx_true : forall p, DEC_CANONX p (Some (fun _ _ _ => true)) = Canon.DecCanon.DEC_CANON p.
Proof. intros p. unfold Canon.DecCanonX.DEC_CANONX. rewrite (map_ext _ _ wchk2_true). apply map_id. Qed.
Lemma dec_canonx_Gp_true : forall p, DEC_CANONX_Gp p (Some (fun _ _ _ => true)) = Canon.DecCanonGp.DEC_CANON_Gp p.
Proof. intros p. unfold Canon.DecCanonX.DEC_CANONX_Gp. rewrite (map_ext _ _ wchk2_true). apply map_id. Qed.

(* ---------------- (4) re-establishment for a read-only invariant: corollaries of the vocabulary ---------------- *)
Section fr.
Variable D : Canon.CanonV.dec_contract.
Variables (Dinv : hstate -> Args8 -> Prop) (Dfp : hstate -> Args8 -> Z -> Prop).
Hypothesis DLOC : forall h a y, Dinv h a -> Dfp h a y -> 0 <= y < 2 ^ 64 /\ Y216Spec.in_blk h y.
Hypothesis DDIS : forall h a y, Dinv h a -> Dfp h a y -> let '(c, f, g, _, _, _, _, _) := a in
  ~ GBfp_e2 (c, f) y /\ ~ Canon.CanonV.dc_GBfp D (c, f) y /\ ~ (g <= y < g + 4).
Lemma nl_keep : forall fp X h h' y, CallKit.hframe_nl fp X h h' -> keeps_blocks h h' -> Y216Spec.in_blk h y -> ~ fp y ->
  mbyte zsegs (h_mem h') y = mbyte zsegs (h_mem h) y.
Proof.
intros fp X h h' y (_ & _ & _ & _ & _ & Hb) Hk (bp & n & Hin & Hlo & Hhi) Hf.
replace y with (ptr_addr (h_L h) bp + (y - ptr_addr (h_L h) bp)) in Hf |- * by lia.
apply (Hb bp n); [exact Hin | exact (Hk _ Hin) | lia | exact Hf].
Qed.
(* liveness carried by the vocabulary: same layout and allocator (hsame), or kept blocks at kept addresses *)
Lemma in_blk_same : forall h h' y, h_L h' = h_L h -> h_A h' = h_A h -> Y216Spec.in_blk h y -> Y216Spec.in_blk h' y.
Proof. intros h h' y HL HA H. unfold Y216Spec.in_blk in *. rewrite HL, HA. exact H. Qed.
Lemma in_blk_nl : forall fp X h h' y, CallKit.hframe_nl fp X h h' -> keeps_blocks h h' -> Y216Spec.in_blk h y ->
  Y216Spec.in_blk h' y.
Proof.
intros fp X h h' y (_ & _ & Ha & _) Hk (bp & n & Hin & Hlo & Hhi). exists bp, n.
split; [exact (Hk _ Hin)|]. rewrite (Ha bp n Hin (Hk _ Hin)). lia.
Qed.

Section bytes.
Hypothesis DDET : forall h h' a, Dinv h a -> (forall y, Dfp h a y -> mbyte zsegs (h_mem h') y = mbyte zsegs (h_mem h) y) -> Dinv h' a.
Theorem dinv_frame : forall h a h' r, Dinv h a -> Canon.CanonWG.canon_ret D h a h' r -> Dinv h' a.
Proof.
intros h a h' r HD Hr. apply (DDET h h' a HD). intros y Hy.
destruct (DLOC h a y HD Hy) as (Hr64 & Hib). pose proof (DDIS h a y HD Hy) as Hdis.
destruct a as [[[[[[[c f] g] q] sz] w] ht] d]. destruct Hdis as (N1 & N2 & N3).
unfold Canon.CanonWG.canon_ret in Hr.
destruct Hr as [Hr|[Hr|[Hr|[Hr|[Hr|Hr]]]]].
- destruct Hr as (_ & (_ & _ & _ & Hm)). exact (proj1 (Hm y Hr64 (fun F => F))).
- destruct Hr as (_ & ((_ & _ & _ & Hm) & _) & _). exact (proj1 (Hm y Hr64 N1)).
- destruct Hr as (_ & ((_ & _ & _ & Hm) & _) & _). exact (proj1 (Hm y Hr64 N1)).
- cbn [Canon.CanonV.c_held] in Hr. destruct Hr as (_ & _ & _ & _ & _ & x & Hnl & Hk & _).
  exact (nl_keep _ _ h h' y Hnl Hk Hib N2).
- cbn [Canon.CanonV.c_ok Canon.CanonV.c_okc] in Hr.
  destruct Hr as ((_ & _ & _ & _ & _ & hg & x & Hnl & Hk & _ & Hfr & _ & (_ & _ & _ & Hm) & _) & _).
  rewrite (proj1 (Hm y Hr64 ltac:(intros [Hg|Hp]; [lia | exact (proj2 (proj2 (Hfr y Hp)) Hib)]))).
  exact (nl_keep _ _ h hg y Hnl Hk Hib N2).
- cbn [Canon.CanonV.c_ok Canon.CanonV.c_okc] in Hr.
  destruct Hr as ((_ & _ & _ & _ & _ & hg & x & Hnl & Hk & _ & Hfr & _ & (_ & _ & _ & Hm) & _) & _).
  rewrite (proj1 (Hm y Hr64 ltac:(intros [Hg|Hp]; [lia | exact (proj2 (proj2 (Hfr y Hp)) Hib)]))).
  exact (nl_keep _ _ h hg y Hnl Hk Hib N2).
Qed.
End bytes.

(* the corollary a read-only-AND-liveness invariant needs: Dinv may also depend on its footprint staying in live
   blocks (e.g. "extradata points at 12 live readable bytes"); the canonical vocabulary keeps every live block live *)
Section live.
Hypothesis DDETL : forall h h' a, Dinv h a ->
  (forall y, Dfp h a y -> mbyte zsegs (h_mem h') y = mbyte zsegs (h_mem h) y /\ Y216Spec.in_blk h' y) -> Dinv h' a.
Theorem dinv_frame_live : forall h a h' r, Dinv h a -> Canon.CanonWG.canon_ret D h a h' r -> Dinv h' a.
Proof.
intros h a h' r HD Hr. apply (DDETL h h' a HD). intros y Hy.
destruct (DLOC h a y HD Hy) as (Hr64 & Hib). pose proof (DDIS h a y HD Hy) as Hdis.
destruct a as [[[[[[[c f] g] q] sz] w] ht] d]. destruct Hdis as (N1 & N2 & N3).
unfold Canon.CanonWG.canon_ret in Hr.
destruct Hr as [Hr|[Hr|[Hr|[Hr|[Hr|Hr]]]]].
- destruct Hr as (_ & (HL & HA & _ & Hm)). exact (conj (proj1 (Hm y Hr64 (fun F => F))) (in_blk_same h h' y HL HA Hib)).
- destruct Hr as (_ & ((HL & HA & _ & Hm) & _) & _). exact (conj (proj1 (Hm y Hr64 N1)) (in_blk_same h h' y HL HA Hib)).
- destruct Hr as (_ & ((HL & HA & _ & Hm) & _) & _). exact (conj (proj1 (Hm y Hr64 N1)) (in_blk_same h h' y HL HA Hib)).
- cbn [Canon.CanonV.c_held] in Hr. destruct Hr as (_ & _ & _ & _ & _ & x & Hnl & Hk & _).
  exact (conj (nl_keep _ _ h h' y Hnl Hk Hib N2) (in_blk_nl _ _ h h' y Hnl Hk Hib)).
- cbn [Canon.CanonV.c_ok Canon.CanonV.c_okc] in Hr.
  destruct Hr as ((_ & _ & _ & _ & _ & hg & x & Hnl & Hk & _ & Hfr & _ & (HL & HA & _ & Hm) & _) & _).
  split; [|exact (in_blk_same hg h' y HL HA (in_blk_nl _ _ h hg y Hnl Hk Hib))].
  rewrite (proj1 (Hm y Hr64 ltac:(intros [Hg|Hp]; [lia | exact (proj2 (proj2 (Hfr y Hp)) Hib)]))).
  exact (nl_keep _ _ h hg y Hnl Hk Hib N2).
- cbn [Canon.CanonV.c_ok Canon.CanonV.c_okc] in Hr.
  destruct Hr as ((_ & _ & _ & _ & _ & hg & x & Hnl & Hk & _ & Hfr & _ & (HL & HA & _ & Hm) & _) & _).
  split; [|exact (in_blk_same hg h' y HL HA (in_blk_nl _ _ h hg y Hnl Hk Hib))].
  rewrite (proj1 (Hm y Hr64 ltac:(intros [Hg|Hp]; [lia | exact (proj2 (proj2 (Hfr y Hp)) Hib)]))).
  exact (nl_keep _ _ h hg y Hnl Hk Hib N2).
Qed.
End live.
End fr.
End g.
End NativeWorldImage.
