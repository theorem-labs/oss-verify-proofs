(* SPDX-License-Identifier: MIT *)
(* DrvU: the shared certificate driver, its interface and its soundness.
   RENDERED for binary ZERO12V_DEC_fuzzer from proof-kit/theories/FFmpeg/Composition/CertDriver/DrvU.v.in by
   tools/proof-kit/stage_driver.py.  Edit the template, not a rendered copy; the only substitution is the binary
   library path (each root carries its own copy of that library, so the driver is one source, compiled per root).
   Origin: the shared-driver experiment (reports/2026-11-20_shared_driver/EXPERIMENT.md), whose DrvU was the Targa
   root's DrvJCP.v with the run wrapper made a parameter; here the call check is a parameter as well.

   The driver (section d) has three parameters:
     (1) runc : (sstate -> bool) -> list (nat * sv) -> sstate -> option (sstate * run_status), how a code segment is
         run.  Targa: DrvJ2Defs.runJ runf (config view of the payload tail); QOI: fun stop _ ss => QoiDrvS.runS runf
         stop ss (no view).
     (2) gchk : the goto check.  Literal DrvJCX.goto_chkX d, or the renamed GhostRen.goto_chkR d (held frames).
     (3) cchk : the call check.  call_chk rules N Mg (DrvJCDefs) for a rule table; the one place where resources are
         checked at a call (the only Nat.leb (length gs) Mg).
   Reserved, NOT implemented: what is tracked as owned.  Today a ghost block list gs : list (nat * sv), threaded as
   the last argument and stored in targets (targetU) and joins (CCJoin _ _ gsJ).  MJPEG's object list
   (reports/2026-11-20_mjpeg_owned_objects/DESIGN.md sections 2-3) would be an extra argument os beside gs, taken by
   cchk, the leaf check and gchk.  That changes the arity of driveU_ok and of targetU, so an instance at "no objects"
   relates to this driver by an induction (as DrvJCR.driveJCX_imp_P), not by conversion.

   The interface (section m): run_spec runc (hypothesis RUNOK), GhostRen.goto_spec gchk (GOTOK), call_spec grow cchk
   (quantified in driveUGQ_sound).  The soundness driveUGQ_sound is DrvJCP.driveJCGQP_sound's proof with the run
   wrapper and the call check abstracted by those specifications; call_chk_spec discharges call_spec for
   call_chk rules N Mg from the table hypothesis RULESG, and driveUGQ_sound_rules is DrvJCP.driveJCGQP_sound's
   statement for any runc / gchk meeting their specifications.
   The loop head is bound-free at every depth (no meas_bndU) and loops nest (no headfreeC guard); the growth side
   condition (certBCG_live grow) stays outside the driver.  The field mb of CCLoop m mb body is not read. *)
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

From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvJCDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require SmallMapBudget.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvJCSound DrvJCGDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvJCGSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvJCGSoundQ DrvJCHead DrvJCX DrvJCXT GhostRen.
(* driveUP_ok : DrvJCDefs.driveJC_ok's text ('&&' form) with  runc  for the run wrapper,  cchk  for call_chk rules N Mg,
               gchk  for goto_chkW d, and without the conjunct  meas_bndU (ss_facts ss0) m mb  in the CCLoop case.
   driveU_ok  : DrvJCX.driveJCX_ok's text ('if' form) with the same three parameters.  This is the executable driver.
   driveU_eq  : driveU_ok ts c ss0 k gs = driveUP_ok ts c ss0 k gs            (all certificates)
   A result driveU_ok ... = true is a verdict for EVERY certificate shape (CCLoop at any depth, under joins, calls and
   scans): driveUGQ_sound has no shape premise. *)
Section d. Context {fx : FPState}.
Variable runf : nat -> (sstate -> bool) -> sstate -> sstate * run_status.
(* parameter (1): how a code segment is run *)
Variable runc : (sstate -> bool) -> list (nat * sv) -> sstate -> option (sstate * run_status).
Variable leaf_chk : nat -> list (nat * sv) -> sstate -> bool.
Variable thr thrc : Z.
Variable N : Z.
Variable xs : list Z.
Variable d : nat.
(* parameter (3): the call check.  Given the rule index i and growth g written in the certificate, the state s1
   at the call, the atom counter k and the ghost blocks gs, it returns the outcomes (state, counter, ghost
   blocks) to continue from, or None to refuse.  Rules instance: call_chk rules N Mg. *)
Variable cchk : nat -> nat -> sstate -> nat -> list (nat * sv) -> option (list (sstate * nat * list (nat * sv))).
(* parameter (2): the goto check *)
Variable gchk : list targetU -> nat -> ren -> sstate -> nat -> list (nat * sv) -> bool.
(* reserved (see the header): an owned-object list os threaded beside gs. *)

Fixpoint driveUP_ok (ts : list targetU) (c : certC) (ss0 : sstate) (k : nat) (gs : list (nat * sv)) : bool :=
match c with
| CCJoin J kJ gsJ sub rest =>
  fz_lt (tfzU ts) kJ && driveUP_ok ts rest J kJ gsJ && driveUP_ok (TJU J kJ gsJ :: ts) sub ss0 k gs
| CCLoop m mb body =>
  let ss := coalesce_ss ss0 in
  let '(s1, st) := runf 1 (fun _ => false) ss in
  Nat.ltb 0 d && fz_lt (meas_atoms m) k &&
  wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
  match st with
  | RS_running => driveUP_ok (TLU ss0 k gs m :: ts) body s1 k gs
  | _ => false
  end
| _ =>
let ss := coalesce_ss ss0 in
match runc (stopV thr thrc xs ts) gs ss with
| None => false
| Some (s1, st) =>
let gb1 := gbL (ss_facts s1) gs in
wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) &&
forallb (fun p => sv_atoms_lt k (snd p)) gs && Nat.ltb A_PN k &&
match st, c with
| RS_stopped (SR_branch bc a b), CCBranch t f =>
  driveUP_ok ts t (add_cond s1 (mkAC bc a b)) k gs && driveUP_ok ts f (add_cond s1 (mkAC (neg_bc bc) a b)) k gs
| RS_running, CCLeaf => leaf_chk k gs s1
| RS_running, CCPm cs =>
  match pmV_hints N s1 k with
  | Some (pi, v, hi) => pm6_check N s1 pi v hi k gb1 &&
    driveUP_ok ts cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, v) :: gs)
  | None => false
  end
| RS_running, CCFree c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb1 && driveUP_ok ts c' (free_state s1 fi k) (k + KSTEP) (drop_gs (fi_kb fi) gs)
  | None => false
  end
| RS_running, CCFreeNull c' => fnull_check s1 && driveUP_ok ts c' (fnull_state s1) k gs
| RS_running, CCReallocNull cs =>
  match rnV_hints N s1 k with
  | Some (ri, v, hi) => rn6_check N s1 ri hi k gb1 &&
    driveUP_ok ts cs (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, v) :: gs)
  | None => false
  end
| RS_running, CCMemset c' =>
  match msV_hints N s1 gs with
  | Some m => let mi := ms6_mi s1 gs m in msV_check s1 gs m k &&
    driveUP_ok ts c' (wpost s1 (m_ra m) k memset_clob gb1 (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) (k + KSTEP) gs
  | None => false
  end
| RS_running, CCMemcpy c' =>
  match mcP_hints N s1 gs with
  | Some m => let ci := mc6_ci s1 m in mcP_check s1 gs m k &&
    driveUP_ok ts c' (wpost s1 (c_ra m) k memcpy_clob gb1 (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) (k + KSTEP) gs
  | None => false
  end
| RS_running, CCSplit0 z nz =>
  driveUP_ok ts z (a2_zero s1 BC_EQ) k gs && driveUP_ok ts nz (a2_zero s1 BC_NE) k gs
| RS_running, CCMemcpy0 c' =>
  match lit_of (sr_get (ss_regs s1) 1) with
  | Some ra => memcpy0_check s1 ra k && is_zero_rng (rng6 (ss_facts s1) (sr_get (ss_regs s1) 12)) &&
    regs_atoms_lt k (ss_fregs s1) && driveUP_ok ts c' (mc0_state s1 ra k) (k + KSTEP) gs
  | None => false
  end
| RS_running, CCGoto i s => gchk ts i s s1 k gs && pl_fixed s
| RS_running, CCScan sc cs =>
  match scan_preP sc s1 k gb1 with
  | Some EX => all2 (fun c' L => let L' := scan_exitP L in
                                 exit_ok s1 L' && driveUP_ok ts c' (exit_stateU L') (Nat.max k (fresh L')) gs) cs EX
  | None => false
  end
| RS_running, CCCall i g cs =>
  match cchk i g s1 k gs with
  | Some outs => all2 (fun c' o => let '(s2, k2, gs2) := o in driveUP_ok ts c' s2 k2 gs2) cs outs
  | None => false
  end
| _, _ => false
end
end
end.

Fixpoint driveU_ok (ts : list targetU) (c : certC) (ss0 : sstate) (k : nat) (gs : list (nat * sv)) : bool :=
match c with
| CCJoin J kJ gsJ sub rest =>
  if fz_lt (tfzU ts) kJ then if driveU_ok ts rest J kJ gsJ then driveU_ok (TJU J kJ gsJ :: ts) sub ss0 k gs
  else false else false
| CCLoop m mb body =>
  let ss := coalesce_ss ss0 in
  let '(s1, st) := runf 1 (fun _ => false) ss in
  if Nat.ltb 0 d then if fz_lt (meas_atoms m) k then
  if wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) then if anch_eqb (ss_facts ss) (ss_facts s1) then
  match st with
  | RS_running => driveU_ok (TLU ss0 k gs m :: ts) body s1 k gs
  | _ => false
  end
  else false else false else false else false
| _ =>
let ss := coalesce_ss ss0 in
match runc (stopV thr thrc xs ts) gs ss with
| None => false
| Some (s1, st) =>
let gb1 := gbL (ss_facts s1) gs in
if wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) then
if forallb (fun p => sv_atoms_lt k (snd p)) gs then if Nat.ltb A_PN k then
match st, c with
| RS_stopped (SR_branch bc a b), CCBranch t f =>
  if driveU_ok ts t (add_cond s1 (mkAC bc a b)) k gs then driveU_ok ts f (add_cond s1 (mkAC (neg_bc bc) a b)) k gs
  else false
| RS_running, CCLeaf => leaf_chk k gs s1
| RS_running, CCPm cs =>
  match pmV_hints N s1 k with
  | Some (pi, v, hi) => if pm6_check N s1 pi v hi k gb1 then
    driveU_ok ts cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, v) :: gs) else false
  | None => false
  end
| RS_running, CCFree c' =>
  match free_hints s1 k with
  | Some fi => if free_check s1 fi k gb1 then driveU_ok ts c' (free_state s1 fi k) (k + KSTEP) (drop_gs (fi_kb fi) gs)
               else false
  | None => false
  end
| RS_running, CCFreeNull c' => if fnull_check s1 then driveU_ok ts c' (fnull_state s1) k gs else false
| RS_running, CCReallocNull cs =>
  match rnV_hints N s1 k with
  | Some (ri, v, hi) => if rn6_check N s1 ri hi k gb1 then
    driveU_ok ts cs (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, v) :: gs) else false
  | None => false
  end
| RS_running, CCMemset c' =>
  match msV_hints N s1 gs with
  | Some m => let mi := ms6_mi s1 gs m in if msV_check s1 gs m k then
    driveU_ok ts c' (wpost s1 (m_ra m) k memset_clob gb1 (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) (k + KSTEP) gs
    else false
  | None => false
  end
| RS_running, CCMemcpy c' =>
  match mcP_hints N s1 gs with
  | Some m => let ci := mc6_ci s1 m in if mcP_check s1 gs m k then
    driveU_ok ts c' (wpost s1 (c_ra m) k memcpy_clob gb1 (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) (k + KSTEP) gs
    else false
  | None => false
  end
| RS_running, CCSplit0 z nz =>
  if driveU_ok ts z (a2_zero s1 BC_EQ) k gs then driveU_ok ts nz (a2_zero s1 BC_NE) k gs else false
| RS_running, CCMemcpy0 c' =>
  match lit_of (sr_get (ss_regs s1) 1) with
  | Some ra => if memcpy0_check s1 ra k then if is_zero_rng (rng6 (ss_facts s1) (sr_get (ss_regs s1) 12)) then
    if regs_atoms_lt k (ss_fregs s1) then driveU_ok ts c' (mc0_state s1 ra k) (k + KSTEP) gs
    else false else false else false
  | None => false
  end
| RS_running, CCGoto i s => if gchk ts i s s1 k gs then pl_fixed s else false
| RS_running, CCScan sc cs =>
  match scan_preP sc s1 k gb1 with
  | Some EX => all2 (fun c' L => let L' := scan_exitP L in
                                 if exit_ok s1 L' then driveU_ok ts c' (exit_stateU L') (Nat.max k (fresh L')) gs
                                 else false) cs EX
  | None => false
  end
| RS_running, CCCall i g cs =>
  match cchk i g s1 k gs with
  | Some outs => all2 (fun c' o => let '(s2, k2, gs2) := o in driveU_ok ts c' s2 k2 gs2) cs outs
  | None => false
  end
| _, _ => false
end
else false else false else false
end
end.


Local Notation DJ := driveUP_ok.
Local Notation DX := driveU_ok.
Ltac eqstepP :=
  repeat first
    [ reflexivity
    | match goal with
      | IH : forall ts ss0 k gs, DX ts ?t ss0 k gs = DJ ts ?t ss0 k gs |- context [DX ?a ?t ?b ?c ?e] =>
          rewrite (IH a b c e)
      end
    | match goal with |- context [match ?x with _ => _ end] => destruct x end ].
Theorem driveU_eq : forall c ts ss0 k gs, DX ts c ss0 k gs = DJ ts c ss0 k gs.
Proof.
induction c as [| t f IHt IHf | s IH | s IH | s IH | s IH | s IH | s IH | z nz IHz IHnz | s IH
  | J kJ gsJ sub rest IHs IHr | m mb body IH | i s | sc cs IHcs | i g cs IHcs] using certC_ind';
  intros ts ss0 k gs; cbn [driveU_ok driveUP_ok].
- eqstepP.
- eqstepP.
- eqstepP.
- eqstepP.
- eqstepP.
- eqstepP.
- eqstepP.
- eqstepP.
- eqstepP.
- eqstepP.
- eqstepP.
- eqstepP.
- eqstepP.
- eqstepP. apply all2_ext. eapply Forall_impl; [|exact IHcs]. intros c Hc L. cbn beta zeta.
  rewrite Hc. reflexivity.
- eqstepP. apply all2_ext. eapply Forall_impl; [|exact IHcs]. intros c Hc [[s2 k2] gs2]. cbn beta iota.
  apply Hc.
Qed.
End d.

Lemma all2_Forall_inU {X Y : Type} (f : X -> Y -> bool) (P : X -> Prop) (Q R : Y -> Prop) :
  forall xs ys, all2 f xs ys = true -> Forall P xs -> Forall R ys ->
  (forall x y, In x xs -> P x -> f x y = true -> R y -> Q y) -> Forall Q ys.
Proof.
induction xs as [|x t IH]; intros ys H HP HR HQ; destruct ys as [|y yt]; cbn [all2] in H; try discriminate; [constructor|].
apply andb_prop in H as [H1 H2]. inversion HP as [|? ? Hx Ht]; subst. inversion HR as [|? ? Hy Hyt]; subst.
constructor; [exact (HQ x y (or_introl eq_refl) Hx H1 Hy)|].
apply (IH yt H2 Ht Hyt). intros x' y' Hin. exact (HQ x' y' (or_intror Hin)).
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
(* the resource invariant's parameters (DrvBRes) *)
Variables (hmax Lm sb : Z) (Ub Mg : nat).
Hypothesis HLm : 2 ^ 20 <= Lm.
Hypothesis HLN : page_round (N + IB + UNIT) <= Lm.
Hypothesis Hsb : 0 <= sb.
Hypothesis Hsbh : hmax < 101 * (2 ^ (sb + 1) - 2 - sb).
Hypothesis Hhmax : Z.of_nat (64 * (S (Ub + Mg) + 48) + 130) <= hmax.
Hypothesis ROOMK : room (SmallMapBudget.bnd_small (Ub + Mg) hmax Lm sb) N.
(* the side condition of the rule table at the run's parameters *)
Variable Qr : rparamsQ.
Hypothesis HQr : Qr hmax Lm sb Ub Mg N.
Local Notation RKs A gs := (RK hmax Lm Ub A (length gs)).
(* the entry snapshot *)
Variables (E0 : env) (mem0 : word -> option byte) (md0 : Model) (L0 : layout) (A0 : astate) (gb0 : list (nat * Z)).
Variable STK : Z.
Variable T : TSet.
Variable leaf_chk : nat -> list (nat * sv) -> sstate -> bool.
Local Notation IL := (InvL API E0 mem0 md0 L0 A0 gb0 STK).
Local Notation node_runK := (node_runL API AX lin E0 mem0 md0 L0 A0 gb0 STK T).
(* ---------- the interface ---------- *)
(* parameter (1), the run interface: a segment run by runc from a state satisfying InvL (with the write check) ends in
   a state satisfying InvL for some memory, unless it stopped at an ecall.  Targa: DrvJ2Cfg.node_runJ (needs cfg_ed);
   QOI: QoiDrvSSound.node_runS. *)
Definition run_spec (runc : (sstate -> bool) -> list (nat * sv) -> sstate -> option (sstate * run_status)) : Prop :=
  forall stop E ss ms md L A gs k s1 st,
  IL E ss ms md L A (gbx E gs) k -> wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) = true ->
  runc stop gs ss = Some (s1, st) -> st <> RS_ecall ->
  (forall ms1, IL E s1 ms1 md L A (gbx E gs) k -> realizes zsegs (mkCfg ms1 md) T) -> realizes zsegs (mkCfg ms md) T.
(* parameter (2), the goto check: GhostRen.goto_spec (unchanged). *)
(* parameter (3), the call check: at a call state s1 satisfying InvL whose ghost blocks fit the live bound
   (the CCCall clause of certBCG_live grow), every outcome returned has a counter >= k and at most g new ghost
   blocks, and the call state is realized once every outcome's continuation is (for every environment agreeing
   below k, with InvL and RK at the outcome).  Rules instance: call_chk_spec below. *)
Definition call_spec (grow : list nat)
    (cchk : nat -> nat -> sstate -> nat -> list (nat * sv) -> option (list (sstate * nat * list (nat * sv)))) : Prop :=
  forall i g s1 k gs outs E ms md L A,
  cchk i g s1 k gs = Some outs ->
  IL E s1 ms md L A (gbx E gs) k -> (A_PN < k)%nat -> RKs A gs ->
  (length gs + Nat.max g (nth i grow 0%nat) <= Mg)%nat ->
  Forall (fun o : sstate * nat * list (nat * sv) =>
            (k <= snd (fst o))%nat /\ (length (snd o) <= length gs + g)%nat) outs /\
  (Forall (fun o : sstate * nat * list (nat * sv) => forall E' ms' md' L' A', env_agree k E E' ->
             IL E' (fst (fst o)) ms' md' L' A' (gbx E' (snd o)) (snd (fst o)) -> RKs A' (snd o) ->
             realizes zsegs (mkCfg ms' md') T) outs ->
   realizes zsegs (mkCfg ms md) T).

Variable runc : (sstate -> bool) -> list (nat * sv) -> sstate -> option (sstate * run_status).
Hypothesis RUNOK : run_spec runc.
Local Notation node_runJK := RUNOK.
Local Notation InvLcoalK := (InvL_coal API E0 mem0 md0 L0 A0 gb0 STK).
Local Notation scan_stepK := (scan_stepL API AX).
Hypothesis LEAFK : forall k gs ss E ms md L A, leaf_chk k gs ss = true -> IL E ss ms md L A (gbx E gs) k ->
  RKs A gs -> realizes zsegs (mkCfg ms md) T.

Variable grow : list nat.
Variable gchk : list targetU -> nat -> ren -> sstate -> nat -> list (nat * sv) -> bool.
Hypothesis GOTOK : goto_spec API d hmax Lm Ub E0 mem0 md0 L0 A0 gb0 STK T gchk.
Local Notation tcompK := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Sound.tcompK API d hmax Lm Ub E0 mem0 md0 L0 A0 gb0 STK T).
Local Notation tsemK := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Sound.tsemK API d hmax Lm Ub E0 mem0 md0 L0 A0 gb0 STK T).
Local Notation tsemK_agree := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Sound.tsemK_agree API d hmax Lm Ub E0 mem0 md0 L0 A0 gb0 STK T).
Local Notation tsemK_nth := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Sound.tsemK_nth API d hmax Lm Ub E0 mem0 md0 L0 A0 gb0 STK T).

(* ---------- the soundness ---------- *)
Theorem driveUGQ_sound : forall cchk, call_spec grow cchk -> forall c ts Ef ss0 k gs E ms md L A,
driveUP_ok (run_stopsU lin) runc leaf_chk thr thrc N xs d cchk gchk ts c ss0 k gs = true -> certLRC_ok c = true ->
IL E ss0 ms md L A (gbx E gs) k ->
fagree (tfzU ts) Ef E -> fz_lt (tfzU ts) k = true ->
(certBCG_live grow (length gs) c <= Mg)%nat -> RKs A gs -> tsemK ts Ef ->
realizes zsegs (mkCfg ms md) T.
Proof.
intros cchk CALLOK.
induction c as [| t f IHt IHf | cs IHs | c' IH | c' IH | cs IHr | c' IHm | c' IHc | z nz IHz IHnz | c' IH0
  | J kJ gsJ sub rest IHsub IHrest | m mb body IHb | i s | sc cs IHcs | ic gc ccs IHcall] using certC_ind';
intros ts Ef ss0 k gs E ms md L A Hd Hcl HI0 Hfa Hfl Hm HR HT.
(* the join: rest once from J (from |gsJ|), then sub with J as the innermost target *)
11:{ cbn [driveUP_ok certBCG_live certLRC_ok] in Hd, Hm, Hcl. apply andb_prop in Hd as [Hd Hs]. apply andb_prop in Hd as [Hkj Hr].
  apply andb_prop in Hcl as [Hcl Hcr]. apply andb_prop in Hcl as [HkJ Hcs]. apply Nat.leb_le in HkJ.
  apply (IHsub (TJU J kJ gsJ :: ts) Ef ss0 k gs E ms md L A Hs Hcs HI0 Hfa Hfl ltac:(lia) HR).
  split; [| exact HT]. cbn [tcompK]. split; [exact HkJ|]. intros E' ms' md' L' A' HI' Hfa' HR'.
  exact (IHrest ts Ef J kJ gsJ E' ms' md' L' A' Hr Hcr HI' Hfa' Hkj ltac:(lia) HR' HT). }
(* the loop: induction on a bound of the head's rank; the back edge needs RK at gs again, nothing multiplies *)
11:{ cbn [driveUP_ok certBCG_live certLRC_ok] in Hd, Hm, Hcl.
  revert Hd. destruct (run_stopsU lin 1 (fun _ => false) (coalesce_ss ss0)) as [s1 st] eqn:Hrun. intros Hd.
  apply andb_prop in Hd as [Hd Hb]. apply andb_prop in Hd as [Hd Han]. apply andb_prop in Hd as [Hd Hwr0].
  apply andb_prop in Hd as [Hd0 Hml]. apply Nat.ltb_lt in Hd0.
  destruct st as [| |why]; [| discriminate Hb | discriminate Hb].
  assert (Hfl' : fz_lt (tfzU (TLU ss0 k gs m :: ts)) k = true) by exact (fz_lt_app _ _ k Hml Hfl).
  assert (HkA : (KLR <= k)%nat) by (destruct HI0 as (_ & _ & _ & Hk' & _); exact Hk').
  assert (CL : forall r E1 ms1 md1 L1 A1, IL E1 ss0 ms1 md1 L1 A1 (gbx E1 gs) k -> fagree (tfzU ts) Ef E1 ->
    (rank E1 m <= r)%nat -> RKs A1 gs -> realizes zsegs (mkCfg ms1 md1) T).
  { induction r as [|r IHr]; intros E1 ms1 md1 L1 A1 HI1 Hfa1 Hr1 HR1;
    pose proof (InvLcoalK E1 ss0 ms1 md1 L1 A1 _ k HI1) as HI1c;
    pose proof (wr_checkb_mono _ _ (gbL_le E1 _ gs (Inv2_factsU API _ _ _ _ _ _ _ _ (proj1 (proj1 HI1c)))) _ _ _ Hwr0) as Hwr;
    apply (node_runK 1 (fun _ => false) E1 _ ms1 md1 L1 A1 _ k s1 RS_running HI1c Hwr Han Hrun ltac:(discriminate));
    intros ms2 HI2.
    - apply (IHb (TLU ss0 k gs m :: ts) E1 s1 k gs E1 ms2 md1 L1 A1 Hb Hcl HI2 (fagree_refl _ _) Hfl' Hm HR1).
      split; [| exact (tsemK_agree ts Ef E1 HT Hfa1)].
      cbn [tcompK]. split; [exact HkA|]. intros E' ms' md' L' A' _ _ Hrk _. lia.
    - apply (IHb (TLU ss0 k gs m :: ts) E1 s1 k gs E1 ms2 md1 L1 A1 Hb Hcl HI2 (fagree_refl _ _) Hfl' Hm HR1).
      split; [| exact (tsemK_agree ts Ef E1 HT Hfa1)].
      cbn [tcompK]. split; [exact HkA|]. intros E' ms' md' L' A' HI' Hfa' Hrk HR'.
      exact (IHr E' ms' md' L' A' HI' (fagree_trans _ _ E1 _ Hfa1 Hfa') ltac:(lia) HR'). }
  exact (CL (rank E m) E ms md L A HI0 Hfa (le_n _) HR). }
all: cbn [driveUP_ok certBCG_live certLRC_ok] in Hd, Hm, Hcl;
pose proof (InvLcoalK E ss0 ms md L A _ k HI0) as HI;
revert Hd; destruct (runc (stopV thr thrc xs ts) gs (coalesce_ss ss0)) as [[s1 st]|] eqn:Hrun; intros Hd;
[|discriminate Hd];
apply andb_prop in Hd as [Hd Hc]; apply andb_prop in Hd as [Hd Hk11]; apply andb_prop in Hd as [Hwr0 Hga];
apply Nat.ltb_lt in Hk11;
(destruct st as [| |why]; [| cbv beta iota in Hc; discriminate Hc | destruct why]); try (cbv beta iota in Hc; discriminate Hc).
- (* leaf *)
apply (node_runJK _ E _ ms md L A gs k s1 _ HI Hwr0 Hrun ltac:(discriminate)).
intros ms1 HI1. exact (LEAFK k gs s1 E ms1 md L A Hc HI1 HR).
- (* branch *)
apply andb_prop in Hc as [Ht Hf]. apply andb_prop in Hcl as [Hct Hcf'].
apply (node_runJK _ E _ ms md L A gs k s1 _ HI Hwr0 Hrun ltac:(discriminate)).
intros ms1 (((HI1 & Hid) & HP1) & HR1). pose proof HI1 as (HS1 & _).
apply (st_okF_branch zsegs E s1 ms1 _ c a b HS1); intros _ HSc.
+ apply (IHt ts Ef _ k gs E ms1 md L A Ht Hct
    (conj (conj (conj (Inv_add_cond API E s1 ms1 md L A _ k _ HI1 HSc) Hid) HP1) HR1) Hfa Hfl);
    [lia | exact HR | exact HT].
+ apply (IHf ts Ef _ k gs E ms1 md L A Hf Hcf'
    (conj (conj (conj (Inv_add_cond API E s1 ms1 md L A _ k _ HI1 HSc) Hid) HP1) HR1) Hfa Hfl);
    [lia | exact HR | exact HT].
- (* posix_memalign(n), n a term *)
destruct (pmV_hints N s1 k) as [[[pi v] hi]|] eqn:Hpi; [|discriminate Hc].
apply andb_prop in Hc as [Hpc Hs].
apply (node_runJK _ E _ ms md L A gs k s1 _ HI Hwr0 Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid) & HP1) & HRel & HSV & HKL & HCN).
pose proof (Inv2_factsU API _ _ _ _ _ _ _ _ (proj1 (proj1 HI1))) as HG.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.pmV_hints in Hpi.
destruct (rngV N (ss_facts s1) (sr_get (ss_regs s1) 12)) as [[lo hi']|] eqn:Hr; [|discriminate].
destruct (pm_hints (set_reg s1 12%bv (SLit lo)) k) as [pi'|] eqn:Hpm; [|discriminate].
injection Hpi as -> <- ->.
destruct (pm_hints_spec _ k pi Hpm) as (H12 & Hst0 & Hst2).
destruct (pm_hints_tabs _ k pi Hpm) as (_ & Ht2).
destruct (pm_hints_spec2 _ k pi Hpm) as (Hl0 & Hl1 & _ & _). unfold set_reg in Hl0. cbn [ss_mem] in Hl0.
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
destruct (RK_malloc hmax Lm sb N Ub Mg HLm HLN Hsb Hsbh Hhmax ROOMK A (length gs) n HR ltac:(lia) ltac:(lia))
  as (Hok & Hnext).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
assert (Hva : sv_atoms_lt k v = true).
{ destruct (site_check_ks_sound B _ _ _ _ _ _ _ _ _ _ Hck) as (Hck0 & _).
  destruct (site_check_k_sound B PM_STACK _ _ _ _ _ _ _ _ Hck0) as (_ & _ & _ & _ & _ & _ & _ & Hat0 & _).
  unfold ss_atoms_lt in Hat0. repeat rewrite andb_true_iff in Hat0. destruct Hat0 as (((Hrg & _) & _) & _).
  exact (sr_get_atoms k _ 12%bv Hrg). }
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFSite1.pm_site04_allf native_image_ctx) (fp_of ms1) rc B MR LAWS AX PM_ENTRY REPL (PMRA (fp_of ms1)) E s1 ms1 md L A n (pi_sp pi)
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
+ intros q A' L' ms' md' g tr HS' HSA' HMR' HW' HB' Hvm Hpath Hkeep _ Hbk Ha0 Hnz Hsplit _ FA FS FL.
  assert (Hqin : In (q, n) (user_blocks A'))
    by (destruct Hsplit as (b1 & b2 & Hb1 & _); rewrite Hb1; apply in_or_app; right; left; reflexivity).
  set (E2 := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.pm_env E k (ms_regs ms') g (ptr_addr L' q)).
  assert (HA2 : env_agree k E E2) by apply pm_env_agree.
  pose proof (PM6_SOME_ok API AX TABS E s1 ms1 md L A (gbx E gs) k pi n q A' L' ms' md' g (proj1 (proj1 (proj1 HI1))) Ht2 Hfr Hsep' ltac:(lia)
    HS' HSA' HMR' HW' HB' Hkeep Ha0 Hnz Hsplit) as HP.
  apply (Inv_shrink API _ _ _ _ (pi_n pi) _ _ _ _ _ _ _ _) in HP; [| lia | reflexivity].
  pose proof (rel_pmL API AX E0 mem0 md0 L0 A0 gb0 STK 1 E s1 (ms_mem ms1) md L A (gbx E gs) k pi n q A' L' (ms_mem ms') md'
    (ms_regs ms') g (gbx E gs) HRel HH Hck' Hl0 Hl1 Hst2 Ht2 ltac:(lia) HMR' HW' Hvm Hkeep Hbk Hsplit FA FS FL) as HRP.
  assert (Hgx : gbx E2 (((k + 17)%nat, v) :: gs) = ((k + 17)%nat, n) :: gbx E gs).
  { cbn [gbx map fst snd]. f_equal.
    - f_equal. unfold n, U. rewrite (sv_denot_agree k E E2 v HA2 Hva). reflexivity.
    - exact (gbx_agree k E E2 gs HA2 Hga). }
  assert (HPn : PayloadInv E2 L' A' (ms_mem ms') (((k + 17)%nat, n) :: gbx E gs)).
  { destruct Hsplit as (b1 & b2 & Hb1 & Hb2).
    destruct (mr_blocks B MR LAWS L' A' (ms_mem ms') md' q n 0 HMR' Hqin ltac:(lia)) as (_ & Hql & Hqh & _).
    pose proof YM05.alloc_ceiling_val as ACV.
    apply (pay_new API E E2 L A (ms_mem ms1) md (gbx E gs) L' A' (ms_mem ms') md' b1 b2 q n (k + 17)%nat HP1 HMR1 HMR' HW'
      Hb1 Hb2 Hkeep Hbk).
    - apply (proj1 HA2). unfold A_PIN, A_PN in *. lia.
    - apply (proj1 HA2). exact Hk11.
    - exact (proj2 HA2).
    - intros a s Hin. apply (proj1 HA2). exact (heap_lt E L A _ k HH a s Hin).
    - unfold E2, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.pm_env. rewrite ew_ewset_same. apply u64_id. lia.
    - lia. }
  assert (HCN' : (length (user_blocks A') <= length (user_blocks A0) + length (((k + 17)%nat, n) :: gbx E gs))%nat).
  { destruct Hsplit as (b1 & b2 & Hb1 & Hb2). rewrite Hb1. rewrite Hb2 in HCN.
    rewrite length_app in *. cbn [length] in *. lia. }
  eapply (IHs ts Ef _ _ (((k + 17)%nat, v) :: gs) E2 ms' md' L' A' Hs Hcl).
  * rewrite Hgx. split; [split; [split; [exact HP | exact (init_done_of_block A' _ HW' Hqin)] | exact HPn]|].
    split; [exact HRP|]. split; [exact (savok_agreeK E0 E E2 k HSV HA2 HKL)|]. split; [lia|]. exact HCN'.
  * exact (fagree_step _ Ef E _ k Hfa Hfl HA2).
  * apply (fz_lt_mono _ k _ Hfl). lia.
  * cbn [length]. lia.
  * exact (Hnext tr q A' (cpath04_cpath _ _ _ Hpath) HW' Hsplit).
  * exact HT.
- (* free(p) *)
destruct (free_hints s1 k) as [fi|] eqn:Hfi; [|discriminate Hc].
apply andb_prop in Hc as [Hfc0 Hc].
apply (node_runJK _ E _ ms md L A gs k s1 _ HI Hwr0 Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid) & HP1) & HRel & HSV & HKL & HCN).
pose proof (Inv2_factsU API _ _ _ _ _ _ _ _ (proj1 (proj1 HI1))) as HG.
pose proof (free_check_mono _ _ s1 fi k (gbL_le E _ gs HG) Hfc0) as Hfc.
set (gb := gbx E gs) in *.
destruct (free_hints_spec s1 k fi Hfi) as (Hfold & Hst2).
pose proof Hfc as Hfc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check in Hfc'.
apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hbs Hck].
destruct (blk_size gb (fi_kb fi)) as [n|] eqn:Hbsz; [|discriminate Hbs].
pose proof HH as HH0. destruct HH as (HH1 & HND & HDA).
destruct (HH1 (fi_kb fi) n (blk_size_In _ _ _ Hbsz)) as (_ & _ & p & Hp & Hpa).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafSite.free_sitef native_image_ctx) (fp_of ms1) rc B API AX E s1 ms1 md L A p n (fi_sp fi) DKEEP (drop_gb (fi_kb fi) gb) k (fi_l1 fi)
  (fi_rs2 fi) (fi_ra fi) T HL1 HSA1 Hck Hst2 HMR1 HW HB Hid Hp).
+ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Hfold, denot_off0, Hpa. symmetry. apply lit_of_unsigned.
+ intros kb' sz Hin. unfold drop_gb in Hin. apply filter_In in Hin as [Hin Hne]. cbn [fst] in Hne.
  apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
  destruct (HH1 kb' sz Hin) as (_ & _ & q & Hq & Hqa). exists q. split; [exact Hq|]. split; [exact Hqa|].
  intros ->. apply (HDA kb' sz (fi_kb fi) n Hin (blk_size_In _ _ _ Hbsz) Hne). rewrite <- Hqa, <- Hpa. reflexivity.
+ intros A' L' ms' md' g tr HS' HSA' HMR' HW' HB' Hvm Hpath Hsplit Hkeep _ Hbk FA FS.
  set (E2 := post_env E k (ms_regs ms') g).
  assert (HA2 : env_agree k E E2) by apply post_env_agree.
  assert (HPn : PayloadInv E2 L' A' (ms_mem ms') (drop_gb (fi_kb fi) gb)).
  { apply (pay_free API E E2 L A (ms_mem ms1) md gb L' A' (ms_mem ms') (fi_kb fi) p n HP1 HMR1 (blk_size_In _ _ _ Hbsz)
      Hp Hpa Hkeep Hbk).
    - apply (proj1 HA2). unfold A_PIN, A_PN in *. lia.
    - apply (proj1 HA2). exact Hk11.
    - exact (proj2 HA2).
    - intros a s Hin. apply (proj1 HA2). exact (heap_lt E L A _ k HH0 a s Hin). }
  pose proof (rel_freeL API E0 mem0 md0 L0 A0 gb0 STK 1 E s1 (ms_mem ms1) md L A gb k fi p n A' L' (ms_mem ms') md'
    (ms_regs ms') g HRel HH0 HMR1 Hfi Hfc Hbsz Hp Hpa Hvm Hsplit Hkeep Hbk FA FS) as HRP.
  assert (Hlen : length (drop_gs (fi_kb fi) gs) = pred (length gs)).
  { apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFSound.length_drop_gsF.
    - rewrite <- (map_fst_gbx E gs). exact HND.
    - rewrite <- (map_fst_gbx E gs). fold gb. apply (in_map fst _ (fi_kb fi, n)). exact (blk_size_In _ _ _ Hbsz). }
  assert (HCN' : (length (user_blocks A') <= length (user_blocks A0) + length (drop_gb (fi_kb fi) gb))%nat).
  { unfold gb. rewrite <- gbx_drop, length_gbx, Hlen. unfold gb in HCN. rewrite length_gbx in HCN.
    destruct Hsplit as (b1 & b2 & Hb1 & Hb2). rewrite Hb2. rewrite Hb1 in HCN.
    rewrite length_app in *. cbn [length] in *. lia. }
  eapply (IH ts Ef _ _ _ E2 ms' md' L' A' Hc Hcl).
  * rewrite gbx_drop, (gbx_agree k E _ gs HA2 Hga). fold gb. split; [split; [split|]|].
    -- exact (FREE_POST_ok API TABS E s1 ms1 md L A gb k fi p n A' L' ms' md' g (proj1 (proj1 (proj1 HI1))) Hfi Hfc Hbsz Hp Hpa HS' HSA' HMR' HW' HB' Hsplit Hkeep).
    -- exact (free_keeps_init_done (Some p) A tr tt A' Hid (cpath_yields _ _ _ Hpath)).
    -- exact HPn.
    -- split; [exact HRP|]. split; [exact (savok_agreeK E0 E E2 k HSV HA2 HKL)|]. split; [lia|]. exact HCN'.
  * exact (fagree_step _ Ef E _ k Hfa Hfl HA2).
  * apply (fz_lt_mono _ k _ Hfl). lia.
  * rewrite Hlen. exact Hm.
  * rewrite Hlen. exact (RK_free hmax Lm Ub A (length gs) p n tr tt A' HR Hp Hpath HW' Hsplit).
  * exact HT.
- (* free(NULL) *)
apply andb_prop in Hc as [Hfn Hc].
apply (node_runJK _ E _ ms md L A gs k s1 _ HI Hwr0 Hrun ltac:(discriminate)).
intros ms1 (((HI1 & Hid) & HP1) & HR1). pose proof HI1 as (HS1 & HSA1 & HMR1 & HW & HB & HH).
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
intros cc ->. apply (IH ts Ef _ k gs E _ md L A Hc Hcl); [| exact Hfa | exact Hfl | exact Hm | exact HR | exact HT].
split; [exact (conj (conj (FNULL_ok API E s1 ms1 md L A _ k ra HI1 Hfn Hra') Hid) HP1)|].
unfold fnull_state. rewrite Hra. exact HR1.
- (* realloc(NULL, n), n a term *)
destruct (rnV_hints N s1 k) as [[[ri v] hi]|] eqn:Hri; [|discriminate Hc].
apply andb_prop in Hc as [Hrc Hs].
apply (node_runJK _ E _ ms md L A gs k s1 _ HI Hwr0 Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid) & HP1) & HRel & HSV & HKL & HCN).
pose proof (Inv2_factsU API _ _ _ _ _ _ _ _ (proj1 (proj1 HI1))) as HG.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rnV_hints in Hri.
destruct (rngV N (ss_facts s1) (sr_get (ss_regs s1) 11)) as [[lo hi']|] eqn:Hr; [|discriminate].
destruct (rn_hints (set_reg s1 11%bv (SLit lo)) k) as [ri'|] eqn:Hrn; [|discriminate].
injection Hri as -> <- ->.
destruct (rn_hints_spec _ k ri Hrn) as (Hf0 & H11 & Hst2 & Ht2).
destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFSound.rn_hints_spec2 _ k ri Hrn) as (Hl1 & _ & _). unfold set_reg in Hl1. cbn [ss_mem] in Hl1.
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
destruct (RK_rnull hmax Lm sb N Ub Mg HLm HLN Hsb Hsbh Hhmax ROOMK A (length gs) n HR ltac:(lia) ltac:(lia))
  as (Hok & Hnext).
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
apply (@realloc_null_site04_bigf (fp_of ms1) rc B MR LAWS AX REA_PC eq_refl (RN (fp_of ms1)) E s1 ms1 md L A n
  (ri_sp ri) DKEEP (gbx E gs) k (ri_l1 ri) (ri_rs2 ri) (ri_ra ri) T HL1 HSA1 Hck' Hst2 HMR1 HW HB
  ltac:(intros Hf; rewrite Hid in Hf; discriminate) G10 G11 ltac:(lia)).
+ intros kb sz Hin. destruct HH as (HH1 & _). destruct (HH1 kb sz Hin) as (_ & _ & p & Hp & Ha). exists p. auto.
+ exact Hok.
+ intros q A' L' ms' md' g tr HS' HSA' HMR' HW' HB' Hvm Hpath Hkeep _ Hbk Ha0 Hnz Hsplit FA FS.
  assert (Hqin : In (q, n) (user_blocks A'))
    by (destruct Hsplit as (b1 & b2 & Hb1 & _); rewrite Hb1; apply in_or_app; right; left; reflexivity).
  set (E2 := post_env E k (ms_regs ms') g).
  assert (HA2 : env_agree k E E2) by apply post_env_agree.
  pose proof (REA6_ok API AX TABS E s1 ms1 md L A (gbx E gs) k ri n q A' L' ms' md' g (proj1 (proj1 (proj1 HI1))) Ht2 Hfr Hsep' ltac:(lia)
    HS' HSA' HMR' HW' HB' Hkeep Ha0 Hsplit) as HP.
  apply (Inv_shrink API _ _ _ _ (ri_n ri) _ _ _ _ _ _ _ _) in HP; [| lia | reflexivity].
  pose proof (rel_rnL API AX E0 mem0 md0 L0 A0 gb0 STK 1 E s1 (ms_mem ms1) md L A (gbx E gs) k ri n q A' L' (ms_mem ms') md'
    (ms_regs ms') g (gbx E gs) HRel HH Hck' Hl1 Hst2 Ht2 ltac:(lia) HMR' HW' Hvm Hkeep Hbk Ha0 Hsplit FA FS) as HRP.
  assert (Hgx : gbx E2 (((k + 4)%nat, v) :: gs) = ((k + 4)%nat, n) :: gbx E gs).
  { cbn [gbx map fst snd]. f_equal.
    - f_equal. unfold n, U. rewrite (sv_denot_agree k E E2 v HA2 Hva). reflexivity.
    - exact (gbx_agree k E E2 gs HA2 Hga). }
  assert (HPn : PayloadInv E2 L' A' (ms_mem ms') (((k + 4)%nat, n) :: gbx E gs)).
  { destruct Hsplit as (b1 & b2 & Hb1 & Hb2).
    destruct (mr_blocks B MR LAWS L' A' (ms_mem ms') md' q n 0 HMR' Hqin ltac:(lia)) as (_ & Hql & Hqh & _).
    pose proof YM05.alloc_ceiling_val as ACV.
    apply (pay_new API E E2 L A (ms_mem ms1) md (gbx E gs) L' A' (ms_mem ms') md' b1 b2 q n (k + 4)%nat HP1 HMR1 HMR' HW'
      Hb1 Hb2 Hkeep Hbk).
    - apply (proj1 HA2). unfold A_PIN, A_PN in *. lia.
    - apply (proj1 HA2). exact Hk11.
    - exact (proj2 HA2).
    - intros a s Hin. apply (proj1 HA2). exact (heap_lt E L A _ k HH a s Hin).
    - unfold E2. rewrite post_env_a0, Ha0. apply u64_id. lia.
    - lia. }
  assert (HCN' : (length (user_blocks A') <= length (user_blocks A0) + length (((k + 4)%nat, n) :: gbx E gs))%nat).
  { destruct Hsplit as (b1 & b2 & Hb1 & Hb2). rewrite Hb1. rewrite Hb2 in HCN.
    rewrite length_app in *. cbn [length] in *. lia. }
  eapply (IHr ts Ef _ _ (((k + 4)%nat, v) :: gs) E2 ms' md' L' A' Hs Hcl).
  * rewrite Hgx. split; [split; [split; [exact HP | exact (init_done_of_block A' _ HW' Hqin)] | exact HPn]|].
    split; [exact HRP|]. split; [exact (savok_agreeK E0 E E2 k HSV HA2 HKL)|]. split; [lia|]. exact HCN'.
  * exact (fagree_step _ Ef E _ k Hfa Hfl HA2).
  * apply (fz_lt_mono _ k _ Hfl). lia.
  * cbn [length]. lia.
  * exact (Hnext tr q A' (cpath04_cpath _ _ _ Hpath) HW' Hsplit).
  * exact HT.
- (* memset *)
destruct (msV_hints N s1 gs) as [mm|] eqn:Hmi; [|discriminate Hc].
apply andb_prop in Hc as [Hmc Hs].
apply (node_runJK _ E _ ms md L A gs k s1 _ HI Hwr0 Hrun ltac:(discriminate)).
intros ms1 (((HI1 & Hid) & HP1) & HRel & HSV & HKL & HCN).
apply (MSV_sitef API AX N E s1 ms1 md L A gs k mm T HI1 Hmi Hmc).
intros E' ms' HA HI' Hwf.
pose proof HI1 as (_ & _ & HMR1 & _ & _ & HH1).
pose proof (pay_wfr API E E' L A (ms_mem ms1) (ms_mem ms') md (gbx E gs) k _ _ HP1 HH1 HMR1 Hwf) as HP2.
pose proof (pay_agree E E' L A _ _ k HP2 HA Hk11 (heap_lt E L A _ k HH1)) as HP3.
pose proof (rel_wfrL API AX E0 mem0 md0 L0 A0 gb0 STK 1 E E' _ _ (ms_mem ms1) (ms_mem ms') md L A (gbx E gs) k (k + KSTEP)
  HRel HMR1 HH1 HA (Nat.le_add_r k KSTEP) Hwf) as HRP.
rewrite <- (gbx_agree k E E' gs HA Hga) in HI', HP3, HRP.
apply (IHm ts Ef _ (k + KSTEP)%nat gs E' ms' md L A Hs Hcl);
  [| exact (fagree_step _ Ef E E' k Hfa Hfl HA) | exact (fz_lt_mono _ k _ Hfl (Nat.le_add_r k KSTEP)) | exact Hm | exact HR | exact HT].
split; [exact (conj (conj HI' Hid) HP3)|]. split; [exact HRP|]. split; [exact (savok_agreeK E0 E E' k HSV HA HKL)|].
split; [lia|]. rewrite length_gbx in *. exact HCN.
- (* memcpy *)
destruct (mcP_hints N s1 gs) as [mm|] eqn:Hci; [|discriminate Hc].
apply andb_prop in Hc as [Hcc Hs].
apply (node_runJK _ E _ ms md L A gs k s1 _ HI Hwr0 Hrun ltac:(discriminate)).
intros ms1 (((HI1 & Hid) & HP1) & HRel & HSV & HKL & HCN).
apply (MCP_sitef API AX N E s1 ms1 md L A gs k mm T HI1 HP1 Hci Hcc).
intros E' ms' HA HI' Hwf.
pose proof HI1 as (_ & _ & HMR1 & _ & _ & HH1).
pose proof (pay_wfr API E E' L A (ms_mem ms1) (ms_mem ms') md (gbx E gs) k _ _ HP1 HH1 HMR1 Hwf) as HP2.
pose proof (pay_agree E E' L A _ _ k HP2 HA Hk11 (heap_lt E L A _ k HH1)) as HP3.
pose proof (rel_wfrL API AX E0 mem0 md0 L0 A0 gb0 STK 1 E E' _ _ (ms_mem ms1) (ms_mem ms') md L A (gbx E gs) k (k + KSTEP)
  HRel HMR1 HH1 HA (Nat.le_add_r k KSTEP) Hwf) as HRP.
rewrite <- (gbx_agree k E E' gs HA Hga) in HI', HP3, HRP.
apply (IHc ts Ef _ (k + KSTEP)%nat gs E' ms' md L A Hs Hcl);
  [| exact (fagree_step _ Ef E E' k Hfa Hfl HA) | exact (fz_lt_mono _ k _ Hfl (Nat.le_add_r k KSTEP)) | exact Hm | exact HR | exact HT].
split; [exact (conj (conj HI' Hid) HP3)|]. split; [exact HRP|]. split; [exact (savok_agreeK E0 E E' k HSV HA HKL)|].
split; [lia|]. rewrite length_gbx in *. exact HCN.
- (* split on a2 = 0 *)
apply andb_prop in Hc as [Hz Hnz]. apply andb_prop in Hcl as [Hcz Hcnz].
apply (node_runJK _ E _ ms md L A gs k s1 _ HI Hwr0 Hrun ltac:(discriminate)).
intros ms1 (((HI1 & Hid) & HP1) & HR1). pose proof HI1 as (HS1 & _).
apply (st_okF_branch zsegs E s1 ms1 _ BC_EQ (sr_get (ss_regs s1) 12) (SLit 0) HS1); intros _ HSc.
+ apply (IHz ts Ef _ k gs E ms1 md L A Hz Hcz
    (conj (conj (conj (Inv_add_cond API E s1 ms1 md L A _ k _ HI1 HSc) Hid) HP1) HR1) Hfa Hfl);
    [lia | exact HR | exact HT].
+ apply (IHnz ts Ef _ k gs E ms1 md L A Hnz Hcnz
    (conj (conj (conj (Inv_add_cond API E s1 ms1 md L A _ k _ HI1 HSc) Hid) HP1) HR1) Hfa Hfl);
    [lia | exact HR | exact HT].
- (* memcpy of 0 bytes *)
destruct (lit_of (sr_get (ss_regs s1) 1)) as [ra|] eqn:Hra; [|discriminate Hc].
repeat rewrite andb_true_iff in Hc. destruct Hc as (((Hm0 & Hz) & Hfr) & Hs).
apply (node_runJK _ E _ ms md L A gs k s1 _ HI Hwr0 Hrun ltac:(discriminate)).
intros ms1 (((HI1 & Hid) & HP1) & HRel & HSV & HKL & HCN).
apply (MC0_sitef API E s1 ms1 md L A _ k ra T HI1 Hm0 Hz Hfr).
intros E' ms' HA HI' Hmm.
pose proof HI1 as (_ & _ & HMR1 & _ & _ & HH1).
assert (HP2 : PayloadInv E L A (ms_mem ms') (gbx E gs)) by (rewrite Hmm; exact HP1).
pose proof (pay_agree E E' L A _ _ k HP2 HA Hk11 (heap_lt E L A _ k HH1)) as HP3.
assert (Hat : mem_atoms_lt k (ss_mem s1) = true).
{ unfold memcpy0_check in Hm0. apply andb_prop in Hm0 as [_ Hat]. exact (ss_atoms_lt_mem k s1 Hat). }
pose proof (rel_envL API AX E0 mem0 md0 L0 A0 gb0 STK 1 E E' (ss_mem s1) (ms_mem ms1) md L A (gbx E gs) k (k + KSTEP)
  HRel HMR1 HH1 HA (Nat.le_add_r k KSTEP) Hat) as HRP.
rewrite <- Hmm in HRP.
rewrite <- (gbx_agree k E E' gs HA Hga) in HI', HP3, HRP.
apply (IH0 ts Ef _ (k + KSTEP)%nat gs E' ms' md L A Hs Hcl);
  [| exact (fagree_step _ Ef E E' k Hfa Hfl HA) | exact (fz_lt_mono _ k _ Hfl (Nat.le_add_r k KSTEP)) | exact Hm | exact HR | exact HT].
split; [exact (conj (conj HI' Hid) HP3)|]. split; [exact HRP|]. split; [exact (savok_agreeK E0 E E' k HSV HA HKL)|].
split; [lia|]. rewrite length_gbx in *. exact HCN.
- (* goto: the goto check's specification *)
apply andb_prop in Hc as [Hc Hpl].
apply (node_runJK _ E _ ms md L A gs k s1 _ HI Hwr0 Hrun ltac:(discriminate)).
intros ms1 HI1.
exact (GOTOK ts i s s1 k gs Ef E ms1 md L A Hc Hpl Hcl HI1 Hfa HR HT).
- (* scan: the node's run stops at the scan head; the loop runs as one step; each exit continues *)
destruct (scan_preP sc s1 k (gbL (ss_facts s1) gs)) as [EX|] eqn:Hsp; [|discriminate Hc].
apply (node_runJK _ E _ ms md L A gs k s1 _ HI Hwr0 Hrun ltac:(discriminate)).
intros ms1 (HI1 & HRel & HSV & HKL & HCN). pose proof (Inv2_factsU API _ _ _ _ _ _ _ _ (proj1 HI1)) as HG.
pose proof HI1 as (((_ & _ & HMR1 & _ & _ & HH) & _) & _).
destruct (scan_stepK sc s1 k _ _ EX E ms1 md L A (gbL_le E _ gs HG) Hsp HI1) as (Lx & ms2 & E2 & HLx & Hm2 & HA2 & Hex).
destruct (all2_In _ _ _ Hc Lx HLx) as (c' & Hc' & Hf). cbv beta zeta in Hf.
apply andb_prop in Hf as [Hok Hd'].
destruct (Hex (Nat.max k (fresh (scan_exitP Lx))) (Nat.le_max_l _ _) Hok) as (HI2 & Hfr2 & Hw2 & HM2).
pose proof (rel_wrL API AX E0 mem0 md0 L0 A0 gb0 STK 1 E E2 (ss_mem s1) (ss_mem (exit_stateU (scan_exitP Lx))) (ms_mem ms1) (ms_mem ms2)
  md L A (gbx E gs) k (Nat.max k (fresh (scan_exitP Lx))) HRel HMR1 HH HA2 (Nat.le_max_l _ _)
  (fun x Hx _ => Hfr2 x Hx) (fun a Ha => or_introl (proj1 (Hw2 a) Ha))
  (fun a _ Ha _ _ => in_wrange_writable E2 (ms_mem ms2) _ a HM2 (proj2 (Hw2 a) Ha))) as HRP.
rewrite <- (gbx_agree k E E2 gs HA2 Hga) in HI2, HRP.
destruct (mr_model B MR LAWS _ _ _ _ HMR1) as (Hh & Hlz & _).
apply (rz_msteps zsegs ms1 ms2 md T Hh Hlz Hm2).
rewrite Forall_forall in IHcs. rewrite forallb_forall in Hcl.
apply (IHcs c' Hc' ts Ef (exit_stateU (scan_exitP Lx)) (Nat.max k (fresh (scan_exitP Lx))) gs E2 ms2 md L A Hd' (Hcl c' Hc')).
+ split; [exact HI2|]. split; [exact HRP|]. split; [exact (savok_agreeK E0 E E2 k HSV HA2 HKL)|]. split; [lia|].
  rewrite length_gbx in *. exact HCN.
+ exact (fagree_step _ Ef E _ k Hfa Hfl HA2).
+ exact (fz_lt_mono _ k _ Hfl (Nat.le_max_l _ _)).
+ apply (Nat.le_trans _ (list_max (map (certBCG_live grow (length gs)) cs))); [|exact Hm].
  apply In_list_max. apply in_map. exact Hc'.
+ exact HR.
+ exact HT.
- (* contract call: the call check's specification (CALLOK) reduces the call state to its outcomes'
     continuations, each checked by the driver *)
destruct (cchk ic gc s1 k gs) as [outs|] eqn:Hcc; [|discriminate Hc].
apply (node_runJK _ E _ ms md L A gs k s1 _ HI Hwr0 Hrun ltac:(discriminate)).
intros ms1 HI1.
assert (Hlv : (length gs + Nat.max gc (nth ic grow 0%nat) <= Mg)%nat) by lia.
destruct (CALLOK ic gc s1 k gs outs E ms1 md L A Hcc HI1 Hk11 HR Hlv) as [Hbnd Hcont].
apply Hcont.
rewrite forallb_forall in Hcl.
refine (all2_Forall_inU _ _ _ _ ccs outs Hc IHcall Hbnd _).
intros c' [[s2 k2] gs2] Hin IHc Hd [Hk2 Hg2] E' ms' md' L' A' HA HI' HR'.
cbn [fst snd] in Hk2, Hg2, HI', HR'.
apply (IHc ts Ef s2 k2 gs2 E' ms' md' L' A' Hd (Hcl c' Hin) HI').
+ exact (fagree_step _ Ef E _ k Hfa Hfl HA).
+ exact (fz_lt_mono _ k _ Hfl Hk2).
+ apply (Nat.le_trans _ (certBCG_live grow (length gs + gc) c')); [exact (certBCG_live_mono grow c' _ _ Hg2)|].
  apply (Nat.le_trans _ (list_max (map (certBCG_live grow (length gs + gc)) ccs))); [|lia].
  apply In_list_max. apply in_map. exact Hin.
+ exact HR'.
+ exact HT.
Qed.

(* ---------- the rules instance of parameter (3) ---------- *)
Variable rules : list (list srule2).
Hypothesis RULESG : Forall2 (fun Rs g0 => mruleL_okGQr Qr API g0 Rs) rules grow.
Lemma call_chk_spec : call_spec grow (call_chk rules N Mg).
Proof.
intros i g s1 k gs outs E ms md L A Hcc HI1 Hk11 HR Hlv.
unfold call_chk in Hcc.
destruct (nth_error rules i) as [Rs|] eqn:HRi; [|discriminate Hcc].
destruct (lit_of (sr_get (ss_regs s1) 1)) as [ra|] eqn:Hra; [|discriminate Hcc].
destruct (Nat.leb (length gs) Mg && forallb (out_ok N g s1 gs ra k) Rs) eqn:Hck; [|discriminate Hcc].
injection Hcc as <-.
apply andb_prop in Hck as [_ Hall]. rewrite forallb_forall in Hall.
destruct (f2_nth _ _ _ i Rs RULESG HRi) as (g0 & Hg0 & (Hmono & Hrule)).
pose proof (nth_error_nth grow i 0%nat Hg0) as Hg0n.
split.
- apply Forall_map. apply Forall_forall. intros R HR0. cbn [out_of fst snd]. split.
  + exact (proj1 (Forall_forall _ _) Hmono R HR0 k).
  + pose proof (Hall R HR0) as Ho. unfold out_ok in Ho. repeat rewrite andb_true_iff in Ho.
    destruct Ho as (_ & Hgrow). apply Nat.leb_le in Hgrow. exact Hgrow.
- intros Hcont. apply Forall_map in Hcont.
  apply (Hrule E0 mem0 md0 L0 A0 gb0 STK E s1 ms md L A gs k ra T hmax Lm sb Ub Mg N HQr HI1 Hk11).
  + rewrite Forall_forall. intros R HR0. pose proof (Hall R HR0) as Ho. unfold out_ok in Ho.
    repeat rewrite andb_true_iff in Ho. destruct Ho as (((_ & Hrc) & Hreq) & _).
    split; [exact Hrc | exact (req_okb_ok _ _ Hreq)].
  + exact (conj HLm (conj HLN (conj Hsb (conj Hsbh (conj Hhmax ROOMK))))).
  + exact HR.
  + rewrite Hg0n in Hlv. lia.
  + exact Hcont.
Qed.
(* the generic soundness at the rules instance: DrvJCP.driveJCGQP_sound's statement (call check call_chk rules N Mg,
   rule table hypothesis RULESG) for any run wrapper and goto check meeting their specifications *)
Theorem driveUGQ_sound_rules : forall c ts Ef ss0 k gs E ms md L A,
driveUP_ok (run_stopsU lin) runc leaf_chk thr thrc N xs d (call_chk rules N Mg) gchk ts c ss0 k gs = true ->
certLRC_ok c = true -> IL E ss0 ms md L A (gbx E gs) k ->
fagree (tfzU ts) Ef E -> fz_lt (tfzU ts) k = true ->
(certBCG_live grow (length gs) c <= Mg)%nat -> RKs A gs -> tsemK ts Ef ->
realizes zsegs (mkCfg ms md) T.
Proof. exact (driveUGQ_sound (call_chk rules N Mg) call_chk_spec). Qed.
End m.
Print Assumptions driveUGQ_sound.
Print Assumptions call_chk_spec.
Print Assumptions driveUGQ_sound_rules.
End NativeWorldImage.
