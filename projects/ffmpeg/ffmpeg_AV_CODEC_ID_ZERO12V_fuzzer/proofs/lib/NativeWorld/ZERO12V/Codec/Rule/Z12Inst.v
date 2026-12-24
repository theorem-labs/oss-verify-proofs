(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from DrvJ2Sound.v (the ANULL run dir's tmp/t) for VNULL's kit, in VNULL's namespace. *)
(* SCRATCH (runs/zero12v-pipe1, job zero12v-pipe1 / B155; PLAYBOOK rule 9).  ZERO12V decode rule and rule table.
   Header (imports and notations) copied from BodyHand/ZSpec.v (itself the VSpec / InstAura2 header).
   Model: AURA2 Asm/A2Closure.v (aura2-asm) and BodyHand/Aura2Facts3.v + LegacyFacts.v (aura2-body-rev3-hq3),
   on the revision-3 closure CanonWX.canon_closedX3_Gp that runs/body-to-rule-table-if2/InstZero12v.v instantiated.
   Pieces:
     check      Codec/Rule/Z12Check.v: x_z (canonical call check + image chunk at the CLD constant), RULES_Z12X;
     invariant  Dz: heap form over the four linked arguments (c,f,g,p) only (rev3 Dinv type), carrying the facts the
                closed body needs beyond cpreF3: the codec-tag cell c+28 (Dinv_z less its got-cell clause, which
                PRERX3 takes from cpreF3), rod_z, Psep_z and the two packet facts (IF2 PacketCells form: the payload
                separation for every BOUNDED value the packet cells hold, never for the unbound Args8 d, sz);
     soundness  xchk_z_sound (XCHK3), from the canonical block facts at the call (PreP.chk_gblk / gblk_facts / gblk_sep);
     bridge     prerx_z (PRERX3): cpreF3 + Dz -> sc_pre S_packet;
     body       BodyHand/ZGbClosed.zero12v_body_closed (no hypothesis);
     adapters   prev / fpv / geov / cover, and HELD / OK by the installed canon_heldP / canon_okP at the e6 success
                relation, transported to dc_z (GBok_z = e7 + rows) by monotonicity of as_ok in its outcome.
   End theorems: z12_canon_closed (the decode rule) and z12_table_closed (the whole guarded widened table). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vBody.  (* pipe1: code/data sites by name (layer lint) *)
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.HeldP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWG OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonX OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWX OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonGp OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbStrP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.Fg2OkP_1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbStrP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.Fg2OkP_1.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZSpec ZPacket.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand.ZGbClosed.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibTable OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibTableD.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YN01.
Section r. Context {rc : RunCeil}.
Local Notation API := (TAPI rc) (only parsing).
Local Notation S := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand.ZPacket.S_packet native_image_ctx rc) (only parsing).
Local Notation x_z := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.x_z (only parsing).
Local Notation p_z12 := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.p_z12 (only parsing).

(* ---- the record ---- *)
Lemma z12_record : p_z12 = p_z.
Proof. reflexivity. Qed.

(* ---- the decoder invariant, heap form over (c, f, g, p) ---- *)
Definition Dz (h : hstate) (l : Z * Z * Z * Z) : Prop :=
  let '(c, f, g, p) := l in
  (exists t, 0 <= t < 2 ^ 32 /\ h4 h (c + 28) t) /\
  (forall y, c + 28 <= y < c + 32 ->
     0 <= y < alloc_ceiling /\ in_blk h y /\ ~ (errno_addr B <= y < errno_addr B + 4)) /\
  disj (c + 28) 4 f 424 /\ disj (c + 28) 4 AP 8 /\
  rod_z h /\ Psep_z (c, f, g, p) /\
  (forall y, p + 24 <= y < p + 32 -> in_blk h y) /\
  (forall d sz, 0 <= d < 2 ^ 64 -> 0 <= sz < 2 ^ 31 -> h8 h (p + 24) d -> h4 h (p + 32) sz -> disj d sz (p + 24) 12).

(* vacuity self-check (NEW_DECODER.md section 3a): Dz and Dfp_z see only the linked fields *)
Lemma dinv_link_only : forall h c f g p sz w ht d sz' w' ht' d',
  Dz h (Canon.CanonWX.lnk4 (c, f, g, p, sz, w, ht, d)) -> Dz h (Canon.CanonWX.lnk4 (c, f, g, p, sz', w', ht', d')).
Proof. intros h c f g p sz w ht d sz' w' ht' d' H. exact H. Qed.
Lemma dfp_link_only : forall h c f g p sz w ht d sz' w' ht' d' y,
  Dfp_z h (Canon.CanonWX.lnk4 (c, f, g, p, sz, w, ht, d)) y -> Dfp_z h (Canon.CanonWX.lnk4 (c, f, g, p, sz', w', ht', d')) y.
Proof. intros h c f g p sz w ht d sz' w' ht' d' y H. exact H. Qed.

(* ---- small helpers ---- *)
Lemma PADR0 : 0 <= 0 < 2 ^ 31. Proof. clear; lia. Qed.
Lemma STKR0 : 0 <= STK_Z. Proof. unfold STK_Z, GB_STK. clear; vm_compute. discriminate. Qed.
Lemma h8_inj : forall h a v1 v2, 0 <= a -> a + 8 <= 2 ^ 64 -> h8 h a v1 -> h8 h a v2 ->
  0 <= v1 < 2 ^ 64 -> 0 <= v2 < 2 ^ 64 -> v1 = v2.
Proof.
intros h a v1 v2 Ha Hb H1 H2 R1 R2.
destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YN01.word_mem_ld _ _ _ _ H1 Ha Hb) as (b1 & E1 & B1).
destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YN01.word_mem_ld _ _ _ _ H2 Ha Hb) as (b2 & E2 & B2).
rewrite E1 in E2. injection E2 as <-. rewrite B1 in B2.
rewrite !Z_to_bv_unsigned in B2. unfold bv_wrap, bv_modulus in B2. change (2 ^ Z.of_N 64) with (2 ^ 64) in B2.
rewrite !Z.mod_small in B2 by (clear - R1 R2; lia). exact B2.
Qed.

(* ---- XCHK3: the decoder fact for x_z ---- *)
Theorem xchk_z_sound : forall E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k a,
  InvL API E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A (gbx E gs) k -> x_z ss gs k = true ->
  Canon.CanonV.Gc E ss ms md L A gs k a ->
  Dz (HS L A (ms_mem ms) md) (Canon.CanonWX.lnk4 a) /\
  (forall y, Dfp_z (HS L A (ms_mem ms) md) (Canon.CanonWX.lnk4 a) y -> y < alloc_ceiling /\ ~ (errno_addr B <= y < errno_addr B + 4)).
Proof.
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k [[[[[[[c f] g] p] sz] w] ht] d] HI Hx HGc.
cbn [Canon.CanonV.Gc] in HGc. destruct HGc as (Hc & Hf & _ & Hp).
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.x_z in Hx. apply andb_prop in Hx as [Hd4 Himg].
unfold Canon.DecCanon.cdec_chk in Hd4. apply andb_prop in Hd4 as [Hdim Hp4].
destruct (Canon.ChkP.dimg_pre API p_z12 Canon.ChkP.dimg_ok_sound E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k HI Hdim)
  as (bc & oc & w0 & ht0 & R10 & _ & _ & _).
destruct HI as ((HI2 & HP) & HRL & HSV & HKL & HCN).
pose proof HI2 as ((HSt & HSA & HMR & HW & HB & HH) & Hid).
pose proof HSt as (_ & _ & _ & _ & Hfrm & _ & Hregs & HM & HG).
set (regs := ms_regs ms) in *. set (mem := ms_mem ms) in *.
unfold Canon.DecCanon.prec_chk in Hp4. apply andb_prop in Hp4 as [Hp4 _]. apply andb_prop in Hp4 as [Hp4 _].
apply andb_prop in Hp4 as [Hp4 _]. apply andb_prop in Hp4 as [Hp4 Hpk]. apply andb_prop in Hp4 as [Hctx Hfr].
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
pose proof YM05.alloc_ceiling_val as ACV.
(* the blocks *)
destruct (Canon.PreP.chk_gblk 0 PADR0 E _ gs bc oc (oc + Canon.DecCanon.AVCTX_SIZE) HG Hcb) as (Sc & Ic & Hc0' & Hc1'). unfold Canon.DecCanon.AVCTX_SIZE in Hc1'.
destruct (Canon.PreP.chk_gblk 0 PADR0 E _ gs bF oF (oF + 424) HG Hfb) as (SF & IF & HF0 & HF1).
destruct (Canon.PreP.chk_gblk 0 PADR0 E _ gs bp op (op + 36) HG Hpb) as (SP & IP & HP0 & HP1).
assert (ID : In (bd, U E szt) (gbx E gs)) by (apply in_map_iff; exists (bd, szt); split; [reflexivity | exact (Canon.PreP.gs_size_in STK_Z S (eq_refl : sc_stk S = STK_Z) STKR0 gs bd szt Hgs)]).
destruct (Canon.PreP.gblk_facts 0 PADR0 E L A mem md gs k bc Sc HH HMR Ic) as (Kc0 & Kc1 & Kc2 & Kc).
destruct (Canon.PreP.gblk_facts 0 PADR0 E L A mem md gs k bF SF HH HMR IF) as (KF0 & KF1 & KF2 & KF).
destruct (Canon.PreP.gblk_facts 0 PADR0 E L A mem md gs k bp SP HH HMR IP) as (KP0 & KP1 & KP2 & KP).
destruct (Canon.PreP.gblk_facts 0 PADR0 E L A mem md gs k bd (U E szt) HH HMR ID) as (KD0 & KD1 & KD2 & KD).
pose proof (Canon.PreP.gblk_sep 0 PADR0 E L A mem md gs k bc Sc bF SF HH HMR Ic IF HneF) as Dcf.
pose proof (Canon.PreP.gblk_sep 0 PADR0 E L A mem md gs k bp SP bc Sc HH HMR IP Ic Hn1) as Dpc.
pose proof (Canon.PreP.gblk_sep 0 PADR0 E L A mem md gs k bp SP bd (U E szt) HH HMR IP ID Hd3) as Dpd.
(* the argument values *)
assert (Ec : c = u E bc + oc).
{ rewrite Hc. unfold regs. rewrite (Hregs 10%bv). change (sr_get (ss_regs ss) 10%bv) with (sr_get (ss_regs ss) 10). rewrite R10.
  rewrite u_den. cbn [zden]. rewrite !(zc_small (u E bc + oc)) by (clear - Kc1 Kc2 Hc0' Hc1' ACV; lia). reflexivity. }
assert (Ef : f = u E bF + oF).
{ rewrite Hf. unfold regs. rewrite (Hregs 11%bv). change (sr_get (ss_regs ss) 11%bv) with (sr_get (ss_regs ss) 11). rewrite R11.
  rewrite u_den. cbn [zden]. rewrite !(zc_small (u E bF + oF)) by (clear - KF1 KF2 HF0 HF1 ACV; lia). reflexivity. }
assert (Ep : p = u E bp + op).
{ rewrite Hp. unfold regs. rewrite (Hregs 13%bv). change (sr_get (ss_regs ss) 13%bv) with (sr_get (ss_regs ss) 13). rewrite R13.
  rewrite u_den. cbn [zden]. rewrite !(zc_small (u E bp + op)) by (clear - KP1 KP2 HP0 HP1 ACV; lia). reflexivity. }
clear Hc Hf Hp.
(* the packet cells: the payload pointer is the payload block's base, its size is within the block *)
pose proof (Canon.ChkP.ltuL31_ok E _ _ HG Hlt) as Hs.
assert (Fs : fld4 mem (p + 32) (U E vs)).
{ pose proof (cval4 E mem _ _ _ _ HM Cs ltac:(clear - Hs; lia)) as F. cbn [base_val] in F. fold (u E bp) in F.
  replace (p + 32) with (u E bp + (op + 32)) by (clear - Ep; lia). exact F. }
assert (Fd : fld8 mem (p + 24) (u E bd)).
{ pose proof (cval8 E mem _ _ _ _ HM Cd) as F. cbn [base_val] in F. fold (u E bp) in F.
  assert (UV : U E (SOff bd 0) = u E bd) by (unfold U; rewrite u_den; cbn [zden]; rewrite !(zc_small (u E bd + 0)) by (clear - KD0 KD1 KD2 ACV; lia); unfold u; clear; lia).
  rewrite UV in F. replace (p + 24) with (u E bp + (op + 24)) by (clear - Ep; lia). exact F. }
assert (Dsz : U E vs + 0 <= U E szt).
{ pose proof (Canon.PreP.geuL_pad_ok 0 E _ _ _ ltac:(clear; lia) HG Hgsz Hs) as Hb. exact Hb. }
(* errno is in the image; heap block bytes are not *)
assert (NER : forall y, ~ in_img B y -> ~ (errno_addr B <= y < errno_addr B + 4)).
{ intros y Hni He. apply Hni. exact (proj1 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFRel.errno_r_img y He)). }
assert (TAG : forall y, c + 28 <= y < c + 32 ->
  0 <= y < alloc_ceiling /\ in_blk (HS L A mem md) y /\ ~ (errno_addr B <= y < errno_addr B + 4)).
{ intros y Hy. destruct (Kc y ltac:(clear - Hy Ec Hc0' Hc1'; lia)) as (_ & _ & Hni & Hib). split; [clear - Hy Ec Hc0' Hc1' Kc1 Kc2; lia|]. split; [exact Hib|]. exact (NER y Hni). }
split.
2:{ intros y Hy. cbn [Canon.CanonWX.lnk4 Dfp_z] in Hy. destruct (TAG y Hy) as (T1 & _ & T3). split; [clear - T1; lia | exact T3]. }
cbn [Canon.CanonWX.lnk4 Dz]. split.
{ (* the tag cell holds a 4-byte value *)
  destruct (Canon.PreP.word4_of mem (c + 28)) as (t & Rt & Ft).
  { intros i Hi. destruct (Kc (c + 28 + i) ltac:(clear - Hi Ec Hc0' Hc1'; lia)) as (Pr & _). destruct Pr as (b & Hb).
    exists b. change (mbyte zsegs mem (c + 28 + i) = Some b). unfold mbyte. rewrite Hb. reflexivity. }
  exists t. split; [exact Rt | exact Ft]. }
split; [exact TAG|].
split.
{ (* tag cell versus the frame block *) unfold disj. clear - Dcf Ec Ef Hc0' Hc1' HF0 HF1. destruct Dcf; lia. }
split.
{ (* tag cell versus ALLOC_PIXELS (an image cell) *)
  unfold disj.
  destruct (Z_lt_ge_dec (c + 28 + 3) AP) as [Hl|Hl]; [left; clear - Hl; lia|].
  destruct (Z_lt_ge_dec (AP + 7) (c + 28)) as [Hr|Hr]; [right; clear - Hr; lia|].
  exfalso. assert (Hy : exists y, c + 28 <= y < c + 32 /\ AP <= y < AP + 8) by (exists (Z.max (c + 28) AP); clear - Hl Hr; lia).
  destruct Hy as (y & Hy1 & Hy2). destruct (Kc y ltac:(clear - Hy1 Ec Hc0' Hc1'; lia)) as (_ & _ & Hni & _). apply Hni.
  replace y with (AP + (y - AP)) by (clear; lia). apply codec_ALLOC_img. clear - Hy2; lia. }
split.
{ (* rod_z: the image chunk *) intros i Hi.
  destruct (Canon.ChkP.img_chk_sound E mem (ss_mem ss) CA_z12_kconst 8 HM Himg i Hi) as (b & B1 & B2).
  unfold RO_Z. cbn [h_mem]. rewrite B2, B1. reflexivity. }
split.
{ (* Psep_z: context and packet blocks differ *) cbn [Psep_z]. clear - Dpc Ec Ep Hc0' Hc1' HP0 HP1. destruct Dpc; lia. }
split.
{ (* the packet's pointer cell is live *) intros y Hy. exact (proj2 (proj2 (proj2 (KP y ltac:(clear - Hy Ep HP0 HP1; lia))))). }
(* payload versus the packet's metadata, for every bounded value of the packet cells *)
intros d' sz' Rd Rs Hd' Hs'.
assert (Rbd : 0 <= u E bd < 2 ^ 64) by (clear - KD0 KD1 KD2 ACV; lia).
assert (ED : d' = u E bd) by exact (h8_inj (HS L A mem md) (p + 24) d' (u E bd) ltac:(clear - Ep KP1 HP0; lia) ltac:(clear - Ep KP2 HP1 ACV; lia) Hd' Fd Rd Rbd).
assert (ES : sz' = U E vs) by exact (h4_inj (HS L A mem md) (p + 32) sz' (U E vs) Hs' Fs ltac:(clear - Rs; lia) ltac:(clear - Hs; lia)).
subst d' sz'. unfold disj. clear - Dpd Ep HP0 HP1 Dsz. destruct Dpd; lia.
Qed.

(* ---- PRERX3: cpreF3 and the invariant give S_packet's precondition ---- *)
Lemma prerx_z : forall h a, Canon.PreP.cpreF3 PAD_z GB_STK h a -> Dz h (Canon.CanonWX.lnk4 a) -> sc_pre S h a.
Proof.
intros h [[[[[[[c f] g] p] sz] w] ht] d] H D. cbn [Canon.CanonWX.lnk4 Dz] in D.
destruct D as (D1 & D2 & D3 & D6 & Drod & Dsep & Dlive & Dpk).
pose proof H as H'. unfold Canon.PreP.cpreF3 in H'.
destruct H' as (_ & _ & _ & Hd8 & Hsz4 & Rsz & _ & _ & _ & _ & _ & _ & _ & _ & Hd0 & Hdc & _ & _ & _ & _ & _ & Hgc & _).
pose proof YM05.alloc_ceiling_val as ACV.
cbn [sc_pre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand.ZPacket.S_packet S_zero12v]. split.
- split; [exact H|]. split.
  + cbn [Canon.CanonWX.lnk4 Dinv_z]. split; [exact D1|]. split; [exact D2|]. split; [exact D3|].
    split.
    { destruct (D2 (c + 31)) as (T2 & _); [clear; lia|]. unfold disj. left. clear - T2 Hgc; lia. }
    split; [unfold disj; left; clear; lia|]. exact D6.
  + split; [exact Drod|]. exact Dsep.
- cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand.ZPacket.Ppacket_z]. split; [exact Dlive|].
  apply Dpk; [unfold PAD_z in Hdc; clear - Hd0 Hdc Rsz ACV; lia | exact Rsz | exact Hd8 | exact Hsz4].
Qed.

(* ---- the scalar / projection obligations ---- *)
Lemma hstk_z : sc_stk S = STK_Z. Proof. reflexivity. Qed.
Lemma args_z : sc_a S = (fun a : Args8 => let '(c, f, g, p, _, _, _, _) := a in [c; f; g; p]).
Proof. reflexivity. Qed.
Lemma noexit_z : forall h a h' x, ~ sc_exit S h a h' x.
Proof. intros h a h' x H. exact H. Qed.
Lemma fprx_z : forall h a y, sc_fp S h a y -> Canon.CanonWX.canon_fp PAD_z h a y \/ Dfp_z h (Canon.CanonWX.lnk4 a) y.
Proof. intros h a y H. exact H. Qed.
Lemma fpv_z : forall h c f g p sz w ht d y,
  (y216_cells c g p y \/ y216_fcells f y \/ d <= y < d + sz + PAD_z \/ GBfp_e2 (c, f) y) ->
  sc_fp S h (c, f, g, p, sz, w, ht, d) y.
Proof. intros h c f g p sz w ht d y H. left. exact H. Qed.
Lemma geov_z : forall c f w ht x h', GEO_z c f w ht x h' -> Canon.OkAdP.geo_core c f w ht x h'.
Proof. intros c f w ht x h' H. exact (proj1 H). Qed.

(* ---- PREV (port of AURA2 LegacyFacts.gbblk_a / prev_a, AURA2 -> ZERO12V) ---- *)
Lemma gbblk_z : forall h c f w ht,
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.FfgbEP.GBpre_jP (@csn_pre native_image_ctx) av_log_pre fu_pre_n GB_STK h (c, f) ->
  h4 h (c + 112) w -> h4 h (c + 116) ht -> 0 <= w < 2 ^ 32 -> 0 <= ht < 2 ^ 32 ->
  Canon.OkHelpP.blk_atH h f 424 /\ Canon.OkHelpP.blk_atH h (c + 140) 4.
Proof.
intros h c f w ht H Hw Hh Rw Rh. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.FfgbEP.GBpre_jP in H. destruct H as [H|[H|H]].
- unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbFail5.GBpre_ev3 in H. destruct H as (_ & _ & (pc & sc & Hpc & Hpc1 & Hpc2) & Hg).
  destruct (Hg w ht Rw Rh Hw Hh) as (Hs & _). cbn [sc_pre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FfgbSpec.S_ffgb_einval] in Hs.
  repeat match type of Hs with _ /\ (_ /\ _) => destruct Hs as [_ Hs] end.
  destruct Hs as (_ & pF & nF & HinF & HF1 & HF2).
  split; [exists pF, nF | exists pc, sc]; repeat split; (assumption || (clear - HF1 HF2 Hpc1 Hpc2; lia)).
- exact (Canon.PreP.blk_em411 0 ltac:(clear; lia) h c f w ht H Hw Hh Rw Rh).
- exact (Canon.PreP.blk_ok411 0 ltac:(clear; lia) h c f w ht H Hw Hh Rw Rh).
Qed.
Lemma prev_z : forall h a, sc_pre S h a -> Canon.OkAdP.cpre PAD_z h a.
Proof.
intros h [[[[[[[c f] g] p] sz] w] ht] d] [[H _] _]. pose proof (Canon.PreP.cpreF3_cpreF _ _ _ _ H) as H1.
cbn [Canon.PreP.cpreF] in H1.
destruct H1 as (Hw & Hh & Rd & Hd8 & Hsz4 & Rsz & Hgr & D1 & D2 & D3 & Hc0 & Hp0 & Hp1 & Hc1 & Hd0 & Hd1 & Hdb & Hnfp & Hinit & Hlog & Hgbp & Hgc & Hg47 & Hinb & Hf0 & Hf1 & Hfb & J).
pose proof (Canon.OkHelpP.dims_g_rng w ht Rd) as (Rw & Rh).
exact (conj Hw (conj Hh (conj Rd (conj Hd8 (conj Hsz4 (conj Rsz (conj Hgr (conj D1 (conj D2 (conj D3 (conj Hc0 (conj Hp0 (conj Hc1 (conj Hd0 (conj Hdb (conj Hnfp (conj Hinit (conj I (conj (gbblk_z h c f w ht Hgbp Hw Hh ltac:(clear - Rw; lia) ltac:(clear - Rh; lia)) (conj Hgc (conj Hg47 (conj Hinb (conj Hf0 (conj Hf1 (conj Hfb J))))))))))))))))))))))))).
Qed.

(* ---- COVER: the contract's outcomes are canonical outcomes (arm shapes of R_zero12v) ---- *)
Theorem cover_z : Canon.CanonWG.COVER dc_z S.
Proof.
intros h [[[[[[[c f] g] p] sz] w] ht] d] h' r _ Hr.
cbn [sc_ret OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand.ZPacket.S_packet S_zero12v R_zero12v] in Hr.
unfold Canon.CanonWG.canon_ret. destruct Hr as [[_ H]|[_ [H|[H|[H|H]]]]]; tauto.
Qed.

(* ---- HELD / OK: the installed adapters at the e6 success relation, transported to dc_z ---- *)
Lemma as_ok_mono : forall Sd PC G N (c1 c2 : hstate -> Args8 -> hstate -> Z -> Prop),
  (forall h a h' r, c1 h a h' r -> c2 h a h' r) ->
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc.as_ok API Args8 Sd PC G N c2 ->
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc.as_ok API Args8 Sd PC G N c1.
Proof.
intros Sd PC G N c1 c2 M H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc.as_ok in *.
intros E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a H1 H2 H3 H4 H5 H6 H7.
destruct (H E0 mem0 md0 L0 A0 gb0 STK E ss ms md L A gs k sp a H1 H2 H3 H4 H5 H6 H7) as [W K].
split; [exact W|]. intros h' r Hc. exact (K h' r (M _ _ _ _ Hc)).
Qed.
Definition dc_z6 : Canon.CanonV.dec_contract :=
  Canon.CanonV.DCon p_z GBfp_e2 GBX_e (GBok_e6P Canon.OkHelpP.SARC OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mchain) GEO_z
    (fun _ _ _ => False) (fun _ _ _ => False) accepts_z (fun _ _ _ => True).
Lemma okc_z6 : forall disc h a h' r, Canon.CanonV.c_ok dc_z disc h a h' r -> Canon.CanonV.c_ok dc_z6 disc h a h' r.
Proof.
intros disc h [[[[[[[c f] g] q] sz] w] ht] d] h' r [Hk Hd]. split; [|exact Hd].
cbn [Canon.CanonV.c_okc Canon.CanonV.dc_ok1 Canon.CanonV.dc_ok2 Canon.CanonV.dc_GBfp Canon.CanonV.dc_GBX Canon.CanonV.dc_geo
  Canon.CanonV.dc_GBok dc_z dc_z6] in Hk |- *.
destruct Hk as (H1 & H2 & H3 & H4 & H5 & hg & x & F1 & F2 & F3 & F4 & F5 & F6).
refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (ex_intro _ hg (ex_intro _ x
  (conj F1 (conj F2 (conj F3 (conj F4 (conj _ F6)))))))))))).
exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbStrP.GBok_e7_e6 _ _ _ _ _ _ (proj1 F5)).
Qed.
Theorem ok_z : forall disc, Canon.CanonV.CANON_OK dc_z S disc.
Proof.
intros disc.
pose proof (Canon.OkAdP.canon_okP CA_decode_frame STK_Z PAD_z PIXDESC [(PIXDESC, 112); (AL_JT, 4)] Canon.DecCanon.dimg_ok
  GEO_z (fun _ _ _ => False) (fun _ _ _ => False) accepts_z (fun _ _ _ => True) S hstk_z prev_z fpv_z geov_z disc) as K.
unfold Canon.CanonV.CANON_OK in *. exact (as_ok_mono _ _ _ _ _ _ (okc_z6 disc) K).
Qed.
Theorem held_z : Canon.CanonV.CANON_HELD dc_z S.
Proof.
pose proof (Canon.HeldP.canon_heldP CA_decode_frame STK_Z PAD_z PIXDESC [(PIXDESC, 112); (AL_JT, 4)] Canon.DecCanon.dimg_ok
  GEO_z (fun _ _ _ => False) (fun _ _ _ => False) accepts_z (fun _ _ _ => True) S hstk_z prev_z fpv_z geov_z) as K.
unfold Canon.CanonV.CANON_HELD in *. refine (as_ok_mono _ _ _ _ _ _ _ K).
intros h [[[[[[[c f] g] q] sz] w] ht] d] h' r H. cbn [Canon.CanonV.c_held Canon.CanonV.dc_held1 dc_z] in H.
destruct H as (_ & _ & [] & _).
Qed.

(* ==== the decode rule, closed (no premise) ==== *)
Theorem z12_canon_closed :
  Canon.RuleQ.mruleL_okGQ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.Dec4Room.Q4 API (Canon.DecCanon.CANON_GROW p_z12)
    (Canon.DecCanonX.DEC_CANONX_Gp p_z12 (Some x_z)).
Proof.
pose proof (Canon.CanonWX.canon_closedX3_Gp CA_decode_frame STK_Z PAD_z PIXDESC GB_STK [(PIXDESC, 112); (AL_JT, 4)]
  Canon.DecCanon.dimg_ok S x_z Dz Dfp_z hstk_z STKR0
  ltac:(unfold PAD_z; clear; lia) args_z noexit_z eq_refl Canon.ChkP.dimg_ok_sound fprx_z prerx_z xchk_z_sound
  dc_z eq_refl prev_z (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand.ZGbClosed.zero12v_body_closed native_image_ctx rc)
  cover_z held_z (ok_z false) (ok_z true)) as K.
exact K.
Qed.

(* ---- the library side conditions at ZERO12V's record (format 47, descriptor PIXDESC) ---- *)
Lemma z12_desc_chk : OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibTableD.desc_chk p_z12 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma z12_hdi : forall i, 0 <= i < 112 -> in_img B (Canon.DecCanon.cp_desc p_z12 + i).
Proof. intros i Hi. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img. hnf. cbn. clear - Hi. lia. Qed.
Lemma rules_z12x_is : OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.RULES_Z12X =
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibTable.RULES_CANONX_Gp p_z12 (Some x_z).
Proof. reflexivity. Qed.

(* ==== THE END THEOREM: ZERO12V's whole guarded widened rule table (decode rule with x_z + rsu, mvref, crop) ==== *)
Theorem z12_table_closed :
  Forall2 (fun Rs g0 => Canon.RuleQ.mruleL_okGQ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.Dec4Room.Q4 API g0 Rs)
    OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.RULES_Z12X (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.GROW_CANON p_z12).
Proof.
rewrite rules_z12x_is.
pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibTableD.table_head_closed_Gp p_z12 z12_desc_chk z12_hdi (Some x_z) z12_canon_closed) as K.
exact K.
Qed.
End r.
End NativeWorldImage.
Check @z12_table_closed.
Time Print Assumptions z12_canon_closed.
Time Print Assumptions z12_table_closed.
Time Print Assumptions OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand.ZGbClosed.zero12v_body_closed.
