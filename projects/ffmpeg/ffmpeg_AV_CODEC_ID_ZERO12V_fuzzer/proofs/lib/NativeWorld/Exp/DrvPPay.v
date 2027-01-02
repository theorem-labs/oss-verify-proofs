(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YL00.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YL00.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YL00.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YL00.v: its wr_check_not_block, renamed wr_check_not_block_nh, with the harness's written globals left out of the check; the rest is new. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig4.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig7.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvMR.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPSite.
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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation E11 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0m.E11 native_image_ctx) (only parsing).
Local Notation G10 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY01.G10 native_image_ctx) (only parsing).
Local Notation G12 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY01.G12 native_image_ctx) (only parsing).
Local Notation HI := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1u.HI native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation HW' := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HW' native_image_ctx) (only parsing).
Local Notation Hbs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hbs native_image_ctx) (only parsing).
Local Notation Herr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0d.Herr native_image_ctx) (only parsing).
Local Notation Hin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Hin native_image_ctx) (only parsing).
Local Notation Hn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hn native_image_ctx) (only parsing).
Local Notation Inv := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv native_image_ctx) (only parsing).
Local Notation MCV_sitef := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPSite.MCV_sitef native_image_ctx) (only parsing).
Local Notation WB6_post := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.WB6_post native_image_ctx) (only parsing).
Local Notation blk_of_gs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S3.blk_of_gs native_image_ctx) (only parsing).
Local Notation mcP_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.mcP_check native_image_ctx) (only parsing).
Local Notation mcV_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.mcV_check native_image_ctx) (only parsing).
Local Notation memcpy_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check native_image_ctx) (only parsing).
Local Notation reg_U := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Site.reg_U native_image_ctx) (only parsing).
Local Notation src0_memcpy_site := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.src0_memcpy_site native_image_ctx) (only parsing).
Local Notation wfr_wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPSite.wfr_wpost native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation wpost_check_mem := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPSite.wpost_check_mem native_image_ctx) (only parsing).
Local Notation wpre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre native_image_ctx) (only parsing).
Local Notation wpre_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.wpre_ok native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation wr_region_okb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_region_okb native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* Modified by Trevor Hansen, 2026-11 (VNULL kit copy): keep checked against B_nohw B in pay_not_wr (wr_check_not_block_nh). *)
(* DrvPPay: the payload invariant of DrvPDefs.driveP_ok and its transfers.
   PayloadInv E L A m gb: with p = atom 10 and n = atom 11, the data stream ed E 0 has length n, a live user block of
   size n sits at p, its bytes in m are ed E 0, and no ghost block of gb is at p.
   - pay_frame: kept if the bytes [p, p+n) do not change; pay_env: kept under an env with the same atoms 10 / 11, the
     same ed and the same ghost-block addresses; pay_blocks: kept by an allocator call that keeps every old block live
     at its address with its bytes, when the new ghost entries lie at other addresses;
   - pay_not_wr: no write range of a state that passes wr_checkb meets [p, p+n) (YL00.wr_check_not_block, and the
     ghost-block disjunct by the blocks' disjointness), so pay_run: a run keeps PayloadInv (its frame_of);
   - pay_wfr: a memset / memcpy into a ghost block (DrvPSite's wfr) keeps it;
   - ext_enter_pl_ok: the extent xd_pl = [p, p+n) of stream 0 is a valid data extent of any state passing wr_checkb and
     block_sep_check (mem_ok_add_block's disjointness of a block region from the state's regions);
   - MCP_sitef: DrvPSite.MCV_sitef for mcP_hints / mcP_check, the source possibly the payload block (addr_srcP). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO10.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import LeafWr LeafRel LeafSite DrvFSite1 DrvPSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvWDefs DrvWLin DrvWSite DrvWSound DrvPDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.

Definition PayloadInv (E : env) (L : layout) (A : astate) (m : word -> option byte) (gb : list (nat * Z)) : Prop :=
  0 < bv_unsigned (ew E A_PN) /\ Z.of_nat (length (ed E 0)) = bv_unsigned (ew E A_PN) /\
  (exists q, In (q, bv_unsigned (ew E A_PN)) (user_blocks A) /\ ptr_addr L q = bv_unsigned (ew E A_PIN)) /\
  (forall i, 0 <= i < bv_unsigned (ew E A_PN) ->
     mbyte zsegs m (bv_unsigned (ew E A_PIN) + i) = nth_error (ed E 0) (Z.to_nat i)) /\
  (forall a s, In (a, s) gb -> bv_unsigned (ew E a) <> bv_unsigned (ew E A_PIN)).

Lemma pay_frame : forall E L A m m' gb, PayloadInv E L A m gb ->
  (forall i, 0 <= i < bv_unsigned (ew E A_PN) ->
     mbyte zsegs m' (bv_unsigned (ew E A_PIN) + i) = mbyte zsegs m (bv_unsigned (ew E A_PIN) + i)) ->
  PayloadInv E L A m' gb.
Proof.
intros E L A m m' gb (H0 & H1 & H2 & H3 & H4) Hf. split; [exact H0|]. split; [exact H1|]. split; [exact H2|]. split; [|exact H4].
intros i Hi. rewrite Hf by exact Hi. exact (H3 i Hi).
Qed.

Lemma pay_env : forall E E' L A m gb gb', PayloadInv E L A m gb ->
  ew E' A_PIN = ew E A_PIN -> ew E' A_PN = ew E A_PN -> ed E' = ed E ->
  (forall a s, In (a, s) gb' -> exists s', In (a, s') gb /\ ew E' a = ew E a) ->
  PayloadInv E' L A m gb'.
Proof.
intros E E' L A m gb gb' (H0 & H1 & H2 & H3 & H4) E10 E11 Ed Hg. unfold PayloadInv. rewrite E10, E11, Ed.
split; [exact H0|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
intros a s Hin. destruct (Hg a s Hin) as (s' & Hs' & Ha). rewrite Ha. exact (H4 a s' Hs').
Qed.

Lemma pblk_disj : forall L A m md p1 s1 p2 s2 a, MR L A m md -> In (p1, s1) (user_blocks A) -> In (p2, s2) (user_blocks A) ->
  p1 <> p2 -> ptr_addr L p1 <= a < ptr_addr L p1 + s1 -> ~ (ptr_addr L p2 <= a < ptr_addr L p2 + s2).
Proof.
intros L A m md p1 s1 p2 s2 a HM H1 H2 Hne Ha Hb.
pose proof (mr_blocks_disjoint B MR LAWS L A m md HM) as HD. unfold blocks in HD.
destruct (pairwise_map_two ranges_disjoint (fun b => (ptr_addr L (fst b), snd b)) _ (p1, s1) (p2, s2) HD H1 H2
  ltac:(intros E; injection E as E _; exact (Hne E))) as [D|D]; unfold ranges_disjoint in D; cbn [fst snd] in D; lia.
Qed.

(* the payload block, from the invariant *)
Lemma pay_blk : forall E L A m md gb, PayloadInv E L A m gb -> MR L A m md ->
  exists q, In (q, bv_unsigned (ew E A_PN)) (user_blocks A) /\ ptr_addr L q = bv_unsigned (ew E A_PIN) /\
  4096 <= bv_unsigned (ew E A_PIN) /\ bv_unsigned (ew E A_PIN) + bv_unsigned (ew E A_PN) <= alloc_ceiling.
Proof.
intros E L A m md gb (H0 & _ & (q & Hq & Hqa) & _) HMR. exists q. split; [exact Hq|]. split; [exact Hqa|].
destruct (mr_blocks B MR LAWS L A m md q _ 0 HMR Hq ltac:(lia)) as (_ & Hlo & Hhi & _). lia.
Qed.

(* VNULL kit: YL00.wr_check_not_block with the keep checked against B_nohw B (the harness's written globals may lie in
   keep), by YL1b.keep_check_nohw_sound *)
Lemma wr_check_not_block_nh : forall L A m md E G keep rs p sz i,
  MR L A m md -> facts_ok E G -> stack_anchored E G ->
  keep_check (B_nohw B) keep && errno_check B && forallb (wr_region_ok B G keep) rs = true ->
  In (p, sz) (user_blocks A) -> 0 <= i < sz ->
  ~ in_wrange E rs (ptr_addr L p + i).
Proof.
intros L A m md E G keep rs p sz i HMR HG HSA Hck Hp Hi Hw.
apply andb_prop in Hck as [Hck Hall]. apply andb_prop in Hck as [Hkc Herr].
pose proof (mr_blocks B MR LAWS L A m md p sz i HMR Hp Hi) as (_ & Hlo & Hhi & Hno).
destruct Hw as (r & Hin & Ha). pose proof (forallb_In _ _ r Hall Hin) as Hr. unfold wr_region_ok in Hr.
apply orb_prop in Hr as [Hr|Hr]; [apply Z.leb_le in Hr; lia|].
destruct (r_base r) as [n|] eqn:Hb; cbn [base_val] in Ha.
- destruct (anch_lo G n) as [K|] eqn:HK; [|discriminate]. apply Z.leb_le in Hr.
  pose proof (stack_anchored_sound E G n K HSA HK). lia.
- apply orb_prop in Hr as [Hr|Hr].
  + pose proof (sub_ivl_sound _ _ _ (ptr_addr L p + i) Hr ltac:(lia)) as Hx.
    destruct (keep_check_nohw_sound B keep _ Hkc Hx) as (Himg & _).
    exact (ax_blocks_img AX L A m md p sz i HMR Hp Hi Himg).
  + pose proof (sub_ivl_sound _ _ _ (ptr_addr L p + i) Hr ltac:(lia)) as Hx.
    destruct (in_ivl_In _ _ Hx) as (q & [<-|[]] & Hq). cbn [fst snd] in Hq.
    destruct (errno_check_sound B _ Herr Hq) as (Himg & _).
    exact (ax_blocks_img AX L A m md p sz i HMR Hp Hi Himg).
Qed.

(* no write range of a state passing wr_checkb meets the payload *)
Lemma pay_not_wr : forall E ss ms md L A gb k, Inv API E ss ms md L A gb k -> PayloadInv E L A (ms_mem ms) gb ->
  wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) = true ->
  forall i, 0 <= i < bv_unsigned (ew E A_PN) -> ~ in_wrange E (ss_mem ss) (bv_unsigned (ew E A_PIN) + i).
Proof.
intros E ss ms md L A gb k (HS & HSA & HMR & HW & HB & HH1 & HH2 & HH3) HP Hwr i Hi (r & Hr & Ha).
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
destruct HP as (H0 & _ & (q & Hq & Hqa) & _ & H4).
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb in Hwr. apply andb_prop in Hwr as [Hwr Hall]. apply andb_prop in Hwr as [Hkc Herr].
pose proof (proj1 (forallb_forall _ _) Hall r Hr) as Hro. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_region_okb in Hro.
apply orb_prop in Hro as [Hro|Hro].
- assert (Hck : keep_check (B_nohw B) DKEEP && errno_check B && forallb (wr_region_ok B (ss_facts ss) DKEEP) [r] = true).
  { rewrite Hkc, Herr. cbn [forallb]. rewrite Hro. reflexivity. }
  apply (wr_check_not_block_nh L A (ms_mem ms) md E (ss_facts ss) DKEEP [r] q _ i HMR HG HSA Hck Hq Hi).
  exists r. split; [left; reflexivity|]. rewrite Hqa. exact Ha.
- destruct (r_base r) as [nb|] eqn:Hb; [|discriminate].
  destruct (blk_size gb nb) as [sz|] eqn:Hbs; [|discriminate].
  apply andb_prop in Hro as [R1 R2]. apply Z.leb_le in R1. apply Z.leb_le in R2.
  pose proof (blk_size_In _ _ _ Hbs) as Hin.
  destruct (HH1 nb sz Hin) as (_ & Hsz & pb & Hpb & Hpba).
  assert (Hne : pb <> q) by (intros ->; apply (H4 nb sz Hin); rewrite <- Hpba, <- Hqa; reflexivity).
  cbn [base_val] in Ha.
  apply (pblk_disj L A (ms_mem ms) md q _ pb sz (bv_unsigned (ew E A_PIN) + i) HMR Hq Hpb (fun X => Hne (eq_sym X)));
    [rewrite Hqa; lia | rewrite Hpba; lia].
Qed.

(* a run keeps the payload: its frame *)
Lemma pay_run : forall E ss ms md L A gb k m', Inv API E ss ms md L A gb k -> PayloadInv E L A (ms_mem ms) gb ->
  wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) = true -> frame_of E (ss_mem ss) (ms_mem ms) m' ->
  PayloadInv E L A m' gb.
Proof.
intros E ss ms md L A gb k m' HI HP Hwr Hfr. apply (pay_frame E L A (ms_mem ms) m' gb HP).
intros i Hi. pose proof HI as (_ & _ & HMR & _).
destruct (pay_blk E L A (ms_mem ms) md gb HP HMR) as (q & Hq & Hqa & Hlo & Hhi).
pose proof YM05.alloc_ceiling_val as ACV.
unfold mbyte. rewrite (frame_at E (ss_mem ss) (ms_mem ms) m' (bv_unsigned (ew E A_PIN) + i) Hfr ltac:(lia)); [reflexivity|].
exact (pay_not_wr E ss ms md L A gb k HI HP Hwr i Hi).
Qed.

(* a memset / memcpy into a ghost block *)
Lemma pay_blkw : forall E L A m m' md gb k nq sz, PayloadInv E L A m gb -> HeapInv E L A gb k -> MR L A m md ->
  In (nq, sz) gb ->
  (forall x : word, ~ (bv_unsigned (ew E nq) <= bv_unsigned x < bv_unsigned (ew E nq) + sz) -> m' x = m x) ->
  PayloadInv E L A m' gb.
Proof.
intros E L A m m' md gb k nq sz HP (HH1 & _) HMR Hin Hm.
apply (pay_frame E L A m m' gb HP). intros i Hi.
destruct (pay_blk E L A m md gb HP HMR) as (q & Hq & Hqa & Hlo & Hhi).
destruct HP as (_ & _ & _ & _ & H4).
destruct (HH1 nq sz Hin) as (_ & Hsz & pb & Hpb & Hpba).
assert (Hne : pb <> q) by (intros ->; apply (H4 nq sz Hin); rewrite <- Hpba, <- Hqa; reflexivity).
pose proof YM05.alloc_ceiling_val as ACV.
unfold mbyte. rewrite (Hm (Z_to_bv 64 (bv_unsigned (ew E A_PIN) + i))); [reflexivity|]. rewrite u64_id by lia. intros X.
apply (pblk_disj L A m md q _ pb sz (bv_unsigned (ew E A_PIN) + i) HMR Hq Hpb (fun Y => Hne (eq_sym Y)));
  [rewrite Hqa; lia | rewrite Hpba; lia].
Qed.
Lemma pay_wfr : forall E E' L A m m' md gb k rs rs', PayloadInv E L A m gb -> HeapInv E L A gb k -> MR L A m md ->
  wfr E gb rs E' rs' m m' -> PayloadInv E L A m' gb.
Proof.
intros E E' L A m m' md gb k rs rs' HP HH HMR (nq & sz & Hin & Hm & _).
exact (pay_blkw E L A m m' md gb k nq sz HP HH HMR Hin Hm).
Qed.

(* an allocator call that returns a new block q *)
Lemma pay_new : forall E E' L A m md gb L' A' m' md' b1 b2 q n anew,
  PayloadInv E L A m gb -> MR L A m md -> MR L' A' m' md' -> WF A' ->
  user_blocks A' = b1 ++ (q, n) :: b2 -> user_blocks A = b1 ++ b2 ->
  (forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
  (forall p sz i, In (p, sz) (user_blocks A) -> 0 <= i < sz ->
     mbyte zsegs m' (ptr_addr L p + i) = mbyte zsegs m (ptr_addr L p + i)) ->
  ew E' A_PIN = ew E A_PIN -> ew E' A_PN = ew E A_PN -> ed E' = ed E ->
  (forall a s, In (a, s) gb -> ew E' a = ew E a) ->
  bv_unsigned (ew E' anew) = ptr_addr L' q -> 0 < n ->
  PayloadInv E' L' A' m' ((anew, n) :: gb).
Proof.
intros E E' L A m md gb L' A' m' md' b1 b2 q n anew HP HMR HMR' HW' Hb1 Hb2 Hkeep Hby E10 E11 Ed Hgb Hnew Hn.
pose proof HP as (H0 & H1 & (q0 & Hq0 & Hq0a) & H3 & H4).
destruct (Hkeep q0 _ Hq0) as (Hq0' & Hq0a').
assert (Hne : q <> q0).
{ intros ->. pose proof (user_block_ptrs_NoDup A' HW') as ND. rewrite Hb1 in ND. apply (notin_split b1 b2 q0 n ND).
  rewrite <- Hb2. apply in_map_iff. exists (q0, bv_unsigned (ew E A_PN)). split; [reflexivity | exact Hq0]. }
assert (Hqin : In (q, n) (user_blocks A')) by (rewrite Hb1; apply in_or_app; right; left; reflexivity).
unfold PayloadInv. rewrite E10, E11, Ed.
split; [exact H0|]. split; [exact H1|]. split; [exists q0; split; [exact Hq0'|]; rewrite Hq0a'; exact Hq0a|].
split.
- intros i Hi. rewrite <- Hq0a. rewrite (Hby q0 _ i Hq0 Hi). rewrite Hq0a. exact (H3 i Hi).
- intros a s [Ha|Ha].
  + injection Ha as <- <-. rewrite Hnew, <- Hq0a, <- Hq0a'. intros X.
    apply (pblk_disj L' A' m' md' q n q0 _ (ptr_addr L' q) HMR' Hqin Hq0' Hne); [lia|]. rewrite <- X. lia.
  + rewrite (Hgb a s Ha). exact (H4 a s Ha).
Qed.

(* free of a ghost block *)
Lemma pay_free : forall E E' L A m md gb L' A' m' kb pf nf,
  PayloadInv E L A m gb -> MR L A m md ->
  In (kb, nf) gb -> In (pf, nf) (user_blocks A) -> ptr_addr L pf = bv_unsigned (ew E kb) ->
  (forall q sz, In (q, sz) (user_blocks A) -> q <> pf -> In (q, sz) (user_blocks A') /\ ptr_addr L' q = ptr_addr L q) ->
  (forall q sz i, In (q, sz) (user_blocks A) -> q <> pf -> 0 <= i < sz ->
     mbyte zsegs m' (ptr_addr L q + i) = mbyte zsegs m (ptr_addr L q + i)) ->
  ew E' A_PIN = ew E A_PIN -> ew E' A_PN = ew E A_PN -> ed E' = ed E ->
  (forall a s, In (a, s) gb -> ew E' a = ew E a) ->
  PayloadInv E' L' A' m' (drop_gb kb gb).
Proof.
intros E E' L A m md gb L' A' m' kb pf nf HP HMR Hkb Hpf Hpfa Hkeep Hby E10 E11 Ed Hgb.
pose proof HP as (H0 & H1 & (q0 & Hq0 & Hq0a) & H3 & H4).
assert (Hne : q0 <> pf) by (intros ->; apply (H4 kb nf Hkb); rewrite <- Hpfa, <- Hq0a; reflexivity).
destruct (Hkeep q0 _ Hq0 Hne) as (Hq0' & Hq0a').
unfold PayloadInv. rewrite E10, E11, Ed.
split; [exact H0|]. split; [exact H1|]. split; [exists q0; split; [exact Hq0'|]; rewrite Hq0a'; exact Hq0a|].
split.
- intros i Hi. rewrite <- Hq0a. rewrite (Hby q0 _ i Hq0 Hne Hi). rewrite Hq0a. exact (H3 i Hi).
- intros a s Ha. unfold drop_gb in Ha. apply filter_In in Ha as [Ha _]. rewrite (Hgb a s Ha). exact (H4 a s Ha).
Qed.

(* the scan's entry: the payload as the data extent [p, p+n) of stream 0 *)
Lemma all_disj_F : forall E x l, all_disjoint E x l -> Forall (extent_disjoint E x) l.
Proof. intros E x l. induction l as [|y t IH]; cbn; [constructor|]. intros [H1 H2]. constructor; [exact H1 | exact (IH H2)]. Qed.
Theorem ext_enter_pl_ok : forall E ss ms md L A gb k fl, Inv API E ss ms md L A gb k -> PayloadInv E L A (ms_mem ms) gb ->
  block_sep_check B (ss_facts ss) gb (ss_mem ss) = true -> st_okB zsegs E (ext_enter_pl fl ss) ms.
Proof.
intros E ss ms md L A gb k fl HI HP Hsep.
pose proof HI as (HS & HSA & HMR & HW & HB & HH1 & HH2 & HH3).
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & HM & HG).
destruct (pay_blk E L A (ms_mem ms) md gb HP HMR) as (q & Hq & Hqa & Hlo & Hhi).
pose proof HP as (H0 & H1 & _ & H3 & H4).
pose proof YM05.alloc_ceiling_val as ACV.
assert (HM2 : mem_ok zsegs E (ms_mem ms) (block_region A_PIN (bv_unsigned (ew E A_PN)) [] :: ss_mem ss)).
{ apply (mem_ok_add_block B MR LAWS AX E (ms_mem ms) (ss_mem ss) (ss_facts ss) L A md q _ A_PIN gb []);
    try assumption; try lia.
  - discriminate.
  - intros kb sz Hin. destruct (HH1 kb sz Hin) as (_ & _ & pb & Hpb & Hpba). exists pb. split; [exact Hpb|].
    split; [exact Hpba|]. intros ->. apply (H4 kb sz Hin). rewrite <- Hpba, <- Hqa. reflexivity.
  - constructor.
  - reflexivity. }
destruct HM2 as (_ & _ & Hpd). cbn [pairwise_disjoint] in Hpd. destruct Hpd as [Had _].
pose proof (all_disj_F _ _ _ Had) as Hdis.
unfold ext_enter_pl. split; [exact (st_okF_X zsegs E ss ms HS)|].
split; [| split; constructor].
constructor; [|constructor].
unfold xdata_ok, xd_pl. cbn [xd_lo xd_hi xd_s xd_d bss bx_e sx_ss bxx sx_x xs_rs xnil].
assert (L2 : lden E ([A_PIN; A_PN], 0) = bv_unsigned (ew E A_PIN) + bv_unsigned (ew E A_PN))
  by (unfold lden; cbn [asum fst snd]; unfold uat; lia).
rewrite !lden1, L2.
split; [lia|]. split; [lia|]. split; [lia|]. split.
- intros a Ha. unfold in_d in Ha. cbn [xd_lo xd_hi] in Ha. rewrite lden1, L2 in Ha.
  rewrite ?Z.add_0_r.
  pose proof (H3 (a - bv_unsigned (ew E A_PIN)) ltac:(lia)) as Hb.
  replace (bv_unsigned (ew E A_PIN) + (a - bv_unsigned (ew E A_PIN))) with a in Hb by lia.
  destruct (nth_error (ed E 0) (Z.to_nat (a - bv_unsigned (ew E A_PIN)))) as [b|] eqn:Hn.
  + exists b. split; [reflexivity | exact Hb].
  + exfalso. apply nth_error_None in Hn. lia.
- split; [|constructor].
  rewrite Forall_forall in Hdis |- *. intros r Hr. pose proof (Hdis r Hr) as D. unfold extent_disjoint, block_region in D.
  cbn [r_base r_lo r_hi base_val] in D. unfold dr_disj. cbn [xd_lo xd_hi]. rewrite lden1, L2. lia.
Qed.

(* ---------- the memcpy site with the payload as a possible source ---------- *)
Lemma src_ofP_cases : forall G gs v sc, src_ofP G gs v = Some sc ->
  src_of G gs v = Some sc \/ (exists b, src_blk G v A_PIN (SOff A_PN 0) = Some b /\ sc = M6Blk b).
Proof.
intros G gs v sc H. unfold src_ofP, addr_srcP in H. unfold src_of.
destruct (lin_nf v) as [[[|a l] c]|]; try (left; exact H);
destruct (addr_src G gs v) as [b|]; try (left; exact H);
destruct (src_blk G v A_PIN (SOff A_PN 0)) as [b|]; try discriminate; injection H as <-; right; exists b; auto.
Qed.
Lemma src_blk_shape : forall G v n s b, src_blk G v n s = Some b -> ba_n b = n /\ ba_s b = s /\ ba_lin b = false.
Proof.
intros G v n s b H. unfold src_blk in H. destruct (rng6 G s) as [[l h]|]; [|discriminate].
destruct (h <? 2 ^ 62); [|discriminate]. destruct (lin_sum_le G _ _ _); [|discriminate].
destruct (lin_sum_le G _ _ _); [|discriminate]. injection H as <-. cbn. auto.
Qed.

Theorem MCP_sitef : forall N E s1 ms1 md L A gs k m T,
Inv API E s1 ms1 md L A (gbx E gs) k -> PayloadInv E L A (ms_mem ms1) (gbx E gs) ->
mcP_hints N s1 gs = Some m -> mcP_check s1 gs m k = true ->
(forall E' ms', env_agree k E E' -> Inv API E' (wpost s1 (c_ra m) k memcpy_clob (gbL (ss_facts s1) gs) (ci_nq (mc6_ci s1 m))
     (ci_qsz (mc6_ci s1 m)) (mc_chunks s1 (mc6_ci s1 m))) ms' md L A (gbx E gs) (k + KSTEP) ->
   wfr E (gbx E gs) (ss_mem s1) E' (ss_mem (wpost s1 (c_ra m) k memcpy_clob (gbL (ss_facts s1) gs) (ci_nq (mc6_ci s1 m))
     (ci_qsz (mc6_ci s1 m)) (mc_chunks s1 (mc6_ci s1 m)))) (ms_mem ms1) (ms_mem ms') ->
   realizes zsegs (mkCfg ms' md) T) ->
realizes zsegs (mkCfg ms1 md) T.
Proof.
intros N E s1 ms1 md L A gs k m T HI HP Hm Hck0 HK.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.mcP_check in Hck0. apply andb_prop in Hck0 as [Hck Hdn]. apply negb_true_iff in Hdn. apply Nat.eqb_neq in Hdn.
pose proof Hm as Hm0. unfold mcP_hints in Hm0.
destruct (lit_of (sr_get (ss_regs s1) 1)) as [ra|] eqn:Hra; [|discriminate].
destruct (addr_blk6 (ss_facts s1) gs (sr_get (ss_regs s1) 10)) as [ba|] eqn:Hab; [|discriminate].
destruct (rngV N (ss_facts s1) (sr_get (ss_regs s1) 12)) as [[plo phi]|] eqn:Hli; [|discriminate].
destruct (src_ofP (ss_facts s1) gs (sr_get (ss_regs s1) 11)) as [sc|] eqn:Hsc; [|discriminate].
destruct (src_ofP_cases _ _ _ _ Hsc) as [Hso|(b & Hsb & ->)].
{ (* the source as before *)
  apply (MCV_sitef API AX N E s1 ms1 md L A gs k m T HI); [| exact Hck | exact HK].
  unfold mcV_hints. rewrite Hra, Hab, Hli, Hso. exact Hm0. }
(* the source is the payload block *)
injection Hm0 as <-. unfold mc6_ci, mc_chunks in *. cbn [c_ra c_ba c_plo c_phi c_src ci_nq ci_qsz ci_olo ci_ohi ci_plo ci_phi] in *.
pose proof HI as (HS & HSA & HMR & HW & HB & HH1 & HH2 & HH3).
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & HM1 & HG).
set (G := ss_facts s1) in *.
destruct (addr_blk6_sound E G gs _ ba HG Hab) as (Hg & o & Ho & HU10 & Hlin).
destruct (blk_of_gs API E s1 ms1 md L A gs k _ _ HI Hg) as (q & Hbq & Hq & Hqa & Hqsz & Hq4 & Hqc & Hnk).
pose proof YM05.alloc_ceiling_val as ACV.
pose proof (rngV_sound E N G (sr_get (ss_regs s1) 12) plo phi HG Hli) as Hpl.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.mcV_check in Hck. cbn [ci_nq ci_qsz ci_olo ci_ohi ci_plo ci_phi c_ra c_ba c_plo c_phi c_src] in Hck.
apply andb_prop in Hck as [Hck Hsrc]. apply andb_prop in Hck as [Hck Hwc]. apply andb_prop in Hck as [Hfit Hp0].
apply Z.ltb_lt in Hp0.
destruct (fitsV_sound E G gs _ ba _ o HG Hg Ho Hlin HU10 ltac:(rewrite <- Hqa; lia) Hfit) as (Hbl & Ho0 & Hfit').
set (pl := U E (sr_get (ss_regs s1) 12)) in *.
pose proof (lo_of_le E G (ba_s ba) HG) as Hlo. pose proof (lo_of_nonneg G (ba_s ba)) as Hlo0.
assert (G12 : getr (ms_regs ms1) 12%bv = Z_to_bv 64 pl) by exact (reg_U E s1 ms1 12%bv HS).
repeat rewrite andb_true_iff in Hsrc. destruct Hsrc as ((Hm0 & Hne) & Hfs).
apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
destruct (src_blk_shape _ _ _ _ _ Hsb) as (Hbn & Hbs & Hbl0).
set (gs' := (A_PIN, SOff A_PN 0) :: gs).
assert (Hgs' : gsz gs' A_PIN = Some (SOff A_PN 0)) by reflexivity.
assert (Hsf : src_find G gs' (sr_get (ss_regs s1) 11) [(A_PIN, SOff A_PN 0)] = Some b)
  by (cbn [src_find fst snd]; rewrite Hgs'; rewrite Hsb; reflexivity).
destruct (src_find_sound E G gs' _ _ b HG Hsf) as (Hgs & os & Hos & HU11 & Hlins).
destruct (pay_blk E L A (ms_mem ms1) md (gbx E gs) HP HMR) as (ps & Hps & Hpsa & Hplo & Hphi).
assert (Hsz : U E (ba_s b) = bv_unsigned (ew E A_PN)) by (rewrite Hbs; apply U_atom0).
rewrite Hbn in HU11, Hgs.
destruct (fitsV_sound E G gs' _ b _ os HG ltac:(rewrite Hbn; exact Hgs) Hos Hlins ltac:(rewrite Hbn; exact HU11)
  ltac:(rewrite Hbn, Hsz; lia) Hfs) as (_ & Hos0 & Hfs').
rewrite Hsz in Hfs'.
pose proof Hm0 as Hm0'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check in Hm0'. repeat rewrite andb_true_iff in Hm0'.
destruct Hm0' as (((_ & H10) & _) & _). apply sv_eqb_eq in H10. cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre with_mem ss_regs] in H10.
assert (E10 : U E (sr_get (ss_regs s1) 10) = ptr_addr L q).
{ unfold U. rewrite H10, denot_off0. symmetry. exact Hqa. }
assert (Ho00 : o = 0).
{ rewrite E10, <- Hqa in HU10. unfold M64 in HU10. rewrite Z.mod_small in HU10 by lia. lia. }
subst o.
assert (Hqps : q <> ps).
{ intros ->. destruct HP as (_ & _ & _ & _ & H4). apply (H4 (ba_n ba) (U E (ba_s ba)) (blk_size_In _ _ _ Hbq)).
  rewrite <- Hqa, <- Hpsa. reflexivity. }
assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 (ptr_addr L q)) by (rewrite (reg_U E s1 ms1 10%bv HS), E10; reflexivity).
assert (G11 : getr (ms_regs ms1) 11%bv = Z_to_bv 64 (ptr_addr L ps + os)).
{ rewrite (reg_U E s1 ms1 11%bv HS), HU11, <- Hpsa. f_equal. unfold M64. apply Z.mod_small. lia. }
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.src0_memcpy_site native_image_ctx) (fp_of ms1) rc API AX E (wpre s1) ms1 md L A q (U E (ba_s ba)) pl ps (bv_unsigned (ew E A_PN))
  (ptr_addr L ps + os) (ba_n ba) k ra T
  (wpre_ok E s1 ms1 HS) HSA Hm0 HMR Hq Hps Hqps G10 G11 ltac:(lia) ltac:(lia) G12 ltac:(lia) ltac:(lia)).
intros ms' HS' HMR' Hout _.
apply (HK (havoc E k (map (getr (ms_regs ms')) memcpy_clob)) ms' (env_agree_havoc E k _)).
2:{ apply (wfr_wpost E _ (gbx E gs) s1 ra k memcpy_clob _ (ba_n ba) _ _ (ms_mem ms1) (ms_mem ms') (U E (ba_s ba))
      (env_agree_havoc E k _) (wpost_check_mem _ _ _ _ _ _ Hwc) (blk_size_In _ _ _ Hbq) Hnk Hlo).
    intros x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply Hout; [apply bv_unsigned_in_range|].
    intros Hd. apply Hx. lia. }
exact (WB6_post API AX E s1 ms1 md L A (gbx E gs) (gbL G gs) k (k + KSTEP) ra memcpy_clob (ba_n ba) (U E (ba_s ba))
  (lo_of G (ba_s ba)) q (ba_lo ba) (ba_hi ba + phi) []
  _ ms' (ptr_addr L q) pl HI (gbL_le E G gs HG) Hbq Hq Hqa ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hwc
  (env_agree_havoc E k _) ltac:(lia) HS' HMR' Hout (Forall_nil _)).
Qed.
End m.
Print Assumptions MCP_sitef. Print Assumptions ext_enter_pl_ok.

End NativeWorldImage.
