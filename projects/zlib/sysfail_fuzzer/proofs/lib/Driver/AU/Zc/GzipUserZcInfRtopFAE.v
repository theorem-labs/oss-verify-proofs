(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTableInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InflateHead HarnessFacts Prog InflateInvC
  InflateInvW InflateInvCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC InflInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLvR5aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflArmT6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflLoopTH6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflHdLoopATH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwHPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_updwinStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHpA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfRStmtHA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfRA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfJRpA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfXA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcIentPA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcInfRStmtAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcInfRFAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcInfJRpFAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcInfXFAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcIentPFA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
Import -(notations) ZIface InflateState.
Open Scope Z_scope.

Section Rtop.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Variable RESV : list (Z * Z).
   
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
   
  Hypothesis LOOPTH : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState,
    @GzipOutputTableInputAU.native_loop fx (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI).    
  Hypothesis ADLER : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputLvR5aAU.adler32_run6aF_any fx.
  Hypothesis CRC : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.crc32_run6aF fx.
  Hypothesis MC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeR6a.asan_memcpy_run6aR.
  Hypothesis UWW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_updwinStmtS.auwA_enterW.
  Hypothesis UWF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_updwinStmtS.auwA_from_win.
   
  Hypothesis DISPATCH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.entryc_stmt.
  Hypothesis PADC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_stmt.
  Hypothesis MSGV : forall (ans : option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk * (Z -> Z))) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (zc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.ZCall) (fl : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvC.UIc s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvW.WCL s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvCall.zcall_ok zc ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zs_msg (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_strm zc) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_NULL \/ 10 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zs_msg (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_strm zc) <= 27) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zs_msg (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_strm (snd (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 ans s zc fl)))) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_NULL
    \/ 10 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zs_msg (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_strm (snd (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 ans s zc fl)))) <= 27.
   
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.
  Hypothesis FSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwX5.frame_sh_aX AI.
  Hypothesis FBLK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwK.frame_blk_aX AI.
  Hypothesis FHB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameShA.frame_hb_a AI.
  Hypothesis FGEO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameShA.frame_geo_a AI.

  Theorem inflate_R_okZF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipUserZcInfRStmtAE.inflate_R_stmtZA AI RESV.
  Proof using ADLER CRC DISPATCH ENTRYC FBLK FFA FGEO FHB FREL FSH HSM0 LOOPTH MC MSGV PADC UWF UWW.
    apply GzipUserZcInfRFAE.inflate_R_ZA.
    apply GzipUserZcInfJRpFAE.infw_jrZA_ok; try assumption.
    - exact (GzipUserZcIentPFA.infw_entry2ZA_ok AI RESV FFA).
    - apply GzipUserZcInfXFAE.infw_exitZA_ok; assumption.
  Qed.
End Rtop.
