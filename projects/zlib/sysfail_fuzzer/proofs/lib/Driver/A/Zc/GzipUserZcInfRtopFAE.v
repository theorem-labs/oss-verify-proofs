(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA GzipOutputCtxA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputTableInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA FrameA CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InflateHead HarnessFacts Prog InflateInvC InflateInvW InflateInvCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC InflInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputCtxA GzipOutputLvR5aA InflArmT6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflLoopTH6a InflHdLoopATH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_infwHPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_updwinStmt A_infwX5 A_infwK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcHpA ZcInfRStmtHA ZcInfRA ZcInfJRpA ZcInfXA ZcIentPA GzipUserZcInfRStmtAE GzipUserZcInfRFAE GzipUserZcInfJRpFAE GzipUserZcInfXFAE GzipUserZcIentPFA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
#[local] Set Keyed Unification.    
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).    
Import -(notations) ZIface InflateState.
Open Scope Z_scope.

Section Rtop.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Variable RESV : list (Z * Z).
   
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
   
  Hypothesis LOOPTH : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState,
    @GzipOutputTableInputA.native_loop fx (ZcHpA.HPZ AI).    
  Hypothesis ADLER : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @GzipOutputLvR5aA.adler32_run6aF_any fx.
  Hypothesis CRC : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @Ck6aStmtF.crc32_run6aF fx.
  Hypothesis MC : CalleeR6a.asan_memcpy_run6aR.
  Hypothesis UWW : A_updwinStmt.auwA_enterW.
  Hypothesis UWF : A_updwinStmt.auwA_from_win.
   
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : InflCallC.entryc_stmt.
  Hypothesis PADC : InflCallC.padc_stmt.
  Hypothesis MSGV : forall (ans : option (Prog.blk * (Z -> Z))) (s : inflate_state) (zc : ZCall) (fl : Z),
    InflateInvC.UIc s -> InflateInvW.WCL s -> InflateInvCall.zcall_ok zc ->
    (zs_msg (zc_strm zc) = MSG_NULL \/ 10 <= zs_msg (zc_strm zc) <= 27) ->
    zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) = MSG_NULL
    \/ 10 <= zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) <= 27.
   
  Hypothesis FREL : FrameA.fake_release_a AHEAPa.
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.
  Hypothesis FSH : A_infwX5.frame_sh_aX AI.
  Hypothesis FBLK : A_infwK.frame_blk_aX AI.
  Hypothesis FHB : FrameShA.frame_hb_a AI.
  Hypothesis FGEO : FrameShA.frame_geo_a AI.

  Theorem inflate_R_okZF : GzipUserZcInfRStmtAE.inflate_R_stmtZA AI RESV.
  Proof.
    apply GzipUserZcInfRFAE.inflate_R_ZA.
    apply GzipUserZcInfJRpFAE.infw_jrZA_ok; try assumption.
    - exact (GzipUserZcIentPFA.infw_entry2ZA_ok AI RESV FFA).
    - apply GzipUserZcInfXFAE.infw_exitZA_ok; assumption.
  Qed.
End Rtop.
