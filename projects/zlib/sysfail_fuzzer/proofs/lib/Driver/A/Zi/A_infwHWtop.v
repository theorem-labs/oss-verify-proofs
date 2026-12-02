(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameFlagA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState HarnessFacts Prog InflateInvC
  InflateInvW InflateInvCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC InflInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflA_LvR5a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflArmT6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflLoopTH6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflHdLoopATH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_infwHPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_infwHWStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_infwHWJ. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_iwentHP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwGDB. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_infwK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
Import -(notations) ZIface InflateState.
Import ListNotations.
#[local] Set Keyed Unification.    
Open Scope Z_scope.

Section HWtop.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
   
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis LOOPHTH : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState,
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflHdLoopATH.hloop_stmtATH fx (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_infwHPA.HPI AI).
  Hypothesis ADLER : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflA_LvR5a.adler32_run6aF_any fx.
  Hypothesis CRC : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmtF.crc32_run6aF fx.
   
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : InflCallC.entryc_stmt.
  Hypothesis PADC : InflCallC.padc_stmt.
  Hypothesis MSGV : forall (ans : option (Prog.blk * (Z -> Z))) (s : inflate_state) (zc : ZCall) (fl : Z),
    InflateInvC.UIc s -> InflateInvW.WCL s -> InflateInvCall.zcall_ok zc ->
    (zs_msg (zc_strm zc) = MSG_NULL \/ 10 <= zs_msg (zc_strm zc) <= 27) ->
    zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) = MSG_NULL
    \/ 10 <= zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) <= 27.
   
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.FrameFlagA.fake_flag_a AI.
  Hypothesis FSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_infwX5.frame_sh_aX AI.
  Hypothesis FBLK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_infwK.frame_blk_aX AI.
  Hypothesis FGEO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.FrameShA.frame_geo_a AI.
  Hypothesis FHB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.FrameShA.frame_hb_a AI.
   
  Hypothesis ACI_INF : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.IA_ORDER /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.IA_DISTFIX + 128 <= snd iv.

  Theorem inflate_HW_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_infwHWStmt.inflate_HW_stmtA AI RESV.
  Proof.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_infwHWJ.inflate_HW_A; try assumption.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_iwentHP.infw_entryHWA_okA AI RESV FFA FHB).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_uwGDB.uwc_okA AI RESV ACI_INF).
  Qed.
End HWtop.
