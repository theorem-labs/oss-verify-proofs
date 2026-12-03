(*            (shared C5               , rules               ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (inflate() G6, the final assembly,           ): A_infwStmt.inflate_stmtA with every case proved,
   from A_infwTop's split (g-residue) and A_infwHtop's (H4):
   - hp = 0: case R (A_infwRtop.inflate_R_ok), case S (A_infwStop.inflate_S_ok), case W (A_infwWtop.inflate_W_ok);
   - hp <> 0: H-R (A_infwHRtop.inflate_HR_ok), H-S (A_infwHStop.inflate_HS_ok), H-W (A_infwHWtop.inflate_HW_ok;
     r1, g-residue's              CHW is gone).
   The other Section hypotheses are the union of the case tops', in the crc tables' T-form (                 (1)):
   - callees: HSM0 (mmap-port's stack_malloc_occ6a), LOOPT / LOOPHT (the J6A loops, InflLoopT6a.inf_loop_simAT /
     InflHdLoopAT.hloop_simAT from the T-form arms), ADLER / CRC (       ), MC (__asan_memcpy), UWW / UWF
     (pc-inflate's updatewindow);
   - the model: DISPATCH / ENTRYC / PADC (J6U,       ), MSGV (U's MR);
   - heap laws: FREL, FFA, FSH, FBLK, FHB (A_infwRtop's / A_infwHRtop's comments name their instances);
   - ACI_INF: inflate's tables in the client image (case W's UWC socket). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState HarnessFacts Prog InflateInvC
  InflateInvW InflateInvCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflCallC InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_LvR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflLoopTH6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflHdLoopATH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_updwinStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwK. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHWStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwTop. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHtop. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwRtop. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwStop. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwWtop. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHRtop. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHStop. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHWtop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
Import -(notations) ZIface InflateState.
#[local] Set Keyed Unification.   (*               r2:     ;        's AsanW/AInstanceF set it Global (l.21), its r2 edition is local *)
Open Scope Z_scope.

Section All.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  (* the callees *)
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  (* rH: the loop with G4's heap fact read through *)
  Hypothesis LOOPTH : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState,
    @InflLoopTH6a.loop_stmtATH fx (A_infwHPA.HPI AI).
  Hypothesis LOOPHTH : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState,
    @InflHdLoopATH.hloop_stmtATH fx (A_infwHPA.HPI AI).
  Hypothesis ADLER : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState, @InflA_LvR5a.adler32_run6aF_any fx.
  Hypothesis CRC : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState, @Ck6aStmtF.crc32_run6aF fx.
  Hypothesis MC : CalleeR6a.asan_memcpy_run6aR.
  Hypothesis UWW : A_updwinStmt.auwA_enterW.
  Hypothesis UWF : A_updwinStmt.auwA_from_win.
  (* the model *)
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : InflCallC.entryc_stmt.
  Hypothesis PADC : InflCallC.padc_stmt.
  Hypothesis MSGV : forall (ans : option (Prog.blk * (Z -> Z))) (s : inflate_state) (zc : ZCall) (fl : Z),
    InflateInvC.UIc s -> InflateInvW.WCL s -> InflateInvCall.zcall_ok zc ->
    (zs_msg (zc_strm zc) = MSG_NULL \/ 10 <= zs_msg (zc_strm zc) <= 27) ->
    zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) = MSG_NULL
    \/ 10 <= zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) <= 27.
  (* the heap laws *)
  Hypothesis FREL : FrameA.fake_release_a AHEAPa.
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.
  Hypothesis FSH : A_infwX5.frame_sh_aX AI.
  Hypothesis FBLK : A_infwK.frame_blk_aX AI.
  Hypothesis FGEO : FrameShA.frame_geo_a AI.
  Hypothesis FHB : FrameShA.frame_hb_a AI.
  (* case W's socket *)
  Hypothesis ACI_INF : exists iv, In iv CI /\ fst iv <= InflCtx6a.IA_ORDER /\ InflCtx6a.IA_DISTFIX + 128 <= snd iv.
  Theorem inflate_all_okA : A_infwStmt.inflate_stmtA AI RESV.
  Proof.
    apply A_infwTop.inflate_okA.
    - apply A_infwRtop.inflate_R_ok; assumption.
    - apply A_infwStop.inflate_S_ok; assumption.
    - apply A_infwWtop.inflate_W_ok; assumption.
    - apply A_infwHtop.inflate_H_okA.
      + apply A_infwHRtop.inflate_HR_ok; assumption.
      + apply A_infwHStop.inflate_HS_ok; assumption.
      + apply A_infwHWtop.inflate_HW_ok; assumption.
  Qed.
End All.
