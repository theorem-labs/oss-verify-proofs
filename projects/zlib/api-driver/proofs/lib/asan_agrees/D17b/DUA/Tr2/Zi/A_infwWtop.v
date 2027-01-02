(* g-residue (inflate() G6 case W, the assembly,           ): A_infwWStmt.inflate_W_stmtA from its pieces, as
   A_infwRtop does for case R: the case W entry bridge A_iwentP.infw_entryWA_okA, the UWC socket's discharge (      's
   A_uwGDB.uwc_okA), and the composition A_infwWJ.inflate_W_A (cases G and D). What stays a Section hypothesis is
   case R's set minus MC / UWW / UWF (updatewindow runs inside the socket's discharge), plus the socket's ACI_INF:
   - callees: HSM0, LOOPT (the J6A loop in the crc tables' T-form, rT                        ), ADLER / CRC (       );
   - the model: DISPATCH / ENTRYC / PADC, MSGV;
   - heap laws: FREL, FFA, FSH, FBLK (A_infwRtop's comment names their instances);
   - ACI_INF: inflate's tables in the client image (A_uwGDB's one hypothesis). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameOccA FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState HarnessFacts Prog InflateInvC InflateInvW InflateInvCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflCallC InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflCtx6a InflA_LvR5a InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflLoopTH6a InflHdLoopATH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwWStmt A_infwWJ A_iwentP A_uwGDB A_infwX5 A_infwK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
#[local] Set Keyed Unification.   (*               inherited it from AsanW/AInstanceF (Global there, #[local] in its r2 edition         ), via A_infwHPA *)
Import -(notations) ZIface InflateState.
Import ListNotations.
Open Scope Z_scope.

Section Wtop.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  (* callees *)
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  (* rH: the loop with G4's heap fact read through *)
  Hypothesis LOOPTH : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState,
    @InflLoopTH6a.loop_stmtATH fx (A_infwHPA.HPI AI).
  Hypothesis ADLER : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState, @InflA_LvR5a.adler32_run6aF_any fx.
  Hypothesis CRC : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState, @Ck6aStmtF.crc32_run6aF fx.
  (* the model *)
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : InflCallC.entryc_stmt.
  Hypothesis PADC : InflCallC.padc_stmt.
  Hypothesis MSGV : forall (ans : option (Prog.blk * (Z -> Z))) (s : inflate_state) (zc : ZCall) (fl : Z),
    InflateInvC.UIc s -> InflateInvW.WCL s -> InflateInvCall.zcall_ok zc ->
    (zs_msg (zc_strm zc) = MSG_NULL \/ 10 <= zs_msg (zc_strm zc) <= 27) ->
    zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) = MSG_NULL
    \/ 10 <= zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) <= 27.
  (* heap laws *)
  Hypothesis FREL : FrameA.fake_release_a AHEAPa.
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.
  Hypothesis FSH : A_infwX5.frame_sh_aX AI.
  Hypothesis FBLK : A_infwK.frame_blk_aX AI.
  Hypothesis FHB : FrameShA.frame_hb_a AI.
  Hypothesis FGEO : FrameShA.frame_geo_a AI.
  (* the socket's discharge *)
  Hypothesis ACI_INF : exists iv, In iv CI /\ fst iv <= InflCtx6a.IA_ORDER /\ InflCtx6a.IA_DISTFIX + 128 <= snd iv.

  Theorem inflate_W_ok : A_infwWStmt.inflate_W_stmtA AI RESV.
  Proof.
    apply A_infwWJ.inflate_W_A; try assumption.
    - exact (A_iwentP.infw_entryWA_okA AI RESV FFA).
    - exact (A_uwGDB.uwc_okA AI RESV ACI_INF).
  Qed.
End Wtop.
