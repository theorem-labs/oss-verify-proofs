(*                      (                     ;                  ,                                    ): D17b/DUA/Tr2/Zi/
   A_infwRtop.v = the r2 ASan edition of         (     )                          (replay-free by grep -c), made by           's
                 (relabel log: -) +              ({'from': 21, 'qual': 3});                 none. BYTECMP: inflate's ASan code is
   RELOC-UB vs 11-15, "carries by sym+off". No statement or proof line changed; one settings line added (    ): #[local] Set Keyed Unification, which         inherited from AsanW/AInstanceF (Global there, #[local] in its r2 edition         ). The 11-15 header follows. *)
(* g-residue (inflate() G6 case R, the assembly,           ): A_infwRStmt.inflate_R_stmtA from its pieces, with every
   bridge proved: ENT =        's A_ientP.infw_entry2A_okA (      ), EXT = A_infwX.infw_exit_ok, the machine half
   A_infwJRp.infw_jr_ok, the DSL half A_infwR.inflate_R_A. What stays a Section hypothesis is a callee contract, a
   model fact, or a heap law with a laid or proved instance:
   - callees: HSM0 (mmap-port's stack_malloc_occ6a), LOOPT (the J6A loop in the crc tables' T-form, rT: g-residue's
     InflLoopT6a.inf_loop_simAT from the T-form arms), ADLER / CRC (       ), MC
     (__asan_memcpy), UWW / UWF (pc-inflate's updatewindow);
   - the model: DISPATCH / ENTRYC / PADC (J6U,       ), MSGV (U's MR); HD0 (inflate_hm gives the record back at hp = 0)
     is        's A_infwHd0.inflate_hm_hd0 (r2, 11-01), no longer a hypothesis;
   - heap laws: FREL (FrameA.fake_release_a; laid instance DUA/FrameRelA.fake_release_AHI), FFA (FrameFlagA.fake_flag_a;
     laid instance fake_flag_AI_of), FSH and FBLK (         's FrameShA r2 frame_sh_a and frame_blk_a, spelled out in
     A_infwX5 / A_infwK; proved for the instance on set 16, frame_sh_AI_of / frame_blk_AI_of). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameOccA FrameA CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState InflateHead HarnessFacts Prog InflateInvC InflateInvW InflateInvCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflCallC InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflCtx6a InflA_LvR5a InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflLoopTH6a InflHdLoopATH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_updwinStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwRStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwJRp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwK. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_ientP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zi Require A_infwHd0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
Import -(notations) ZIface InflateState.
#[local] Set Keyed Unification.   (*                        's AsanW/AInstanceF set it Global; its r2 edition          sets it #[local] *)
Open Scope Z_scope.

Section Rtop.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable RESV : list (Z * Z).
  (* callees *)
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  (* rH: the loop with G4's heap fact read through *)
  Hypothesis LOOPTH : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState,
    @InflLoopTH6a.loop_stmtATH fx (A_infwHPA.HPI AI).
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
  (* heap laws *)
  Hypothesis FREL : FrameA.fake_release_a AHEAPa.
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.
  Hypothesis FSH : A_infwX5.frame_sh_aX AI.
  Hypothesis FBLK : A_infwK.frame_blk_aX AI.
  Hypothesis FHB : FrameShA.frame_hb_a AI.
  Hypothesis FGEO : FrameShA.frame_geo_a AI.

  Theorem inflate_R_ok : A_infwRStmt.inflate_R_stmtA AI RESV.
  Proof.
    apply A_infwR.inflate_R_A; [| exact A_infwHd0.inflate_hm_hd0].
    apply A_infwJRp.infw_jr_ok; try assumption.
    - exact (A_ientP.infw_entry2A_okA AI RESV FFA).
    - apply A_infwX.infw_exit_ok; assumption.
  Qed.
End Rtop.
