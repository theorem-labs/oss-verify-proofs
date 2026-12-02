(*                      (                     ;                  ,                                    ): D17b/DUA/Tr2/Zi/
   A_infwStop.v = the r2 ASan edition of         (     )                          (replay-free by grep -c), made by           's
                 (relabel log: -) +              ({'from': 11, 'qual': 3});                 none. BYTECMP: inflate's ASan code is
   RELOC-UB vs 11-15, "carries by sym+off". No statement or proof line changed. The 11-15 header follows. *)
(* g-residue (inflate() G6 case S, the assembly,           ): A_infwSStmt.inflate_S_stmtA from its pieces, as
   A_infwRtop does for case R: the case S entry bridge A_isentP.infw_entrySA_ok, EXT = A_infwX.infw_exit_ok, the machine
   half A_infwJSp.infw_js_ok, the DSL half A_infwS.inflate_S_A. The Section hypotheses are case R's minus the loop's
   callees (the loop does not run): HSM0; the model's ENTRYC / PADC / MSGV; the heap laws FREL / FFA / FSH / FBLK
   (A_infwRtop's comment names their instances). HD0 is        's A_infwHd0.inflate_hm_hd0. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameOccA FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState InflateHead HarnessFacts Prog InflateInvC InflateInvW InflateInvCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwSStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwJSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isentP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwK. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zi Require A_infwHd0.
Import -(notations) ZIface InflateState.
Open Scope Z_scope.

Section Stop.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable RESV : list (Z * Z).
  (* the callee *)
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  (* the model *)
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

  Theorem inflate_S_ok : A_infwSStmt.inflate_S_stmtA AI RESV.
  Proof.
    apply A_infwS.inflate_S_A; [| exact A_infwHd0.inflate_hm_hd0].
    apply A_infwJSp.infw_js_ok; try assumption.
    - exact (A_isentP.infw_entrySA_ok AI RESV FFA).
    - apply A_infwX.infw_exit_ok; assumption.
  Qed.
End Stop.
