(*                              SITE inflateReset_siteP_r2 (        R3, R7,    ,    ,    ), from 11-15 D17b/DP/Sp/P_resetO0.v
   l.205-404 (the call through ZI_RESET0 : ZiStmt2DP.inflateReset_stmtP srep_inf, ZiStmt2DP.v l.246-275, a Hypothesis of the
   whole 11-15 arm at P_resetOW.v l.88; the LibRepP re-file of the slot by A_shrinkP.lu_shrinkP l.334-362; the invariant
   closed by A_closeXP.minvc_close_hookX l.392-399; the frame by PA_supd.presP_supd l.400; the D-state facts dinv_hook_R0 /
   mf_hook_R0 l.364-367), carried to r2 over the FREE librep / hp (R7: no librepP). Same form as          's
   inflatePrime_siteP_r2, with the model a HOOKED call (zlib 1.4's inflateReset may free the window): implM over
   ZHooksD.zliftD, and the D-state after the call [d1] is the model's (its block table and alloc counter may change: mf 2,
   as 11-15's MF4h).
   THE SITE: inflateReset(s) called from an inlined arm at sp = SPF (r2 arm 15: target_run+0x1748, ra target_run+0x174c)
   on the stream of a K_INF slot [slot] (a0 = the slot's address word as V holds it).
   Model: ZHooksD.zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d = ((ist', z', rc), d1)
   (= the which = 0 branch of the r2 op model sites/ops/Op15_r2.v and of the 11-15 ZArmsGen.op_inf_reset).
   POST (what the 11-15 arm held after its re-file, P_resetO0.v l.334-404): back at ra, a0 = rc (int), callee-saved kept;
   dinv d1, mf 2 d d1; the relation holds at the new memory for d1 with the slot re-filed as {K_INF, ZO_inf z' ist', hnv}
   (the model's ZArmsGen.hstore slot K_INF (ZO_inf z' ist') hnv), over the SAME V cell record [c]; everything at / above SPF
   outside V is unchanged (presP .. (winVP F)). Nothing stronger than the 11-15 facts at that point. Owner of the proof:        
   Use as a Section Hypothesis named inflateReset_siteP_r2 : inflateReset_siteP_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateSync.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Definition P_INFLATERESET_r2 : Z := AddrP.f_inflateReset.
(** schedule ticks an allocating inflate call consumes at most (11-15 ZiStmt2DP.ZI2_TICKS, l.68) *)
Definition ZI2_TICKS_r2 : Z := 2.

Section IResetSite.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Definition inflateReset_siteP_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state)
           (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d -> d_pc d <= d_fe d -> d_alloc_n d + ZI2_TICKS_r2 < 2^31 ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      implM psegs (ZHooksD.zliftD raw_malloc raw_free ZHooksD.req_fa ZHooksD.G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d1) := r in let '(ist', z', rcv) := res in
           exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
             ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz rcv) a1 a2 a3 a4 a5 a6 a7
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= rcv < 2^31
             /\ dinv d1 /\ mf 2 d d1
             /\ MemInvPc librep hp F
                  (sd_h d1 (set_nthN slot (d_h d1) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |})) st' m' c
             /\ presP F (winVP F) m m')
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) x11 x12
                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz P_INFLATERESET_r2) fc None m (seg_rom psegs)).
End IResetSite.
