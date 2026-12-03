(*                        target_run segment P_S02_R (api r2          PLAIN, pin            , lps         ), FIXED STATEMENT.
   entry target_run+0x1a0; exit target_run+0x39c (loop head) or target_run+0x3c84 (empty payload, through +0x3c00); 129 instructions (                  ).
   The 11-15 statement of this fragment (D17b/DP/Sp/PSpFrags.v) over the r2 vocabulary (Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/PSpInv).
   r2 changes in this text: set_rep over the two-flag pslots; registers through the r2 lregsP / hregsP. Every 11-15 address in a comment is blanked.
   Plan:                                    Prove it in a SEPARATE file (P_S02_R_proof.v); never edit this one. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section Frags.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation KILL := (z_killD zkill_def zkill_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).


  (* =================================================================== *)
  (** *** R: repeat initialisation + dsl_begin, (an 11-15 address) -> first loop test; writes rep into the band (ps_rep); a0 = the loop test's flag *)
  (* =================================================================== *)
  Definition set_rep (s : pslots) (rep : Z) : pslots := PSL (ps_af s) rep.

  Definition frag_R_stmtP : Prop :=
    forall (F : actxP) (K : spconst) (d : DS) (st : PState) (m : mem) (s : pslots) (sv : svregs) (rep : Z)
           (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_ok F K -> RepHeadP F d st m -> spriv F s sv m -> slots_inv F K s ->
      d_prog d = k_prog K -> d_cfg d = k_cfg K -> d_arena d = [] ->
      vm_wf (fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                          (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) ->
      0 <= rep < 2^64 -> frm0 fc ->
      implM psegs (rinitD TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K) d) st
        (fun r st' ms' => exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (lregsP F y1 y5 y6 y7 y8 y9 (wz (Z.b2z (0 <? zlength (k_prog K)))) y11 y12 y13 y14 y15 y16 y17 y18
                               (if 0 <? zlength (k_prog K) then x19 else wz 16) y28 y29 y30 y31)
                      FR' (wz (if 0 <? zlength (k_prog K) then P_LOOP_HEAD else P_TD_HEAD)) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ BegunP hp F (snd r) st' m' /\ spriv F (set_rep s rep) sv m' /\ presP F (winF F) m m')
        (MS (hregsP F rep x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31) FR (wz P_REPEAT_HEAD) fc None m (seg_rom psegs)).
End Frags.
