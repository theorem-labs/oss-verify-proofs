(*                        target_run segment P_S11_X (api r2          PLAIN, pin            , lps         ), FIXED STATEMENT.
   entry target_run+0x3dbc; exit ret (main's return address); 19 instructions (                  ).
   The 11-15 statement of this fragment (D17b/DP/Sp/PSpFrags.v) over the r2 vocabulary (Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/PSpInv).
   r2 changes in this text: r2 returns any_failed ? 3 : 0 (no status word); frame P_TR_FRAME. Every 11-15 address in a comment is blanked.
   Plan:                                    Prove it in a SEPARATE file (P_S11_X_proof.v); never edit this one. *)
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


  (** X: "return any_failed ? 3 : 0": restore the saved registers, release the frame, ret *)
  Definition frag_X_stmtP : Prop :=
    forall (F : actxP) (K : spconst) (d : DS) (st : PState) (m : mem) (s : pslots) (sv : svregs) (rep : Z) (any_failed : bool)
           (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_ok F K -> RepHeadP F d st m -> spriv F s sv m -> flags_slots s any_failed ->
      evt psegs
        (fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (errv : word) (bits : word),
             ms' = MS (mkR (sv1 sv) (wz (ac_sp F + P_TR_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (sv8 sv) (sv9 sv)
                           (wz (if any_failed then 3 else 0)) a1 a2 a3 a4 a5 a6 a7
                           (sv18 sv) (sv19 sv) (sv20 sv) (sv21 sv) (sv22 sv) (sv23 sv) (sv24 sv) (sv25 sv) (sv26 sv) (sv27 sv) t3 t4 t5 t6)
                      FR (ret_pc (sv1 sv)) fc None m' (seg_rom psegs)
             /\ mem_inv psegs m' /\ stk psegs m' (ac_lo F) (ac_sp F + P_TR_FRAME) /\ rw_cells psegs m' RERRNO [C4 errv]
             /\ rauxv_ok m' (ac_ab F) /\ RHEAP st (ac_lb F) m' /\ stdout_file m' (ps_so st)
             /\ rw_cells psegs m' (PAEF_BLOCK + 4) [C4 bits; C4 (wz (d_alloc_n d))]
             /\ presP F (winF F) m m')
        (MS (hregsP F rep x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31) FR (wz P_X) fc None m (seg_rom psegs)).
End Frags.
