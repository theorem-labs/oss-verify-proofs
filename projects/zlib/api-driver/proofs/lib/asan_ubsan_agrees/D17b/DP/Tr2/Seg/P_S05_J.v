(*                        target_run segment P_S05_J (api r2          PLAIN, pin            , lps         ), FIXED STATEMENT.
   entry target_run+0x3b30 (join); exit target_run+0x39c or target_run+0x3c84 (through +0x3c00); 8 instructions (                  ).
   The 11-15 statement of this fragment (D17b/DP/Sp/PSpFrags.v) over the r2 vocabulary (Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/PSpInv).
   r2 changes in this text: registers through the r2 lregsP. Every 11-15 address in a comment is blanked.
   Plan:                                    Prove it in a SEPARATE file (P_S05_J_proof.v); never edit this one. *)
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


  (** J: pc := frame_end, then the loop test on pc < prog_len; the "done" side runs through dsl_unreached's empty entry
      ([li s3,16], a0 = 0) to the teardown head *)
  Definition frag_J_stmtP : Prop :=
    forall (F : actxP) (K : spconst) (d : DS) (st : PState) (m : mem) (s : pslots) (sv : svregs)
           (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_ok F K -> MINV F d st m -> spriv F s sv m -> dconst K d ->
      evt psegs
        (fun ms' => exists (m' : mem),
             ms' = MS (lregsP F x1 x5 x6 x7 x8 x9 (wz (if d_fe d <? zlength (d_prog d) then 1 else 0)) (wz (d_fe d)) (wz (zlength (d_prog d)))
                              x13 x14 x15 x16 x17 x18 (if d_fe d <? zlength (d_prog d) then x19 else wz 16) x28 x29 x30 x31)
                      FR (wz (if d_fe d <? zlength (d_prog d) then P_LOOP_HEAD else P_TD_HEAD)) fc None m' (seg_rom psegs)
             /\ MINV F (sd_pc d (d_fe d)) st m' /\ spriv F s sv m' /\ presP F (winF F) m m')
        (MS (lregsP F x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31) FR (wz P_JOIN) fc None m (seg_rom psegs)).
End Frags.
