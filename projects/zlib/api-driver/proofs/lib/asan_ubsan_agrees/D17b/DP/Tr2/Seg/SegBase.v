(*                       (api r2          PLAIN, lps         ): D17b/DP/Tr2/Seg/SegBase.v = the shared head of the r2
   target_run segment statements: the imports and the pure helpers of the 11-15 D17b/DP/Sp/PSpFrags.v (lines 37-59,
   unchanged) over the r2 vocabulary (Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/PSpInv). Written by                       *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** ** Pure D-state functions the silent fragments are stated against (each = the body of the kit's [pureD]/[modify]) *)
(** dsl_frame_hdr: (raw, d with op_off/pc/fe set) — [frame_hdrD = pureD hdr_d] *)
Definition hdr_d (d : DS) : Z * DS :=
  let '(raw, pc', fe') := hdrZ (d_prog d) (d_pc d) in (raw, sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe').
(** the loop head's work after the header: nbits := 0, budget++ *)
Definition l0_d (d : DS) : Z * DS := let '(raw, d1) := hdr_d d in (raw, sd_budget (sd_nbits d1 0) (d_budget d1 + 1)).
(** the accounting block: gs's [SpinePure.account_fun] ([accountD_eq : accountD opn r = modify (account_fun opn r)]) *)

Lemma frame_hdrD_eq : @frame_hdrD PState bptr DslZlib.zt DslZlib.zobj = pureD hdr_d.
Proof. reflexivity. Qed.
(** ** Numeric headroom the spine's own increments need (the glue's loop invariant implies them) *)
Definition vroom (d : DS) : Prop :=
  d_n_chk d + 2^28 < 2^63 /\ d_n_fail d + 2^28 < 2^63 /\ d_out_bytes d + 2^28 < 2^63 /\ d_budget d < 2^62 /\ d_steps d < 2^62.

(** ** The context facts every fragment may use (rl proves [spctx_ok] once in frag_T_proofP) — su's text *)
Definition spctx_ok {rc : runConstT} (F : actxP) (K : spconst) : Prop :=
  pactx_ok F
  /\ blk_addr (ac_buf F) < ac_cfg F /\ ac_cfg F + zlength (k_cfg K) <= ac_pay F
  /\ ac_pay F + zlength (k_prog K) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
  /\ blk_size (ac_buf F) <= 2^26
  /\ Forall (fun b => 0 <= b < 256) (k_prog K) /\ Forall (fun b => 0 <= b < 256) (k_cfg K)
  /\ 1 <= k_repeats K <= 4
  /\ (k_step_max K = 1024 \/ k_step_max K = 4096 \/ k_step_max K = 16384 \/ k_step_max K = 65536).
