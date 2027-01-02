(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition P_RAW_MALLOC : Z := AddrPS.f_tramp_alloc_raw_malloc.

 
Definition zgrant {T H : Type} (d : dstate bptr T H) (p : bptr) (t : Z) : dstate bptr T H :=
  sd_arena_calls (sd_live (sd_arena d ((p, t) :: d_arena d)) (d_live d + t)) (N.succ (d_arena_calls d)).

 
Definition vwin_al (vA : Z) (a : Z) : Prop := vA + 176 <= a < vA + 192.

 
Definition ZINL_STACK_P : Z := RMALLOC_STACK.

Section ZinlRawO_r2.
  Context {rc : runConstT}.

   
  Definition zinl_malP (lo B sp n : Z) (st st' : PState) (LB : list block) (m m2 : mem) (p : bptr) (A : Z) (errv2 : word) : Prop :=
    mem_inv psegsS m2 /\ stk psegsS m2 lo sp /\ rw_cells psegsS m2 RERRNO [C4 errv2] /\ rauxv_ok m2 B
    /\ rheap_pres LB sp m m2 /\ ps_fa st' = ps_fa st /\ ps_so st' = ps_so st
    /\ rblock_range A (16 + n) /\ RHEAP st' ((p, A, 16 + n) :: LB) m2
    /\ (exists junk : list byte, rw_cells psegsS m2 A [CB (Z.to_nat (16 + n)) junk]).

   
  Definition zinl_mal_postO (x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo B sp n : Z) (d : DS) (st : PState) (LB : list block) (m : mem) : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m2 : mem) (errv2 : word) (p : bptr) (A : Z),
      ms' = MS (mkR x1 (wz sp) x3 (wz RATP) t0 t1 t2 x8 x9 (wz A) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (ret_pc x1) fc None m2 (seg_rom psegsS)
      /\ r = (true, zgrant d p (16 + n))
      /\ zinl_malP lo B sp n st st' LB m m2 p A errv2.

   
  Definition zinl_mallocO_r2_stmt : Prop :=
    rmalloc_stmt ->
    forall (lo B sp n : Z) (d : DS) (st : PState) (LB : list block) (m : mem) (FR : bvmap 5 word) (fc : bv 32) (errv : word)
           (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      RHEAP st LB m -> rauxv_ok m B -> sp <= B -> B <= 2 ^ 47 -> stk psegsS m lo sp -> ATOP <= lo -> lo + ZINL_STACK_P <= sp ->
      rw_cells psegsS m RERRNO [C4 errv] -> mem_inv psegsS m ->
      0 <= n <= 65536 -> 0 <= d_live d -> d_live d + (16 + n) <= 4194304 ->
      implM psegsS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n) d) st
        (zinl_mal_postO x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc lo B sp n d st LB m)
        (MS (mkR x1 (wz sp) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (16 + n)) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz P_RAW_MALLOC) fc None m (seg_rom psegsS)).
End ZinlRawO_r2.
