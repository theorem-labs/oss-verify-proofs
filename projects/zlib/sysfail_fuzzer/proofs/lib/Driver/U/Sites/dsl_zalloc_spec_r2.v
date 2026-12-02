(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocTree. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition U_DSL_ZALLOC : Z := AddrUS.f_dsl_zalloc.
Definition ZALLOC_STACK : Z := 32 + RMALLOC_STACK.

Section Zalloc.
  Context {rc : runConstT} {T H : Type}.

   
  Definition zgrant (d : dstate bptr T H) (p : bptr) (t : Z) : dstate bptr T H :=
    sd_arena_calls (sd_live (sd_arena d ((p, t) :: d_arena d)) (d_live d + t)) (N.succ (d_arena_calls d)).

  

  Definition vwin_al (vA : Z) (a : Z) : Prop := vA + 176 <= a < vA + 192.
  Definition zalloc_pres (LB : list block) (sp vA : Z) (m m' : word -> option byte) : Prop := rpres LB sp (vwin_al vA) m m'.

   
  Definition dsl_zalloc_post (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32) (ra : word)
      (sp vA n : Z) (v : vmc) (d : dstate bptr T H) (s : PState) (LB : list block) (lo B : Z) (m : word -> option byte)
      (r : bool * dstate bptr T H) (s' : PState) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte) (errv' : word),
      ms' = MS (mkR ra (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegsUS)
      /\ mem_inv psegsUS m' /\ stk psegsUS m' lo sp /\ rw_cells psegsUS m' RERRNO [C4 errv'] /\ rauxv_ok m' B /\ ps_so s' = ps_so s
      /\ zalloc_pres LB sp vA m m'
      /\ match r with
         | (true, d') => exists (p : bptr) (A : Z) (m2 : word -> option byte),
             d' = zgrant d p (16 + n) /\ a0 = Z_to_bv 64 (A + 16) /\ rblock_range A (16 + n) /\ mv_live v + (16 + n) <= 4194304
             /\ rheap_pres LB sp m m2 /\ munch [(A, A + (16 + n)); (vA + 176, vA + 192); (sp - 32, sp)] m2 m' /\ wmono psegsUS m2 m'
             /\ RHEAP s' ((p, A, 16 + n) :: LB) m'
             /\ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n)); CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
             /\ VAT psegsUS m' vA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_arena v A (mv_live v + (16 + n)))
         | (false, d') => (65536 < n \/ 4194304 < mv_live v + (16 + n)) /\ d' = d /\ a0 = Z_to_bv 64 0
                          /\ munch [(sp - 32, sp)] m m' /\ wmono psegsUS m m' /\ RHEAP s' LB m' /\ VAT psegsUS m' vA v
         end.
End Zalloc.



Definition dsl_zalloc_spec_stmt_r2 {rc : runConstT} : Prop :=
  forall (T H : Type), rmalloc_stmt ->
  forall (L : dsl_limits), DSL_BUF_MAX L = 65536%N -> DSL_LIVE_MAX L = 4194304%N -> DSL_ARENA_HDR L = 16%N ->
  forall (sp vA n lo B : Z) (v : vmc) (d : dstate bptr T H) (s : PState) (LB : list block)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsUS m vA v -> vmc_wf v -> vA mod 8 = 0 -> sp <= vA -> vA + VSIZE <= B -> mv_live v = d_live d -> 0 <= mv_live v <= 4194304 ->
    0 <= n < 2^64 ->
    RHEAP s LB m -> rauxv_ok m B -> sp <= B -> B <= 2^47 -> stk psegsUS m lo sp -> ATOP <= lo -> AddrUS.img_hi <= lo -> lo <= sp - ZALLOC_STACK -> sp mod 16 = 0 ->
    rw_cells psegsUS m RERRNO [C4 errv] -> mem_inv psegsUS m -> frm0 fc ->
    implM psegsUS (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc PState bptr T H raw_malloc L (Z.to_N n) d) s
          (@dsl_zalloc_post rc T H x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp vA n v d s LB lo B m)
          (MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 n) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegsUS)).
