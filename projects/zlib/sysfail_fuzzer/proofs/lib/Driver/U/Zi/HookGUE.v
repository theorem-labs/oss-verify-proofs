(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookUE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Exec.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section HookGUE.
  Context {rc : runConstT}.
  Variable hi : ZiStmtHkU.hook_inst.
   
  Variable den_err : word -> word.
  #[local] Abbreviation zaH := (ZRepU.hk_za (ZiStmtHkU.hi_kind hi)).
  #[local] Abbreviation zfH := (ZRepU.hk_zf (ZiStmtHkU.hi_kind hi)).
  #[local] Abbreviation hdrH := (ZRepU.hk_hdr (ZiStmtHkU.hi_kind hi)).

   
  Definition zalloc_hook_denied_gE : Prop :=
    forall (dd : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab items size : Z) (errv : word),
      hook_preR dd st LB m errv ra sp tp fc lo ab ->
      0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size + hdrH < 2^32 ->
      aef_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd) = true ->
      evt psegsUS
        (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                           (m' : mem),
           ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                    FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
           /\ frm0 fc' /\ RHEAP st LB m' /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick dd)
           /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 (den_err errv)] /\ rauxv_ok m' ab
           /\ rpres LB (bv_unsigned sp) (ZiStmtHkU.hi_X hi) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 zaH) fc None m (seg_rom psegsUS)).

  

  Definition zalloc_hook_granted_gE : Prop :=
    forall (dd : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab items size : Z) (errv : word),
      hook_preR dd st LB m errv ra sp tp fc lo ab ->
      0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size + hdrH < 2^32 ->
      aef_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd) = false ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      implM psegsUS (raw_malloc (ZiStmtHkU.hi_req hi items size)) st
        (fun r st' ms' => match r with
           | None => True
           | Some q =>
               evt psegsUS
                 (fun ms'' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word)
                                     (fc' : bv 32) (m' : mem) (A : Z),
                    ms'' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (A + hdrH)) a1' a2' a3' a4' a5' a6' a7'
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                             FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
                     
                    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st'))
                         <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried
                    /\ frm0 fc' /\ RHEAP st' ((q, A, ZiStmtHkU.hi_req hi items size) :: LB) m' /\ ps_so st' = ps_so st
                    /\ (hdrH <> 0 -> rw_cells psegsUS m' A [C8 (Z_to_bv 64 (items * size))])
                    /\ (exists body, rw_cells psegsUS m' (A + hdrH) [CB (Z.to_nat (items * size)) body])
                    /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick dd)
                    /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv]
                    /\ rauxv_ok m' ab /\ rpres LB (bv_unsigned sp) (ZiStmtHkU.hi_X hi) m m')
                 ms'
           end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 zaH) fc None m (seg_rom psegsUS)).

   
  Definition zfree_hook_gE : Prop :=
    forall (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word) (p : bptr) (A n : Z),
      RHEAP st LB m -> In (p, A, n) LB ->
      rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
      implM psegsUS (raw_free p) st
        (fun _ st' ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
           ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                    FR (ret_pc ra) fc None m' (seg_rom psegsUS)
           /\ RHEAP st' (lb_remove p LB) m' /\ ps_so st' = ps_so st
           /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
           /\ rpres (lb_remove p LB) (bv_unsigned sp) (fun _ => False) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (A + hdrH)) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 zfH) fc None m (seg_rom psegsUS)).
End HookGUE.



Section BridgesE.
  Context {rc : runConstT}.
   
  Definition zalloc_hook_denied_gE_zc_stmt : Prop :=
    ZcHookUE.zc_zalloc_denied_e -> zalloc_hook_denied_gE ZiStmtHkU.HI_ZC (fun _ => Z_to_bv 64 12).
  Definition zalloc_hook_granted_gE_zc_stmt : Prop :=
    ZcHookUE.zc_zalloc_granted_e -> zalloc_hook_granted_gE ZiStmtHkU.HI_ZC.
  Definition zfree_hook_gE_zc_stmt : Prop :=
    ZcHookU.zc_zfree_raw -> zfree_hook_gE ZiStmtHkU.HI_ZC.
  Definition zalloc_hook_denied_gE_fa_stmt : Prop :=
    HookRawU.zalloc_hook_denied -> zalloc_hook_denied_gE ZiStmtHkU.HI_FA (fun e => e).
  Definition zfree_hook_gE_fa_stmt : Prop :=
    HookRawU.zfree_hook_raw -> zfree_hook_gE ZiStmtHkU.HI_FA.
End BridgesE.
