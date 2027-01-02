(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookHdrU.    
Notation HOOK_HDR := HookHdrU.HOOK_HDR (only parsing).


Definition HOOK_STACK_U : Z := 12288.


Definition hook_X (a : Z) : Prop :=
  (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) \/ (AddrUS.d_fa_n <= a < AddrUS.d_fa_n + AddrUS.dz_fa_n).

Section HookU.
  Context {rc : runConstT}.
   
  Variable garb : Z -> Z -> Z.

  

  Definition hook_pre (d : DS) (st : PState) (LB LBL : list block) (m : mem) (errv ra sp tp : word) (fc : bv 32)
      (lo ab : Z) : Prop :=
    RHEAP st (LB ++ LBL) m /\ lbl_rel (d_blocks d) LBL /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d
    /\ rw_cells psegsUS m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegsUS m
    /\ stk psegsUS m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + HOOK_STACK_U <= bv_unsigned sp /\ bv_unsigned sp <= ab
    /\ ab <= 2^47 /\ bv_unsigned sp mod 16 = 0 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    /\ 0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + 1 < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d)
    /\ ids_ok (d_blocks d) (d_alloc_n d).

  

  Definition zalloc_hookU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab items size : Z) (errv : word),
      hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      0 <= items < 2^32 -> 0 <= size < 2^32 ->         
      items * size + HOOK_HDR < 2^32 ->                
      implM psegsUS (zliftD raw_malloc raw_free req_fa garb (fun hk => zalloc hk items size) d) st
        (fun r st' ms' => let '(o, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1
                         (Z_to_bv 64 (match NL with [blk] => blk_addr blk + HOOK_HDR | _ => 0 end))
                         a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc'
              
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (DslBytes.m32 (d_alloc_n d + 1))
             /\ match o with
                | None => nb = [] /\ NL = []
                | Some (b, _) => b = Z.to_N (d_alloc_n d) /\ exists p, nb = [(b, (p, req_fa items size))]
                end
              
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ (forall blk, In blk NL -> rw_cells psegsUS m' (blk_addr blk) [C8 (Z_to_bv 64 (items * size))]
                                          /\ exists body, rw_cells psegsUS m' (blk_addr blk + HOOK_HDR) [CB (Z.to_nat (items * size)) body])
             /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) hook_X m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrUS.f_fa_zalloc_hook) fc None m (seg_rom psegsUS)).

  

  Definition zfree_hookU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word) (b : N) (blk : block),
      hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      bmap (d_blocks d) LBL b = Some blk ->
      implM psegsUS (zliftD raw_malloc raw_free req_fa garb (fun hk => zfree hk b) d) st
        (fun r st' ms' => let '(_, d') := r in
           exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (errv' : word) (LBL' : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc'
             /\ d' = sd_blocks d (blk_remove b (d_blocks d))
             /\ lbl_rel (blk_remove b (d_blocks d)) LBL' /\ RHEAP st' (LB ++ LBL') m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL') (bv_unsigned sp) (fun _ => False) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (blk_addr blk + HOOK_HDR)) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrUS.f_fa_zfree_hook) fc None m (seg_rom psegsUS)).

End HookU.
