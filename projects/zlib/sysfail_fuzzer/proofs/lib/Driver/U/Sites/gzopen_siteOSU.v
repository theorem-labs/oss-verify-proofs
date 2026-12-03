(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzOpenM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require gzdopen_siteOSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import hput_siteSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section GzopenSiteOSU.
  Context {rc : runConstT}.
   
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
   
  Variable GZOPEN_STACK_SU : Z.

   
  Definition gzopen_postSU (F : actxSU) (sp : Z) (frame : list cell) (d : DS) (m : mem) (c : vmc) (pa : Z) (path : list Z)
      (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      : option GzStateS.gzst * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (p' : Z),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 p') a1 a2 a3 a4 a5 a6 a7
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
        /\ frm0 fc'
         
        /\ GzArmCallSU.zlift_exitU d d' /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + GzOpenS.GZOPEN_TICKS
        /\ List.NoDup (map fst (d_blocks d')) /\ ids_ok (d_blocks d') (d_alloc_n d')
        /\ presSU F (winArmSU F) m m'
        /\ rw_cells psegsUS m' sp frame    
        /\ rw_cells psegsUS m' pa [CB (length path + 1) (map (Z_to_bv 8) (path ++ [0]))]    
        /\ match res with
           | Some g => 0 < p' < 2^64 /\ p' mod 8 = 0
                       /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g = 0
                       /\ exists P : mem -> DS -> list Z -> list block -> list block -> Prop,
                            (forall n, gzdopen_siteOSU.gz_slot_n_ok g n ->
                               pend_lawsSU zkill_def zkill_inf zkill_gz gz_defrep gz_infrep gz_rhinv gz_whinv librep hp
                                 GZCLOSE_STACK_SU P K_GZ (ZO_gz g) p' n)
                            /\ LR_FRAME_S_lawSU P    
                            /\ MemInvSUc P hp F d' st' m' c
           | None => p' = 0 /\ MemInvSUc librep hp F d' st' m' c
           end.

  

  Definition gzopen_siteOSU_stmt : Prop :=
    forall (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc) (path : list Z) (pa : Z) (mode : list Z) (ma : Z)
           (sp : Z) (frame : list cell)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      suactx_ok F -> MemInvSUc librep hp F d st m c -> dinv d ->
       
      rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F ->
      sp mod 16 = 0 -> sp <= ac_sp F - SU_DS_FRAME -> ac_lo F + GZOPEN_STACK_SU <= sp ->
       
      0 <= d_alloc_n d -> d_alloc_n d + GzOpenS.GZOPEN_TICKS < 2^31 ->
       
      rw_cells psegsUS m pa [CB (length path + 1) (map (Z_to_bv 8) (path ++ [0]))] ->
      Forall (fun b => 0 < b < 256) path ->
      (exists (p : bptr) (n : Z) (ar : list (bptr * Z)),
         d_arena d = (p, n) :: ar /\ pa = mv_arena c + 16 /\ 16 + Z.of_nat (length path) + 1 <= n) ->
       
      rw_cells psegsUS m ma [CB (length mode + 1) (map (Z_to_bv 8) (mode ++ [0]))] ->
      Forall (fun b => 0 < b < 256) mode ->
      ac_sp F - SU_DS_FRAME <= ma -> ma + Z.of_nat (length mode) + 1 <= ac_sp F - SU_DS_FRAME + 248 ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      a0 = Z_to_bv 64 pa -> a1 = Z_to_bv 64 ma ->
      GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzOpenM.gzopen_m hk path mode) d) st
        (gzopen_postSU F sp frame d m c pa path ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
        (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrUS.f_gzopen) fc None m (seg_rom psegsUS)).
End GzopenSiteOSU.
