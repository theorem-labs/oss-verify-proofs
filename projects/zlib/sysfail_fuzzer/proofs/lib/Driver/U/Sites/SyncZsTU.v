(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMalloc_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.    
Open Scope Z_scope.
Import ListNotations.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Section SyncZsTU.
   
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp  : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp  : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
  Context {rc : runConstT}.
   
  Definition SLOTSYNC_ZS_TU : Prop :=
   forall m d ps LA LBL i z st,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_inf z st) ->
    is_head st <> 0 ->
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_inf m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z st
      /\ trep m (d_t d) LA HA
       
      /\ (forall a, tfp (d_t d) LA HA a -> ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
      /\ (forall m' d' LBL' z' st' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INF; h_p := Some (DslZlibS.ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d) ->
         
        DslZlibS.zt_ibufs (d_t d') =
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_update (DslZlibS.zt_ibufs (d_t d)) (is_head st)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_sync
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_lookup (DslZlibS.zt_ibufs (d_t d)) (is_head st))
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (DslZlibS.zt_heads (d_t d')) (is_head st))) ->
        DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d) ->
        map fst (DslZlibS.zt_heads (d_t d')) = map fst (DslZlibS.zt_heads (d_t d)) ->
        (forall k g, k <> is_head st -> (In (k, g) (DslZlibS.zt_heads (d_t d')) <-> In (k, g) (DslZlibS.zt_heads (d_t d)))) ->
        trep m' (d_t d') LA HA ->
        (forall a, tfp (d_t d') LA HA a -> tfp (d_t d) LA HA a \/ hfp (d_t d) LA HA (is_head st) a) ->
        incl F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) ->
        d_blocks d' = nb ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brems F (d_blocks d) ->
        LBL' = NL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems F (d_blocks d) LBL ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d')) ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
        srep_inf m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL') HA (nthN i ps 0) z' st' ->
        (forall a, in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
                       /\ ~ (tfp (d_t d) LA HA a /\ hfp (d_t d) LA HA (is_head st) a))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st') ->
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (d_blocks d) LBL) a
           /\ ~ in_block (lib_arena LA) a
           /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librep m' d' ps LA LBL').
End SyncZsTU.
