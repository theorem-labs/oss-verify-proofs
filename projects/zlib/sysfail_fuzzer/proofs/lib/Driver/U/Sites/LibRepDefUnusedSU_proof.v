(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocTree. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarReq.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvGzU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsCFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.    

Section LibRepDefUnusedSU.
  Context {rc : runConstT}.
   
  

  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
   
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.

   
   
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
   
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
   
  Hypothesis srep_def_mono : forall m L HA HA' pv z ds, srep_def m L HA pv z ds -> (forall a h, HA a = Some h -> HA' a = Some h) ->
      srep_def m L HA' pv z ds.
  Hypothesis srep_inf_mono : forall m L HA HA' pv z st, srep_inf m L HA pv z st -> (forall a h, HA a = Some h -> HA' a = Some h) ->
      srep_inf m L HA' pv z st.
  

   
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis trep_cells : forall m t LA HA, trep m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegsUS m (PDSL_STATICS + 40) cs.
  Hypothesis trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
      rw_cells psegsUS m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegsUS m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      trep m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trep m t' LA HA.
  

  Hypothesis tfp_t : forall t t' LA HA a, zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> tfp t' LA HA a -> tfp t LA HA a.
   
  Variable hfp : zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
   
  Hypothesis hfp_tfp : forall t LA HA h a, hfp t LA HA h a -> tfp t LA HA a.

   
  Theorem LR_DEF_UNUSED_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.LibRepDef_r2.LR_DEF_UNUSED_stmt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepP srep_def srep_inf trep tfp).
  Proof.
    intros m d ps LA LBL slot z ds n [HA LX] SLT NTH NU.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_slot_ok srep_def srep_inf trep tfp m d ps LA LBL HA (N.to_nat slot) LX SLT') as OK.
    rewrite nthN_nth in NTH. rewrite NTH in OK.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.zt_slot_ok_defhdr _ _ z ds OK eq_refl) as (_ & _ & DU). cbn [h_n] in DU. exact (DU NU).
  Qed.
End LibRepDefUnusedSU.
