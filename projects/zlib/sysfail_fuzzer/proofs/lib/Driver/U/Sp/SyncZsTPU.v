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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require SyncZsTU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation LRP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepP.
#[local] Abbreviation ihdr_range := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ihdr_range.
#[local] Abbreviation fp_blks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks.
#[local] Abbreviation fp_strm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm.

Section SyncZsTPU.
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

  Theorem lr_slotsync_zs_okU :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.SyncZsTU.SLOTSYNC_ZS_TU (LRP srep_def srep_inf trep tfp) srep_inf trep tfp hfp.
  Proof using srep_def_frame srep_inf_frame srep_def_map srep_inf_map srep_def_mono srep_inf_mono hfp_tfp.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.SyncZsTU.SLOTSYNC_ZS_TU.
    intros m d ps LA LBL i z st [HA LX] Hi Hg _ (s & LB & HP). exists HA.
    rewrite !nthN_nth in *.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_slot_rep LX (N.to_nat i) ltac:(lia)) as (K & HPv & R).
    rewrite Hg in R, HPv.
    split; [exact (proj2 R)|]. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_trep LX)|].
    split.
    {  
      intros a Ta Ra. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_strm_tfp LX) as AP.
      exact (AP (N.to_nat i) a ltac:(lia) (or_intror (ex_intro _ z (ex_intro _ st Hg)))
                ltac:(unfold fp_strm; cbv [SIZEOF_z_stream]; lia) Ta). }
     
    intros m' d' LBL' z' st' F nb NL Eh Ea Ew Eib Ei Ek Eo TRm TFH HF Eb EL Hnb ND ND' PM' ZI' SR' AG NB.
    exists HA. rewrite set_nthN_set_nth in Eh.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lu_refile_gen srep_def srep_inf trep srep_def_frame srep_inf_frame
              srep_def_map srep_inf_map srep_def_mono srep_inf_mono tfp
              m m' d d' ps LA LBL LBL' HA HA (N.to_nat i) _ F nb NL s LB (fun _ => False) LX _ _ Eh (fun a h E => E) TRm _ _ _
              Eb EL Hnb ND ND' PM' ZI' HP _ _ _ _).
    - lia.
    - right. exists z, st. exact Hg.
    - intros a Ha. left. destruct (TFH a Ha) as [X|X]; [exact X| exact (hfp_tfp _ _ _ _ _ X)].
    - intros a [].
    - rewrite Hg. exact HF.
    - rewrite Hg. intros a [X|[(X1 & X2 & X3 & _)|X]]; apply AG; [left; exact X| right; left; split; [exact X1| split; [exact X2| intros [T _]; exact (X3 T)]]| right; right; exact X].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.slot_rep. cbn [h_kind h_p]. split; [reflexivity|].
      split; [exact HPv|]. split; [exact (proj1 R)| exact SR'].
    - right. do 2 eexists. reflexivity.
    - exact I.
  Qed.
End SyncZsTPU.
