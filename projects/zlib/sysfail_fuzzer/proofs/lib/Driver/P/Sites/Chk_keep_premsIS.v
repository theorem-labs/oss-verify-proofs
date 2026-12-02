(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepLawsP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepCurDef_r2 LibRepCurInf_r2 LibRepCur_r2_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import zalloc_siteAS hput_siteSK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require HdNewT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepCurInf_r2_proofH hput_siteSK_proof zalloc_siteAS_proof minvc_reframe_hS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC RF_mallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module LRP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.
Module LRS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.

Section KeepPremsIS.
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
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis trep_cells : forall m t LA HA, trep m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegsS m (PDSL_STATICS + 40) cs.
  Hypothesis trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
      rw_cells psegsS m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegsS m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      trep m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trep m t' LA HA.
   
  Hypothesis SREP_INF_CUR : forall m L HA pv z st, srep_inf m L HA pv z st -> exists ni ai no ao : word, zs_curwR m pv ni ai no ao.
  Hypothesis SREP_INF_CUR_FRAME : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, (fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a) \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) ->
      (exists ni ai no ao : word, zs_curwR m' pv ni ai no ao) -> srep_inf m' L HA pv z st.
  Variable HA : Z -> option Z.
  #[local] Abbreviation LH := (librepPH srep_def srep_inf trep tfp HA).
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

  Lemma CUR_CELLS_ok : LibRepCurInf_r2.LibRepCur_inf4_cells_r2_stmt LH LRS.hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurInf_r2_proofH.LibRepCur_inf4_cells_r2_okH with (srep_def := srep_def) (srep_inf := srep_inf)
      (trep := trep) (tfp := tfp) (HA := HA); eassumption.
  Qed.
  Lemma CUR_FRAME_ok : LibRepCurInf_r2.LibRepCur_inf4_frame_r2_stmt LH LRS.hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurInf_r2_proofH.LibRepCur_inf4_frame_r2_okH with (srep_def := srep_def) (srep_inf := srep_inf)
      (trep := trep) (tfp := tfp) (HA := HA); eassumption.
  Qed.
  Lemma ZB_ok : zalloc_siteAS_body LH LRS.hpP.
  Proof.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS_proof.zalloc_siteAS_proof LH LRS.hpP).
    all: first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof
               | (hnf; intros; eapply lrH_frame; eassumption) | (hnf; intros; eapply lrH_vm; eassumption)
               | (hnf; intros; eapply lrH_arena; eassumption) ].
  Qed.
  Lemma SLOTW_ok : HdNewT.SLOTW_T LH.
  Proof.
    intros m d ps LA LBL s LB blk m' LX HP H0 H16. unfold librepPH in LX.
    exact (proj2 (LRP.lux_fresh srep_def srep_inf trep tfp trep_fp trep_arena m d ps LA LBL HA s LB blk m' LX HP H0 H16)).
  Qed.
  Lemma HPUTK_ok : hput_siteS_stmtK KD KI KG GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC LH LRS.hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.hput_siteSK_proof.hput_siteSK_gen.
    all: first [ exact lr_hp_none_ok | exact lr_hp_some_ok | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.minvc_reframe_hS_proof.minvc_reframe_hS_proof
               | (hnf; intros; eapply lrH_frame; eassumption) | (hnf; intros; eapply lrH_vm; eassumption) ].
  Qed.
End KeepPremsIS.

Print Assumptions CUR_CELLS_ok.
Print Assumptions CUR_FRAME_ok.
Print Assumptions ZB_ok.
Print Assumptions SLOTW_ok.
Print Assumptions HPUTK_ok.
