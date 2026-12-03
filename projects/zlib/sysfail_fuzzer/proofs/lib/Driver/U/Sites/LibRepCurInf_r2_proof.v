(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepCurDef_r2 LibRepCurInf_r2 LibRepCur_r2_proof.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section LibRepCurInf4ProofSU.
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
   
  Hypothesis SREP_INF_CUR : forall m L HA pv z st, srep_inf m L HA pv z st -> exists ni ai no ao : word, zs_curwR m pv ni ai no ao.
  Hypothesis SREP_INF_CUR_FRAME : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, (fp_strm pv a /\ ~ cur_ivlP pv a) \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) ->
      (exists ni ai no ao : word, zs_curwR m' pv ni ai no ao) -> srep_inf m' L HA pv z st.
  Hypothesis SREP_INF_ZS_U : forall m L HA pv z st, srep_inf m L HA pv z st -> exists S, ZRepU.zsrep m pv S z.

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

  Theorem LibRepCur_inf4_cells_r2_ok : LibRepCur_inf4_cells_r2_stmt LIB hpP.
  Proof using rc srep_def srep_inf trep tfp SREP_INF_CUR.
    unfold LibRepCur_inf4_cells_r2_stmt.
    intros F d st m c slot z ist AOK MI SLT HPS.
    destruct (slot_strm_minv srep_def srep_inf trep tfp F d st m c slot (ZO_inf z ist) AOK MI SLT HPS eq_refl)
      as (LA & LBL & HA & blk & LRX & HP & INb & EPV & SZ & TOP & A0 & SREP).
    split; [lia|]. split; [lia|]. exact (SREP_INF_CUR _ _ _ _ _ _ SREP).
  Qed.

   
  Theorem LibRepCur_inf_cnt_r2_ok : LibRepCur_inf_cnt_r2_stmt LIB hpP.
  Proof using rc srep_def srep_inf trep tfp SREP_INF_ZS_U.
    unfold LibRepCur_inf_cnt_r2_stmt.
    intros F d st m c slot z ist AOK MI SLT HPS.
    destruct (slot_strm_minv srep_def srep_inf trep tfp F d st m c slot (ZO_inf z ist) AOK MI SLT HPS eq_refl)
      as (LA & LBL & HA & blk & LRX & HP & INb & EPV & SZ & TOP & A0 & SREP).
    destruct (SREP_INF_ZS_U _ _ _ _ _ _ SREP) as (S & ZS).
    unfold ZRepU.zsrep, ZRepU.zsrep_hz in ZS.
    destruct ZS as (_ & _ & _ & _ & T1 & T2 & T3 & T4 & _ & _ & R1 & R2 & R3 & R4 & _).
    unfold zs_cntR. exact (conj T1 (conj T2 (conj T3 (conj T4 (conj R1 (conj R2 (conj R3 R4))))))).
  Qed.

   
  Theorem LibRepCur_inf4_frame_r2_ok : LibRepCur_inf4_frame_r2_stmt LIB hpP.
  Proof using rc srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame trep_fp
              SREP_INF_CUR_FRAME.
    unfold LibRepCur_inf4_frame_r2_stmt.
    intros F d st m m' c slot z ist ni ai no ao AOK MI SLT HPS MU WM MI' CW.
    destruct (slot_strm_minv srep_def srep_inf trep tfp F d st m c slot (ZO_inf z ist) AOK MI SLT HPS eq_refl)
      as (LA & LBL & HA & blk & LRX & HP & INb & EPV & SZ & TOP & A0 & _).
    pose proof ATOP_hi as AH.
    refine (minvc_strm_write srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame trep_fp
              F d st m m' c slot (ZO_inf z ist) _ AOK MI SLT HPS eq_refl MU WM MI' _ _).
    - unfold wbelow, cur_ivlsR. change AddrUS.o_z_stream__next_in with 0. change AddrUS.o_z_stream__avail_in with 8.
      change AddrUS.o_z_stream__next_out with 24. change AddrUS.o_z_stream__avail_out with 32. repeat constructor; cbn; lia.
    - intros LBL' HA' BLKS SREPm.
      apply (SREP_INF_CUR_FRAME m m' _ HA' _ z ist SREPm).
      + intros a [[FS NC]|FB]; [| exact (BLKS a FB)].
        unfold fp_strm in FS. change (Z.of_N SIZEOF_z_stream) with 112 in FS.
        apply MU. rewrite wa_unsigned by lia. unfold cur_ivlsR. cbn [outside]. unfold cur_ivlP in NC.
        change AddrUS.o_z_stream__next_in with 0 in NC |- *. change AddrUS.o_z_stream__avail_in with 8 in NC |- *.
        change AddrUS.o_z_stream__next_out with 24 in NC |- *. change AddrUS.o_z_stream__avail_out with 32 in NC |- *.
        split; [lia| split; [lia| exact I]].
      + exists ni, ai, no, ao. exact CW.
  Qed.
End LibRepCurInf4ProofSU.
