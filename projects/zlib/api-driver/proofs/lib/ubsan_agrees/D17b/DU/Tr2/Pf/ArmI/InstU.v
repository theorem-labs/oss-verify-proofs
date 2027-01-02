(*                   (       team              's        split:        closes the ARM / AMP leaves of layer I,
   D17b/DU/Tr2/Pf/U_C_inst.v 8073ee5e): THE CONCRETE UBSan INSTANCE's laws, for the leaf files ArmI/ARM<k>_U.v.
     srep_def := D17b/DU/Zd/ZdRepU.srep_def, srep_inf := D17b/DU/Zi/ZiRepU.srep_inf, trep / tfp := D17b/DU/Tr2/Sp/ZtRepU.
   Each of D17b/DU/Tr2/LibRepP's ten Section hypotheses is stated word for word at the instance and closed by exact of
   its law (ZdLawsU / ZiLawsU, placed in       by       ;                  ); instU_lib_laws = LibRepP.lib_lawsP_ok at the
   instance. The text is       's check file Chk_LibRepInstU (5855df69) with chkU_ renamed instU_ and the arm_mach part dropped. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU ZiLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZtRepLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation SDU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def.
#[local] Abbreviation SIU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf.
#[local] Abbreviation TRU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep.
#[local] Abbreviation TFU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp.
#[local] Abbreviation LIBU := (librepP SDU SIU TRU TFU).

Lemma instU_srep_def_frame : forall m m' L HA pv z ds, SDU m L HA pv z ds ->
    (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> SDU m' L HA pv z ds.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLawsU.srep_def_frame_ok. Qed.
Lemma instU_srep_inf_frame : forall m m' L HA pv z st, SIU m L HA pv z st ->
    (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> SIU m' L HA pv z st.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiLawsU.srep_inf_frame_ok. Qed.
Lemma instU_srep_def_map : forall m L L' HA pv z ds, SDU m L HA pv z ds ->
    (forall b, In b (def_blks ds) -> L' b = L b) -> SDU m L' HA pv z ds.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLawsU.srep_def_map_ok. Qed.
Lemma instU_srep_inf_map : forall m L L' HA pv z st, SIU m L HA pv z st ->
    (forall b, In b (inf_blks st) -> L' b = L b) -> SIU m L' HA pv z st.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiLawsU.srep_inf_map_ok. Qed.
Lemma instU_trep_frame : forall m m' t LA HA, TRU m t LA HA ->
    (forall a, TFU t LA HA a -> m' (wa a) = m (wa a)) -> TRU m' t LA HA.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepLawsU.trep_frame_ok. Qed.
Lemma instU_trep_fp : forall m t LA HA a, TRU m t LA HA -> TFU t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepLawsU.trep_fp_ok. Qed.
Lemma instU_trep_arena : forall m t LA HA blk, TRU m t LA HA -> (3 <= length LA)%nat ->
    TRU m t (blk :: LA) HA /\ (forall a, TFU t (blk :: LA) HA a -> TFU t LA HA a).
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepLawsU.trep_arena_ok. Qed.
Lemma instU_trep_cells : forall m t LA HA, TRU m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegs m (PDSL_STATICS + 40) cs.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepLawsU.trep_cells_ok. Qed.
Lemma instU_trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
    zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
    rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
    TRU m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepLawsU.trep_begin_ok. Qed.
Lemma instU_trep_t : forall m t t' LA HA, TRU m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
    zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> TRU m t' LA HA.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepLawsU.trep_t_ok. Qed.

Section InstU.
  Context {rc : runConstT}.
  Theorem instU_lib_laws : lib_lawsP LIBU hpP.
  Proof.
    eapply lib_lawsP_ok.
    all: first [ exact instU_srep_def_frame | exact instU_srep_inf_frame | exact instU_srep_def_map | exact instU_srep_inf_map
               | exact instU_trep_frame | exact instU_trep_fp | exact instU_trep_arena | exact instU_trep_cells
               | exact instU_trep_begin | exact instU_trep_t ].
  Qed.
End InstU.
