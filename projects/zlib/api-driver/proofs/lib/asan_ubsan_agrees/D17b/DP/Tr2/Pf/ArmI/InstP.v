(*                   (       team              's        split:        closes the ARM / AMP leaves of layer I,
   D17b/DP/Tr2/Pf/P_C_inst.v 80344d10): THE CONCRETE PLAIN INSTANCE's laws, for the leaf files ArmI/ARM<k>_P.v.
   The instance is the 11-15 closing's (D17b/DP/Sp/A13_closedP.v):
     srep_def := D17b/DP/Zd/ZdRepP.srep_def, srep_inf := D17b/DP/Zi/ZiRepP.srep_inf, trep / tfp := D17b/DP/Tr2/Sp/ZtRepP.
   Each of D17b/DP/Tr2/LibRepP's ten Section hypotheses is stated word for word at the instance and closed by exact of
   its law (ZdLawsP / ZiLawsP / Tr2/Sp/ZtRepLawsP); instP_lib_laws = LibRepP.lib_lawsP_ok at the instance. The text is
         's check file Chk_LibRepInstP (8490ef60) with the chkP_ names renamed instP_ and the arm_mach part dropped. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP ZtRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation SDP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def.
#[local] Abbreviation SIP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf.
#[local] Abbreviation TRP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep.
#[local] Abbreviation TFP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.tfp.
#[local] Abbreviation LIBP := (librepP SDP SIP TRP TFP).

Lemma instP_srep_def_frame : forall m m' L HA pv z ds, SDP m L HA pv z ds ->
    (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> SDP m' L HA pv z ds.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_frame_ok. Qed.
Lemma instP_srep_inf_frame : forall m m' L HA pv z st, SIP m L HA pv z st ->
    (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> SIP m' L HA pv z st.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_frame_ok. Qed.
Lemma instP_srep_def_map : forall m L L' HA pv z ds, SDP m L HA pv z ds ->
    (forall b, In b (def_blks ds) -> L' b = L b) -> SDP m L' HA pv z ds.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_map_ok. Qed.
Lemma instP_srep_inf_map : forall m L L' HA pv z st, SIP m L HA pv z st ->
    (forall b, In b (inf_blks st) -> L' b = L b) -> SIP m L' HA pv z st.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_map_ok. Qed.
Lemma instP_trep_frame : forall m m' t LA HA, TRP m t LA HA ->
    (forall a, TFP t LA HA a -> m' (wa a) = m (wa a)) -> TRP m' t LA HA.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepLawsP.trep_frame_ok. Qed.
Lemma instP_trep_fp : forall m t LA HA a, TRP m t LA HA -> TFP t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepLawsP.trep_fp_ok. Qed.
Lemma instP_trep_arena : forall m t LA HA blk, TRP m t LA HA -> (3 <= length LA)%nat ->
    TRP m t (blk :: LA) HA /\ (forall a, TFP t (blk :: LA) HA a -> TFP t LA HA a).
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepLawsP.trep_arena_ok. Qed.
Lemma instP_trep_cells : forall m t LA HA, TRP m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegs m (PDSL_STATICS + 40) cs.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepLawsP.trep_cells_ok. Qed.
Lemma instP_trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
    zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
    rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
    TRP m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepLawsP.trep_begin_ok. Qed.
Lemma instP_trep_t : forall m t t' LA HA, TRP m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
    zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> TRP m t' LA HA.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepLawsP.trep_t_ok. Qed.

Section InstP.
  Context {rc : runConstT}.
  (** the fifteen laws at the concrete librepP *)
  Theorem instP_lib_laws : lib_lawsP LIBP hpP.
  Proof.
    eapply lib_lawsP_ok.
    all: first [ exact instP_srep_def_frame | exact instP_srep_inf_frame | exact instP_srep_def_map | exact instP_srep_inf_map
               | exact instP_trep_frame | exact instP_trep_fp | exact instP_trep_arena | exact instP_trep_cells
               | exact instP_trep_begin | exact instP_trep_t ].
  Qed.
End InstP.
