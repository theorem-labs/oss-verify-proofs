(*                      (                               ,       's split       ; R3.4,    ,    ): PROOF of the r2 UBSan
   creating call site du/deflateInit2_siteO_r2 (        ) at the DU librepP / hpP: my du/deflateInit2_siteF_r2_proof at
   sp = ac_sp F, frame = [], the post without its frame conjunct. Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateInit2_siteO_r2_proof. The DU relabel of         's plain proof
   6001ee9f (its header follows) by                                                *)
(*                     (                     , sites/deflateInit2_siteO_r2.TAKEN;                the sp = SPF sites as the frame = []
   corollaries of the F proofs): PROOF of       's r2 creating call site deflateInit2_siteO_r2 (                                     )
   at the librepP / hpP instance: deflateInit2_siteF_r2_proof at sp = ac_sp F, frame = [], the post without its frame conjunct.
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.deflateInit2_siteO_r2_proof (   ). Section hypotheses: those of
   deflateInit2_siteF_r2_proof. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require HookU ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepGrant_r2 PendRep_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require deflateInit2_siteF_r2 deflateInit2_siteO_r2 deflateInit2_siteF_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section DeflateInit2SiteOProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  Hypothesis ZD_INIT2 : ZdStmtDU.deflateInit2_stmtU srep_def.
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtPx srep_def srep_inf trep tfp P_DEFLATE_END (zkillD_defP z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtPx srep_def srep_inf trep tfp P_INFLATE_END (zkillD_infP z st) pv F i d.

  (** deflateInit2_siteO_r2 = deflateInit2_siteF_r2 at sp = SPF, frame = [] *)
  Theorem deflateInit2_siteO_r2_proof : deflateInit2_siteO_r2.deflateInit2_siteO_r2_stmt LIB hpP.
  Proof.
    assert (FS : deflateInit2_siteF_r2.deflateInit2_siteF_r2_stmt LIB hpP)
      by (apply (deflateInit2_siteF_r2_proof.deflateInit2_siteF_r2_proof srep_def srep_inf trep tfp); assumption).
    unfold deflateInit2_siteF_r2.deflateInit2_siteF_r2_stmt in FS.
    unfold deflateInit2_siteO_r2.deflateInit2_siteO_r2_stmt. intros until fc.
    intros AOK MG DI SCH AN0 ANT CFGB IDS EAR EPV ZS LVR WBR MLR STR RA2 FRM0 EA0 EA1 EA2 EA3 EA4 EA5 EA6 EA7.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in ALO, AAB.
    assert (LO' : ac_lo F + ZdStmtDU.ZD_STACK_U <= ac_sp F) by (unfold ZdStmtDU.ZD_STACK_U; lia).
    assert (SP64 : 0 <= ac_sp F <= 2^64) by lia.
    assert (NIL : rw_cells psegs m (ac_sp F) []).
    { split; [split; [exact I| apply bytes_at_nil; exact SP64]|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. }
    assert (SZ0 : ac_sp F + Z.of_nat (cells_size []) = ac_sp F) by (cbn; lia).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec.Monad.implM_mono;
      [exact (FS F d st m c pv level wb ml st0 (ac_sp F) [] ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                AOK MG DI A16 LO' (Z.le_refl _) NIL SZ0 SCH AN0 ANT CFGB IDS EAR EPV ZS LVR WBR MLR STR RA2 FRM0 EA0 EA1 EA2 EA3 EA4 EA5 EA6 EA7)|].
    intros [[os zr] d1] st1 ms1 PO.
    unfold deflateInit2_siteF_r2.dinit2_postF in PO. unfold deflateInit2_siteO_r2.dinit2_post. cbv beta iota in PO |- *.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & nb
                    & EMS & FRM & RCR & ED & AN & IDS1 & ND & PR & _ & OS).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m1, nb.
    exact (conj EMS (conj FRM (conj RCR (conj ED (conj AN (conj IDS1 (conj ND (conj PR OS)))))))).
  Qed.
End DeflateInit2SiteOProof.
