(*                       FUNEXT-FREE twin of      's                                                 (md5         ), same theorem
   statement, same Section hypotheses. The ONLY edit: the siteF proof it instantiates is ArmI/inflateInit2_siteF_r2_proofT's
   twin (same statement, no functional_extensionality). The original text follows. *)
(*                          (                        ): PROOF of the r2 UBSan creating call site du/inflateInit2_siteO_r2
   (          c50cb11a) at the DU librepP / hpP, the zlib contract a premise (    b). Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.inflateInit2_siteO_r2_proof (       ).
   The sp = SPF instance of       's du/inflateInit2_siteF_r2_proof (43a95af6) at frame = []: pactx_ok gives the stack room
   (ac_lo F + ARM_STACK_P <= ac_sp F, ZI_STACK_U <= ARM_STACK_P) and the alignment; the empty frame's cells are trivial; the
   F post minus its frame conjunct is the O post word for word. Section hypotheses: those of the F proof. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepGrant_r2 PendRep_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require inflateInit2_siteF_r2 inflateInit2_siteO_r2 inflateInit2_siteF_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require inflateInit2_siteF_r2_proofT.   (*            the funext-free siteF *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST: zkillD_defP / zkillD_infP *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the empty frame's cells at a 64-bit address *)
Lemma rw_cells_nil0 : forall (m : mem) a, 0 <= a -> a <= 2^64 -> rw_cells psegs m a [].
Proof.
  intros m a H0 H1. split.
  - split; [constructor|]. cbn [cells_bytes]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

Section InflateInit2SiteOProof.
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
  Hypothesis ZI_INIT2 : ZiStmtDU.inflateInit2_stmtU srep_inf.
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtPx srep_def srep_inf trep tfp P_DEFLATE_END (zkillD_defP z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtPx srep_def srep_inf trep tfp P_INFLATE_END (zkillD_infP z st) pv F i d.

  Theorem inflateInit2_siteO_r2_proof : inflateInit2_siteO_r2.inflateInit2_siteO_r2_stmt LIB hpP.
  Proof.
    assert (T : inflateInit2_siteF_r2.inflateInit2_siteF_r2_stmt LIB hpP)
      by (apply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.inflateInit2_siteF_r2_proofT.inflateInit2_siteF_r2_proof srep_def srep_inf trep tfp); assumption).
    unfold inflateInit2_siteO_r2.inflateInit2_siteO_r2_stmt. intros until fc.
    intros AOK MG DI SCH AN0 ANT CFGB IDS EAR EPV ZS WBR RA2 FRM0 EA0 EA1 EA2 EA3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in ALO, AAB.
    assert (ZSU : ZiStmtDU.ZI_STACK_U = 16384) by reflexivity.
    pose proof (T F d st m c pv wb (ac_sp F) [] ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                  AOK MG DI A16 ltac:(lia) ltac:(lia) (rw_cells_nil0 m (ac_sp F) ltac:(lia) ltac:(lia)) ltac:(cbn; lia)
                  SCH AN0 ANT CFGB IDS EAR EPV ZS WBR RA2 FRM0 EA0 EA1 EA2 EA3) as K.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec.Monad.implM_mono; [exact K|].
    intros [[os zr] d1] st1 ms1 H. cbv beta iota in H |- *.
    unfold inflateInit2_siteF_r2.iinit_postF in H. unfold inflateInit2_siteO_r2.iinit_post.
    destruct H as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & nb
                   & EMS & FRM1 & RCR & ED1 & AN1 & IDS1 & ND1 & PR1 & _ & OS).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m1, nb.
    split; [exact EMS|]. split; [exact FRM1|]. split; [exact RCR|]. split; [exact ED1|]. split; [exact AN1|].
    split; [exact IDS1|]. split; [exact ND1|]. split; [exact PR1|]. exact OS.
  Qed.
End InflateInit2SiteOProof.
