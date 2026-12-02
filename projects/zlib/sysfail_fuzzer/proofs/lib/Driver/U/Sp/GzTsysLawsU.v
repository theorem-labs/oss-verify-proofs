(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree Malloc MallocCtrl Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require SchedRepSU RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section GzTsysLawsU. Context {rc : runConstT}.

 
Definition blk_winsT (LB : list block) : list (Z * Z) := map (fun k => (blk_addr k, blk_addr k + blk_size k)) LB.

Lemma outside_blk_winsT : forall LB x k, Frame.outside (blk_winsT LB) x -> In k LB ->
  ~ (blk_addr k <= x < blk_addr k + blk_size k).
Proof.
  induction LB as [|k0 LB IH]; intros x k O I; [destruct I|].
  cbn [blk_winsT map Frame.outside] in O. destruct O as [O0 O1].
  destruct I as [<-|I]; [exact O0| exact (IH x k O1 I)].
Qed.

Lemma blk_winsT_ok : forall LB, Forall (rclient_write_ok LB) (blk_winsT LB).
Proof.
  intros LB. apply List.Forall_forall. intros iv Hiv. unfold blk_winsT in Hiv. apply in_map_iff in Hiv.
  destruct Hiv as (k & <- & Hk). right; right. exists k. cbn [fst snd]. split; [exact Hk| lia].
Qed.

 
Lemma tsys_sys_write_ok : forall LB,
  rclient_write_ok LB (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent).
Proof.
  intros LB. right; left. cbn [fst snd].
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia.
Qed.

Lemma tsys_errno_write_ok : forall LB,
  rclient_write_ok LB (errno_addr (Z_to_bv 64 RMallocRep.RATP), errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4).
Proof.
  intros LB. right; left. cbn [fst snd].
  unfold RMallocRep.RATP, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. rewrite unsigned_lit by lia. lia.
Qed.

 
Lemma gz_rheap_tsys_U : forall (st : PState) (LB : list block) (m m' : word -> option byte),
  RHEAP st LB m -> Frame.wmono psegsUS m m' ->
  (forall x : word, bv_unsigned x < ATOP ->
     ~ (exists k, In k LB /\ blk_addr k <= bv_unsigned x < blk_addr k + blk_size k) ->
     ~ ((TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= bv_unsigned x < TrampSysStmt.SYS_END AddrUS.d_fabsent)
        \/ (errno_addr (Z_to_bv 64 RMallocRep.RATP) <= bv_unsigned x < errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4)) ->
     m' x = m x) ->
  RHEAP st LB m'.
Proof.
  intros st LB m m' H WM U.
  eapply (RMalloc_ifaceP.RHEAP_frame_proof st LB m m'
            ((ATOP, 2^64) :: (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)
             :: (errno_addr (Z_to_bv 64 RMallocRep.RATP), errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4)
             :: blk_winsT LB)); [exact H| |exact WM|].
  - intros x Ox. cbn [Frame.outside] in Ox. destruct Ox as [O0 [O1 [O2 O3]]].
    pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2^64) in R.
    apply U; [lia| |].
    + intros (k & Hk & Hx). exact (outside_blk_winsT LB _ k O3 Hk Hx).
    + intros [Hx|Hx]; [exact (O1 Hx)| exact (O2 Hx)].
  - constructor; [left; cbn; lia|]. constructor; [apply tsys_sys_write_ok|].
    constructor; [apply tsys_errno_write_ok| apply blk_winsT_ok].
Qed.

 
Lemma gz_rauxv_tsys_U : forall (st : PState) (LB : list block) (m m' : word -> option byte) (B : Z),
  rauxv_ok m B -> RHEAP st LB m -> Frame.wmono psegsUS m m' ->
  (forall x : word, (bv_unsigned x < ATOP
                     /\ ~ (exists k, In k LB /\ blk_addr k <= bv_unsigned x < blk_addr k + blk_size k)
                     /\ ~ ((TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= bv_unsigned x < TrampSysStmt.SYS_END AddrUS.d_fabsent)
                           \/ (errno_addr (Z_to_bv 64 RMallocRep.RATP) <= bv_unsigned x
                               < errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4)))
     \/ B <= bv_unsigned x -> m' x = m x) ->
  rauxv_ok m' B.
Proof.
  intros st LB m m' B H HR WM U. pose proof H as (av & vs & r & rnd & _ & _ & _ & AB & _).
  pose proof (@ATOP_lo rc) as AL.
  eapply (rauxv_ok_frame m m' B
            ((ATOP, B) :: (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)
             :: (errno_addr (Z_to_bv 64 RMallocRep.RATP), errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4)
             :: blk_winsT LB)); [exact H| |exact WM|].
  - intros x Ox. cbn [Frame.outside] in Ox. destruct Ox as [O0 [O1 [O2 O3]]]. apply U.
    destruct (Z_lt_ge_dec (bv_unsigned x) ATOP) as [L|L]; [left; split; [exact L| split]| right; lia].
    + intros (k & Hk & Hx). exact (outside_blk_winsT LB _ k O3 Hk Hx).
    + intros [Hx|Hx]; [exact (O1 Hx)| exact (O2 Hx)].
  - constructor; [cbn; split; [lia|]; right; unfold RAUXV_CELL; lia|].
    constructor; [cbn [fst snd]; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RAUXV_CELL; split; [lia| left; lia]|].
    constructor; [cbn [fst snd]; unfold RMallocRep.RATP, RAUXV_CELL; rewrite unsigned_lit by lia; split; [lia| left; lia]|].
    apply List.Forall_forall. intros iv Hiv. unfold blk_winsT in Hiv. apply in_map_iff in Hiv.
    destruct Hiv as (k & <- & Hk). cbn [fst snd].
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HR Hk) as (A0 & _ & N0 & RA & IMG).
    split; [lia|]. unfold RAUXV_CELL. lia.
Qed.

 
Lemma gz_prelro_tsys_U : forall (st : PState) (LB : list block) (m m' : word -> option byte),
  (forall a, RDriver_iface.PRELRO_LO <= a < RDriver_iface.PRELRO_HI -> m (wz a) = None) ->
  RHEAP st LB m -> Frame.wmono psegsUS m m' ->
  (forall x : word, bv_unsigned x < ATOP ->
     ~ (exists k, In k LB /\ blk_addr k <= bv_unsigned x < blk_addr k + blk_size k) ->
     ~ ((TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= bv_unsigned x < TrampSysStmt.SYS_END AddrUS.d_fabsent)
        \/ (errno_addr (Z_to_bv 64 RMallocRep.RATP) <= bv_unsigned x < errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4)) ->
     m' x = m x) ->
  (forall a, RDriver_iface.PRELRO_LO <= a < RDriver_iface.PRELRO_HI -> m' (wz a) = None).
Proof.
  intros st LB m m' H0 HR _ E a Ha. pose proof (@ATOP_lo rc) as HA.
  unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI in Ha.
  assert (UA : bv_unsigned (wz a) = a) by (unfold wz; apply unsigned_lit; lia).
  rewrite (E (wz a)).
  - apply H0. unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI. exact Ha.
  - rewrite UA. lia.
  - rewrite UA. intros (k & Hk & Hin).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HR Hk) as (_ & _ & _ & _ & R).
    lia.
  - rewrite UA. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RMallocRep.RATP. rewrite unsigned_lit by lia. lia.
Qed.

 
Lemma gz_sched_apart_tsys_U : forall a : Z, SchedRepSU.sched_fpSU a ->
  ~ ((TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrUS.d_fabsent)
     \/ (errno_addr (Z_to_bv 64 RMallocRep.RATP) <= a < errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4)).
Proof.
  intros a Ha. unfold SchedRepSU.sched_fpSU, PAEF_BLOCK, PAEF_EXT in Ha.
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RMallocRep.RATP. rewrite unsigned_lit by lia. lia.
Qed.

End GzTsysLawsU.
