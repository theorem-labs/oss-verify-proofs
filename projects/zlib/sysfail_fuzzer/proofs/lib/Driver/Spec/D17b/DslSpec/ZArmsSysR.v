(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section RSys.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killS (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1) (zkillD_gz malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killS (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2) (zkillD_gz malloc2 free2)).

 
Hypothesis HKILL : forall kind p n, RSD (KILL1 kind p n) (KILL2 kind p n).

 
Local Ltac atomSys :=
  idtac;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (dsl_hput _ _ _ _ _) (dsl_hput _ _ _ _ _) _ => eapply dsl_hput_R; hyps
  | |- _ => gratom_prim
  end.

 
Lemma keep_capD_R kind cap p : RSD (keep_capD malloc1 free1 kind cap p) (keep_capD malloc2 free2 kind cap p).
Proof using sub1 same1 io1 sub2 same2 io2 HXperm HM CL HKILL.
  pose proof Lz_req as HLz0. unfold keep_capD. grsolve_with atomSys.
Qed.

Local Ltac atomSys2 :=
  idtac;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (keep_capD _ _ _ _ _) (keep_capD _ _ _ _ _) _ => apply keep_capD_R
  | |- _ => atomSys
  end.

 
Theorem sys_plan_R : RSD (SysArmsS.op_sys_plan (St:=S1) (ptr:=P1) get1 set1) (SysArmsS.op_sys_plan (St:=S2) (ptr:=P2) get2 set2).
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset.
  unfold SysArmsS.op_sys_plan. cbv zeta. grsolve_with atomSys2.
Qed.

 
Theorem file_set_R : RSD (SysArmsS.op_file_set (St:=S1) (ptr:=P1) get1 set1) (SysArmsS.op_file_set (St:=S2) (ptr:=P2) get2 set2).
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset.
  unfold SysArmsS.op_file_set. cbv zeta. grsolve_with atomSys2.
Qed.

 
Theorem file_get_R :
  RSD (SysArmsS.op_file_get (St:=S1) (ptr:=P1) malloc1 free1 get1 set1) (SysArmsS.op_file_get (St:=S2) (ptr:=P2) malloc2 free2 get2 set2).
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HKILL.
  unfold SysArmsS.op_file_get. cbv zeta. grsolve_with atomSys2.
Qed.

 
Theorem file_unlink_R :
  RSD (SysArmsS.op_file_unlink (St:=S1) (ptr:=P1) get1 set1) (SysArmsS.op_file_unlink (St:=S2) (ptr:=P2) get2 set2).
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset.
  unfold SysArmsS.op_file_unlink. cbv zeta. grsolve_with atomSys2.
Qed.

 
Theorem sys_stat_R : RSD (SysArmsS.op_sys_stat (St:=S1) (ptr:=P1) get1 set1) (SysArmsS.op_sys_stat (St:=S2) (ptr:=P2) get2 set2).
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset.
  unfold SysArmsS.op_sys_stat. cbv zeta. grsolve_with atomSys2.
Qed.

 
Theorem fd_open_R :
  RSD (SysArmsS.op_fd_open (St:=S1) (ptr:=P1) malloc1 free1 get1 set1) (SysArmsS.op_fd_open (St:=S2) (ptr:=P2) malloc2 free2 get2 set2).
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HKILL.
  pose proof Lz_req as HLz0. unfold SysArmsS.op_fd_open. cbv zeta. grsolve_with atomSys2.
Qed.

 
Theorem fd_close_R : RSD (SysArmsS.op_fd_close (St:=S1) (ptr:=P1) get1 set1) (SysArmsS.op_fd_close (St:=S2) (ptr:=P2) get2 set2).
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset.
  unfold SysArmsS.op_fd_close. cbv zeta. grsolve_with atomSys2.
Qed.

 
Theorem gz_buffer_R :
  RSD (GzCfgArmsS.op_gz_buffer (St:=S1) (ptr:=P1) get1 set1) (GzCfgArmsS.op_gz_buffer (St:=S2) (ptr:=P2) get2 set2).
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset.
  unfold GzCfgArmsS.op_gz_buffer. cbv zeta. grsolve_with atomSys2.
Qed.
End RSys.

 
Ltac rsys_inst := first [exact sub1| exact same1| exact io1| exact RXP_get| exact RXP_set| exact RXP_perm].
Theorem sys_plan_RP : RSDP (SysArmsS.op_sys_plan (ptr:=bptr) ps_so set_so_ps) (SysArmsS.op_sys_plan (ptr:=bptr) ps_so set_so_ps).
Proof. unfold RSDP. eapply sys_plan_R; rsys_inst. Qed.
Theorem file_set_RP : RSDP (SysArmsS.op_file_set (ptr:=bptr) ps_so set_so_ps) (SysArmsS.op_file_set (ptr:=bptr) ps_so set_so_ps).
Proof. unfold RSDP. eapply file_set_R; rsys_inst. Qed.
Theorem file_unlink_RP : RSDP (SysArmsS.op_file_unlink (ptr:=bptr) ps_so set_so_ps) (SysArmsS.op_file_unlink (ptr:=bptr) ps_so set_so_ps).
Proof. unfold RSDP. eapply file_unlink_R; rsys_inst. Qed.
Theorem sys_stat_RP : RSDP (SysArmsS.op_sys_stat (ptr:=bptr) ps_so set_so_ps) (SysArmsS.op_sys_stat (ptr:=bptr) ps_so set_so_ps).
Proof. unfold RSDP. eapply sys_stat_R; rsys_inst. Qed.
Theorem fd_close_RP : RSDP (SysArmsS.op_fd_close (ptr:=bptr) ps_so set_so_ps) (SysArmsS.op_fd_close (ptr:=bptr) ps_so set_so_ps).
Proof. unfold RSDP. eapply fd_close_R; rsys_inst. Qed.
Theorem gz_buffer_RP : RSDP (GzCfgArmsS.op_gz_buffer (ptr:=bptr) ps_so set_so_ps) (GzCfgArmsS.op_gz_buffer (ptr:=bptr) ps_so set_so_ps).
Proof. unfold RSDP. eapply gz_buffer_R; rsys_inst. Qed.
