(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzStateS GzCloseM GzCloseRunS GzRunS GzCloseEndP GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysReach GzSysKeep SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SysWfKeepD SysWfKillD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section KillOk.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.

   
  Lemma KW_zkill_gz_wfQ : forall (Q : SysState.sysS -> Prop),
    (forall s s', SysReach.sys_step1 s s' -> Q s -> Q s') ->
    forall g, GzCloseRunS.gzclose_ok g ->
      KW (fun S => SysState.sys_wf S /\ Q S) (zkillD_gz (St:=St) (ptr:=ptr) dmalloc dfree g).
  Proof.
    intros Q HQ g Hok. unfold zkillD_gz, DslPrimD.ret.
    apply KW_bind; [| intros _; apply KW_ret].
    apply KW_zliftS. intros gh a gh' L0 [W Qs] E. split.
    - destruct (GzCloseEndP.gzclose_run_3 GzCompRunPf.gz_comp_run_L GzCompRunPf.gz_comp_run_bufs
                  GzCompRunPf.gz_zero_run_fine g Hok gh L0 W)
        as (a1 & gh1 & E1 & _ & _ & _ & _ & _ & _ & _ & W1 & _).
      cbv beta in E, E1. rewrite E in E1. injection E1 as <- <-. exact W1.
    - exact (SysReach.gz_sysreach_keep _ Q ZHooksD.G0 gh a gh' (GzSysKeep.gz_sysreach_gzclose g) HQ E Qs).
  Qed.
End KillOk.

 
Lemma sys_absent_ok_step1 : forall s s', SysReach.sys_step1 s s' -> SysAbsentOk.sys_absent_ok s -> SysAbsentOk.sys_absent_ok s'.
Proof.
  intros s s' S Hs.
  destruct S as [(e & fl & r & e' & E)|[(e & fd & n & r & e' & bs & E)|[(e & fd & src & n & r & e' & E)|
                 [(e & fd & off & wh & r & e' & E)|[(e & fd & r & e' & E)|(e & fd & cmd & arg & r & e' & E)]]]]].
  - exact (SysAbsentOk.sys_open_absent_ok _ _ _ _ _ _ E Hs).
  - exact (SysAbsentOk.sys_read_absent_ok _ _ _ _ _ _ _ _ _ E Hs).
  - exact (SysAbsentOk.sys_write_absent_ok _ _ _ _ _ _ _ _ _ E Hs).
  - exact (SysAbsentOk.sys_lseek_absent_ok _ _ _ _ _ _ _ _ E Hs).
  - exact (SysAbsentOk.sys_close_absent_ok _ _ _ _ _ _ E Hs).
  - exact (SysAbsentOk.sys_fcntl_absent_ok _ _ _ _ _ _ _ _ E Hs).
Qed.

 
Lemma KW_zkill_gz_okD : forall {St ptr : Type} (dmalloc : Z -> Monad.M St (option ptr)) (dfree : ptr -> Monad.M St unit) g,
  GzCloseRunS.gzclose_ok g -> KW SysOkD.sys_ok (zkillD_gz dmalloc dfree g).
Proof. intros St ptr dmalloc dfree g H. exact (KW_zkill_gz_wfQ dmalloc dfree SysAbsentOk.sys_absent_ok sys_absent_ok_step1 g H). Qed.

 
Lemma KW_zkill_gz_ok : forall g, GzCloseRunS.gzclose_ok g -> KW SysOkD.sys_ok (zkillD_gz ProgDeps.raw_malloc ProgDeps.raw_free g).
Proof. intros g H. exact (KW_zkill_gz_okD ProgDeps.raw_malloc ProgDeps.raw_free g H). Qed.
