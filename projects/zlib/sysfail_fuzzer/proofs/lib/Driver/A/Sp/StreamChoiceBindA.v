(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA VmCells DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require VmU8S ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA A_hsiteS AcquireWalkA A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DeflateChoicesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation choice := A_hsiteSA.choiceDA.
#[local] Abbreviation step := AcquireWalkA.vnx.


Lemma choice_run n (d:DS) (s:PStateA) : (dsl_choice n : DS -> M PStateA (N*DS)) d s=mret (A_hsiteSA.choiceDA n d) s.
Proof.
  unfold dsl_choice,A_hsiteSA.choiceDA,dsl_u8,A_hsiteS.u8DA,bindD,pureD,retD,mbind,mret.
  destruct (d_fe d <=? d_pc d);reflexivity.
Qed.
Section Bind.
Context {rc : RunConst.runConstT} {B:Type}.
Variable rest : Z -> Z -> Z -> Z -> DS -> M PStateA (B*DS).
Definition draws : DS -> M PStateA (B*DS) :=
  bindD (dsl_choice 11) (fun lv => bindD (dsl_choice 8) (fun bs =>
  bindD (dsl_choice 3) (fun wrap => bindD (dsl_choice 9) (fun ml => bindD (dsl_choice 5) (fun st =>
     let '(l,w,m,t) := DeflateChoicesA.arguments lv bs wrap ml st in rest l w m t))))).
Lemma run R d s Q ms lv wb ml st d5 :
  DeflateChoicesA.read5 d = ((lv,wb,ml,st),d5) ->
  ImplA.implMDA R (rest lv wb ml st d5) s Q ms -> ImplA.implMDA R (draws d) s Q ms.
Proof.
  intros tuple finish. unfold draws. unfold DeflateChoicesA.read5 in tuple.
  do 5 (lazymatch goal with |- ImplA.implMDA _ (bindD (dsl_choice ?n) _ ?d0) _ _ _ =>
    apply (A_hsiteSA.implMDA_run_bind R (dsl_choice n) (A_hsiteSA.choiceDA n));[intros;apply choice_run|];
    cbv beta;destruct (A_hsiteSA.choiceDA n d0) as [?v ?next] eqn:?pick;cbn [fst snd] in * end).
  unfold DeflateChoicesA.arguments in tuple |- *. injection tuple as <- <- <- <- <-. exact finish.
Qed.
End Bind.
