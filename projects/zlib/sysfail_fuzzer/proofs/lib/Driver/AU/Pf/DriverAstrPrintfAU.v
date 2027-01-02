(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrOperationsAU GzipPrintfCallerAU GzipPrintfCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Notation weak := LibRepFullA.librepFullA.
Local Notation strong := DriverAstrRepAU.rep.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Section Driver.
Context {rc:runConstT}.

Lemma returned F FB k d m sv gp tp r sx Rx ms :
  ArmStmtSAU.arm_postSAU weak HP AI F FB k d m sv gp tp r sx Rx ms ->
  KeepDefsSAU.astr_okSAU (ms_mem ms) ->
  ArmStmtSAU.arm_postSAU strong HP AI F FB k d m sv gp tp r sx Rx ms.
Proof.
  destruct r as [rc0 dy]. cbv beta iota zeta delta [ArmStmtSAU.arm_postSAU]. intros out valid.
  repeat lazymatch type of out with ex _ => let a:=fresh in destruct out as [a out];exists a end.
  destruct out as (-> & frm & range & memory & frame & slot & agrees & model).
  split; [reflexivity|]. split; [exact frm|]. split; [exact range|].
  split; [apply DriverAstrRepAU.memory;exact (conj memory valid)|].
  exact (conj frame (conj slot (conj agrees model))).
Qed.

Local Lemma at_state {X:Type} R (before after:Monad.M ModelA.PStateA X) s post ms :
  before s = after s -> I.implMDA R after s post ms -> I.implMDA R before s post ms.
Proof. unfold I.implMDA. intros -> done;exact done. Qed.

Theorem operation resv : GzipPrintfCallAU.native resv -> DriverAstrOperationsAU.operation resv 48%N.
Proof.
  intros native F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok sp bk fp mem len df dk di room nb rsv -> -> frm cap gr kit.
  destruct (proj1 (DriverAstrRepAU.memory _ _ _ _ _) mem) as [old valid].
  pose proof (GzipPrintfCallerAU.operation_keep resv native F FB R d s lo mid sv ra _ _ t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m (conj ok (conj sp (conj bk (conj len rsv)))) fp old df dk di room
    eq_refl eq_refl frm gr kit valid) as runs.
  eapply at_state; [exact (GzipModel.capped_step resv AddrAUS.d_sc_io 48 d s ltac:(lia) (cap ltac:(lia)))|].
  eapply K.implMDA_mono; [exact runs|].
  intros r sx Rx ms [[ext out] kept]. split; [exact ext|eapply returned;eassumption].
Qed.
End Driver.
