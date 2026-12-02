(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ExitAS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require RelroLawsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StdioFilesA.
Import ListNotations.
Open Scope Z_scope.

Notation mem := (word -> option byte).

 
Lemma relro_wview8A : forall (m : mem) A, DeflPremA.relro_noneA m -> (A = AddrAS.a_dsl_vnote_v_4 \/ A = AddrAS.d_stdout) ->
  forall i, 0 <= i < 8 -> wview psegsAS m (wa (A + i)) <> None.
Proof.
  intros m A HR HA i Hi. unfold wview.
  rewrite (HR (A + i)) by (unfold ABase.ARELRO_LO, ABase.ARELRO_HI; lia).
  assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
  destruct HA as [ -> | -> ];
    destruct Ei as [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | -> ]]]]]]]; vm_compute; discriminate.
Qed.

Lemma got_std_lawA_ok : RelroLawsAS.got_std_lawA.
Proof.
  intros m HR. unfold ArmStmtSA.A_GOT_STDOUT, ArmStmtSA.A_STDOUT_CONST. split.
  - apply ExitAS.ro_cells_relroSA; [exact HR| | | cbn; tauto| vm_compute; reflexivity];
      unfold ABase.ARELRO_LO, ABase.ARELRO_HI; cbn; lia.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi.
    apply relro_wview8A; [exact HR| left; reflexivity| lia].
Qed.

Lemma stdc_lawA_ok : RelroLawsAS.stdc_lawA.
Proof.
  intros m HR. unfold ArmStmtSA.A_STDOUT_CONST. split.
  - apply ExitAS.ro_cells_relroSA; [exact HR| | | cbn; tauto| vm_compute; reflexivity];
      unfold ABase.ARELRO_LO, ABase.ARELRO_HI; cbn; lia.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi.
    apply relro_wview8A; [exact HR| right; reflexivity| lia].
Qed.
