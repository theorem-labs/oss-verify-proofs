(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlan. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanSound. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanInit.
Import ListNotations. Import AX2. Import AP. Import APS.
Open Scope Z_scope.

Definition LIMIT_T : Z := target_alloc_limit.

Lemma LIMIT_le_T : AsanInit.LIMIT <= LIMIT_T.
Proof. unfold AsanInit.LIMIT, LIMIT_T. vm_compute. discriminate. Qed.

Lemma cs_ok_limit : forall SEGS A LIM LIM' SINV argH FS0 E cs R FULL model,
  cs_ok SEGS A LIM SINV argH FS0 E cs R FULL model -> LIM' <= vm_limit (m_vmmaps model) ->
  cs_ok SEGS A LIM' SINV argH FS0 E cs R FULL model.
Proof. intros SEGS A LIM LIM' SINV argH FS0 E cs R FULL model H HL. destruct H. constructor; assumption. Qed.
