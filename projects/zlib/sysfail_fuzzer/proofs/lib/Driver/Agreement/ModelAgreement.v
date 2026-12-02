(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Prelim PState Prog MSafe Stdio PTotal ModelInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AssembleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import RunDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require KillTblSA ZArmsAInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsModelSA ArmSpec CapsD SysOkInstD InstFactsS Run27InstD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require ScratchAddress PlainModel SanitizedArms SanitizedDispatch SanitizedMain.
Module SArm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.
Module Scaps := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.CapsD.
Open Scope Z_scope.

Local Lemma library_count d : SArm.dinv d -> ZArmsModelS.libinvS d ->
  Z.of_nat (length (DState.d_blocks d)) <= Scaps.LIB_CAP.
Proof.
  intros Hd Hl. exact (SArm.lf_count _ (SArm.li_facts _ _ _ _ _ AssembleP.asm_am_P d Hd Hl)).
Qed.

Section Main.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Variable steps : forall k, (k < 59)%N -> k <> 27%N -> SanitizedDispatch.arm_at resv k.

  Definition mains_agree (sc : Z) :=
    SanitizedMain.main_modelD_pairA
      resv ZS KD KI KG SD SI SG SF ZArmsModelS.libinvS AssembleP.asm_am_P
      (PlainModel.keeps_syscalls SCP) SysOkInstD.KSW27_at SysOkInstD.PS_OF_at
      SysOkInstD.KSWK_def_at SysOkInstD.KSWK_inf_at SysOkInstD.KSWK_gz_at
      (SysOkInstD.KTIE_at SCP) SysOkInstD.KTIE27_at Run27InstD.KRUN27_at
      library_count (fun d H => proj1 H) InstFactsS.LIBINV_OKH_S
      (ZArmsModelSA.ZSTEPSA resv sc) (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
      ltac:(rewrite (ScratchAddress.asan_steps_sc resv sc AddrAS.d_sc_io); exact steps)
      (ZArmsAInstSA.HKd_inst resv) (ZArmsAInstSA.HKi_inst resv) (SanitizedArms.kill_gz resv)
      (KillTblSA.HKEEP1_zkill_def nstep PhiP raw_malloc raw_free)
      (KillTblSA.HKEEP1_zkill_inf nstep PhiP raw_malloc raw_free)
      (KillTblSA.HKEEP1_zkill_gz nstep PhiP raw_malloc raw_free).
End Main.
