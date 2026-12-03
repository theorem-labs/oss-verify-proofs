(* SPDX-License-Identifier: MIT *)
(* The open guard at the start (beside DRV_T): at the start main is entered from,
   the api driver's open of argv[1] has its guard (MokLogicFdsA.OPENG): the model's run invariant OpenSafeR.MX (the
   input image's launch clauses on the file system: Run.valid_image inside valid_input_either; the three channels: no
   device descriptor), minvA (MokStartA.minvA_demat), argv[1]'s argok (ModelInv.argok_argv_Z: a valid operand has no
   slash, is not "..", has no NUL) and a free descriptor (the three channels). So argv[1] cannot resolve to a device
   (Run.valid_argv and the device clauses of valid_image): no spec question. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require OpenSafeR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require ModelInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokStartA MokLogicFdsA.
Import ListNotations.
Open Scope Z_scope.

Lemma openg_start : forall V sp inp mo, valid_input_either inp ->
  MainEntry.amodel V sp (in_fs inp) (in_cwd inp) (in_channel_reader inp) mo ->
  MokLogicFdsA.OPENG (nth 1 (map (map bv_unsigned) (in_argv inp)) []) (AsanTopDefs.demat mo).
Proof.
  intros V sp inp mo HVI AM.
  pose proof (TopLevel.valid_input_either_image _ HVI) as Hvim.
  assert (HVA : valid_argv (in_argv inp)) by (destruct HVI as (HVA & _); exact HVA).
  split; [| split; [exact (MokStartA.minvA_demat V sp inp mo HVI AM)| split]].
  - split.
    + change (m_fs (AsanTopDefs.demat mo)) with (m_fs mo). change (m_cwd (AsanTopDefs.demat mo)) with (m_cwd mo).
      rewrite (MainEntry.am_fs _ _ _ _ AM), (MainEntry.am_cwd _ _ _ _ AM).
      exact (OpenSafeR.fs_launch_of_valid_image inp Hvim).
    + change (m_fds (AsanTopDefs.demat mo)) with (m_fds mo). rewrite (MainEntry.am_fds _ _ _ _ AM).
      exact OpenSafeR.no_dev_fds_init3.
  - exact (ModelInv.argok_argv_Z (in_argv inp) HVA).
  - change (m_fds (AsanTopDefs.demat mo)) with (m_fds mo). rewrite (MainEntry.am_fds _ _ _ _ AM).
    vm_compute. reflexivity.
Qed.
