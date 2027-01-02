(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prog AsanCtrl ModelInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require OpenSafeR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import OwnA ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.MokA Require HwFaA HighWaterA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokOwnXSA MokLogicFdsSA MokRulesSA MokRoomSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Import StartModel.
Import ListNotations.
Local Open Scope Z_scope.

Lemma open_guard mo inp : valid_input_either inp -> m_fds mo = start_fds ->
  m_fs mo = in_fs inp -> m_cwd mo = in_cwd inp -> m_channel_reader mo = in_channel_reader inp ->
  MokLogicFdsSA.OPENG (nth 1 (argv_Z (in_argv inp)) []) (demat mo).
Proof.
  intros HI FD FS CW CH. split; [|split; [split; [exact (stripped_minv _ _ HI FD FS CW CH)|reflexivity]|split]].
  - split.
    + change (m_fs (demat mo)) with (m_fs mo). change (m_cwd (demat mo)) with (m_cwd mo).
      rewrite FS, CW. exact (OpenSafeR.fs_launch_of_valid_image _ (valid_input_either_image _ HI)).
    + change (m_fds (demat mo)) with (m_fds mo). rewrite FD. exact OpenSafeR.no_dev_fds_init3.
  - apply argok_argv_Z. exact (proj1 HI).
  - change (m_fds (demat mo)) with (m_fds mo). rewrite FD. vm_compute. reflexivity.
Qed.

Lemma allocator_owner {rc : runConstT} resv prim al ctr sb pa mo :
  OWN_A resv prim al ctr [] (start_state sb pa) (demat mo) -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
  MokRulesSA.OWNA_A MokRoomSA.LIM_A [] (start_state sb pa) (demat mo).
Proof.
  intros (AK & _ & _ & _ & _ & _ & _ & _ & MI & HH & IN & OUT & ND & XS) HL.
  split; [exact AK|]. split; [exact ND|]. split; [exact IN|]. split; [exact OUT|].
  split; [exact XS|]. split; [exact HL|]. split; [split; [exact MI|reflexivity]|].
  split; [exact HH|]. split; [apply HwFaA.fa_init|apply MokOwnXSA.ownx_init].
Qed.
