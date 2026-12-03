                                  
                                                                                 
                                                                                                                   
                                                                                                                     
                                                                                                                    
                                                                                                                    
                                                                               
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require OpenSafeR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require ModelInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStartA MokLogicFdsA.
Import ListNotations.
Open Scope Z_scope.

Lemma openg_start : forall V sp inp mo, valid_input_either inp ->
  D17b.ASU.MainEntry.amodel V sp (in_fs inp) (in_cwd inp) (in_channel_reader inp) mo ->
  D17b.ASU.MokA.MokLogicFdsA.OPENG (nth 1 (map (map bv_unsigned) (in_argv inp)) []) (D17b.ASU.AsanTopDefs.demat mo).
Proof.
  intros V sp inp mo HVI AM.
  pose proof (TopLevel.valid_input_either_image _ HVI) as Hvim.
  assert (HVA : valid_argv (in_argv inp)) by (destruct HVI as (HVA & _); exact HVA).
  split; [| split; [exact (D17b.ASU.MokA.MokStartA.minvA_demat V sp inp mo HVI AM)| split]].
  - split.
    + change (m_fs (D17b.ASU.AsanTopDefs.demat mo)) with (m_fs mo). change (m_cwd (D17b.ASU.AsanTopDefs.demat mo)) with (m_cwd mo).
      rewrite (D17b.ASU.MainEntry.am_fs _ _ _ _ AM), (D17b.ASU.MainEntry.am_cwd _ _ _ _ AM).
      exact (OpenSafeR.fs_launch_of_valid_image inp Hvim).
    + change (m_fds (D17b.ASU.AsanTopDefs.demat mo)) with (m_fds mo). rewrite (D17b.ASU.MainEntry.am_fds _ _ _ _ AM).
      exact OpenSafeR.no_dev_fds_init3.
  - exact (ModelInv.argok_argv_Z (in_argv inp) HVA).
  - change (m_fds (D17b.ASU.AsanTopDefs.demat mo)) with (m_fds mo). rewrite (D17b.ASU.MainEntry.am_fds _ _ _ _ AM).
    vm_compute. reflexivity.
Qed.
