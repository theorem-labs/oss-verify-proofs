(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGenSA.
 
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Nodes InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require SpinAlgU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require AcctCore ExecF ITreeAU2 ITreeAU2s NodesA J1RunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require MokAstepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require CanonicalTraces FootprintStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainEntry MainEntryT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pBase MainCliA MainMachineA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require MokSA AsanTopDefsSA CanonicalEntryA.
From OSSVerify.zlib.sysfail_fuzzer Require Images.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ImageSegments.
Local Open Scope Z_scope.

Theorem main_realizes
  (driver : forall rc resv, @MainCliA.driver_with_slot rc resv (@AsanTopDefsSA.RUN_SA rc resv))
  (safe : forall rc en inp w V m mo, @MokSA.MOK_SA rc en inp w V m mo)
  (room : forall rc en inp w V m mo, @MokSA.ROOM_SA rc en inp w V m mo) :
  CanonicalTraces.main_realizes Images.asan_ubsan MainEntryT.amain_atT.
Proof.
  intros en inp HE HI ms mo [entry limit].
  destruct entry as (w & V & m & Ems & HV & (E0 & E6 & E10 & Esp & E1 & E2 & E3 & E7 & E4 & E5 & E8 & E9)
    & MF & PF & MI & ST & HID & SH0 & AM & AC & AX).
  change (ms = MainMachineA.entry_machine en inp V m) in Ems. subst ms.
  assert (SEGS : run_segments (img_segments Images.asan_ubsan) inp (en_sp en) (en_mmap_base en) =
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en)) by (unfold run_segments; rewrite ImageSegments.combined; reflexivity).
  cbv zeta. rewrite SEGS.
  assert (J : A_j2pBase.j2at en inp w V m mo) by (constructor; assumption).
  assert (SP : valid_sp (en_sp en)).
  { destruct en. pose proof (proj1 HE) as H.
    rewrite (TopLevel.valid_input_either_va_size _ HI) in H. exact H. }
  assert (launch : entry_launch_ok_va (in_va_size inp)
    (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp).
  { destruct en; exact (proj2 (proj2 (proj2 (proj2 HE)))). }
  set (rc := run_consts_of en (Z_to_bv 64 (entry_canary en)) SP).
  assert (AT : @ATOP rc = bv_unsigned (en_sp en) - stack_max_size) by reflexivity.
  assert (sec : @SECRET rc = entry_secret en) by reflexivity.
  pose proof (proj1 HI) as argv. pose proof (proj1 (proj2 HI)) as env.
  rewrite (TopLevel.valid_input_either_va_size _ HI) in launch.
  destruct (safe rc en inp w V m mo J AT sec argv HI limit SP env launch) as (RNG & A & nmax & (fp & mat & minv) & TS).
  destruct (@CanonicalEntryA.traces rc en inp w V m mo Images.asan_ubsan HE HI J AT sec limit
    (room rc en inp w V m mo)) as [EQ LEAVES].
  pose proof (@MainMachineA.main_machine rc en inp V m w mo RNG J AT SP argv env launch sec fp (driver rc _)) as IMPL.
  assert (SB : AcctCore.same_but_mat (AsanTopDefsSA.demat mo) mo).
  { unfold AcctCore.same_but_mat, AsanTopDefsSA.demat. destruct mo as [fd [mp lzz mt] io fs pr lm tm]; reflexivity. }
  eapply SpinAlgU2.srz_conseq.
  - eapply (J1RunA.tree_atA2_run OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs (vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en))
      nmax AProto.fstepS MokGenSA.alw_stepA_SA (TopLevel.vdso_nonexec _ _ _)
      (MokAstepA.astepA_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en)))
      (@AsanTopDefsSA.t_startSA rc en inp V) RNG A _ (MainMachineA.entry_machine en inp V m)
      (AsanTopDefsSA.demat mo) mo).
    unfold ITreeAU2s.tree_atA2.
    split; [exact IMPL|]. split; [exact LEAVES|].
    split; [rewrite <- (AcctCore.same_but_mat_halted _ _ SB); exact (MainEntry.am_halted _ _ _ _ AM)|].
    split; [exact minv|]. split.
    + eapply FootprintStep.weaken_footprint_step; [exact FootprintStep.combined_recorded_footprint_step|exact TS].
    + unfold ITreeAU2.mrel. split; [exact SB|].
      split; [unfold AsanTopDefsSA.demat; destruct mo as [fd [mp lzz mt] io fs pr lm tm]; reflexivity|].
      split; [exact (MainEntry.am_mat_nodup _ _ _ _ AM)|exact mat].
  - intro tr. symmetry. exact (EQ tr).
Qed.
