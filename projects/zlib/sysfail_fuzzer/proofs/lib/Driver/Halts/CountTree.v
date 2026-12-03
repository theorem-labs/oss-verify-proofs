(* SPDX-License-Identifier: MIT *)
From OSSVerify.zlib.sysfail_fuzzer Require ScriptedShapes.
From Stdlib Require Import ZArith List Lia.
From stdpp.bitvector Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence HaltsAllowed.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import
  ITree Nodes MState Decode Image InitMem OldShims NodesEvs OpenSafeR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import
  Prelim Monad MSafe MSafeP Stdio Malloc PState Driver Prog StepB KLink ModelInv Gap EKSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AssembleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ProgD ZArmsModelS SysOkInstD Run27InstD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ModelOKD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require PlainModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import
  ExitIn VmNoExit NoExitDrv InstNoExit ProgExit HaltsExit PrintfNoExit CountMain.
Import ITree.Exc ListNotations.
Open Scope Z_scope.

#[local] Abbreviation program := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ProgD.progDsl ZS KD KI KG SD SI SG SF).

 
Lemma tnf_safe {A} (t : itree node A) mo :
  tnf t mo <-> tsafe nstep NF t mo.
Proof.
  revert mo. induction t as [r|n k IH]; intros mo; cbn; [tauto|].
  split; intros [H K]; split; try exact H; intros rsp mo' evs Step.
  - exact (proj1 (IH rsp mo') (K rsp mo' evs Step)).
  - exact (proj2 (IH rsp mo') (K rsp mo' evs Step)).
Qed.

Lemma masked_count_status code mo :
  0 <= code <= 251 -> exit_in ScriptedShapes.Exits.count_status (NExit code) mo.
Proof.
  intros Hr. unfold exit_in, ScriptedShapes.Exits.count_status. apply in_map_iff.
  exists (Z.to_nat code). split; [| apply in_seq; lia].
  rewrite Z2Nat.id by lia. apply bv_eq.
  rewrite bv_and_unsigned, !Z_to_bv_unsigned.
  change (bv_wrap 64 255) with (Z.ones 8). rewrite Z.land_ones by lia.
  change (bv_wrap 64 code) with (code mod 18446744073709551616).
  rewrite !Z.mod_small by lia. reflexivity.
Qed.

Local Definition never_forced :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ModelOKD.never_forced_DSL
    ZS KD KI KG SD SI SG SF ZArmsModelS.libinvS AssembleP.asm_am_P
    (PlainModel.keeps_syscalls SCP)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSW27_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.PS_OF_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_def_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_inf_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_gz_at
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KTIE_at SCP)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KTIE27_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Run27InstD.KRUN27_at.

Theorem tree_count_status segs pc ph rs lim en inp :
  0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR ->
  live_bytes (segments_reserved segs) <= 2^30 ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2^33 ->
  2^31 <= lim -> valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  tsafe nstep (exit_in ScriptedShapes.Exits.count_status) (program segs rs inp en) (mo0 segs lim en inp).
Proof.
  intros Hpos Hceil Hfloor Hlive Hlow Hlim Hen Hin.
  pose proof (proj2 (never_forced segs pc ph rs lim en inp Hpos Hceil Hfloor Hlive
    Hlim Hen Hin Hlow)) as Hnf. apply tnf_safe in Hnf.
  assert (G : GI [] (ps_init (reservedZ segs) (entry_atop en)) (mo0 segs lim en inp)
              /\ lowest_fd_none (m_fds (mo0 segs lim en inp)) = false).
  { destruct en as [sp brk mb dr]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hin) in Hen.
    destruct Hen as ((HspL & HspH & _) & Hbrk & (Hmb & _) & _).
    unfold mo0, entry_atop. cbn [en_brk en_mmap_base en_sp]. split.
    - eapply GI_init; [exact Hbrk|exact Hpos|split; assumption|reflexivity|exact Hceil|
        exact Hlow|exact Hmb|exact (vie_reader _ Hin)|exact (vie_image _ Hin)].
    - reflexivity. }
  destruct Hin as (Hargv & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ProgD.progDsl,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ProgD.progD_itree in Hnf |- *.
  apply tsafe_ebind in Hnf as [Hnf _]. apply tsafe_ebind. split; [| intros tr [[] s] mo _].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ProgD.prog_withD in Hnf |- *.
  unfold mbind at 1 in Hnf. unfold mbind at 1.
  apply tsafe_ebind in Hnf as [_ Hcont].
  apply tsafe_ebind. split; [apply noexit_exit_in, nx_startup|].
  intros tr1 [u s1] mo1 P1.
  pose proof (mspec_tpath _ _ _ _ _ _ _ _ _ (startup_GI_fd []) G P1) as G1.
  specialize (Hcont _ _ _ P1). cbv beta in Hcont |- *. cbn [fst snd] in Hcont |- *.
  unfold mbind at 1 in Hcont. unfold mbind at 1.
  apply tsafe_ebind in Hcont as [Hm _]. apply tnf_safe in Hm.
  apply tsafe_ebind. split.
  - apply noexit_exit_in.
    exact (ProgExit.nx_main ZS KD KI KG SD SI SG SF (ARM_NOEXIT_fin SCP)
      (hx_ser_noexit SD SI SG SF) rs _ s1).
  - intros tr2 [code s2] mo2 P2. cbv beta. cbn [fst snd].
    pose proof (main_count_range rs _ (argv_Z_short _ Hargv) (argok_argv_Z _ Hargv)
      s1 mo1 G1) as W.
    pose proof (twf_tpath _ _ _ _ _ _ (twfP_transfer _ _ _ W Hm) P2) as Hcode.
    unfold exit_model, mbind. apply tsafe_ebind. split; [apply noexit_exit_in, nx_io_exit|].
    intros tr3 [u3 s3] mo3 _. cbv beta. cbn [fst snd]. unfold msys, enode. cbn [tsafe].
    split; [apply masked_count_status; exact Hcode|]. intros rsp mo4 evs Hst. destruct Hst.
Qed.
