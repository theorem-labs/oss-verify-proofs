(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtUSinvRt — pc-inflate            (the 1.3.1 UBSan round-trip row, G2-U; unit-d's split       ,          
    s4).  NEW.
    The U twin of       's                    (live): the UBSan whole tree's junk-Pick invariance at the run's own step
    relation [nstep_rt], in the form unit-d's ZL2W/RtURow takes (its        note s3, word for word): [u_ppick_rt],
    Lib/ITreeInvS's [ppick_inv] for RtWireU's whole tree (with its set_tid head) at TopLevel.mo0 of the UBSan image
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs) at
      ShippedBudgets.lim_target, at every fuel and valid entry.
    Substitutions from       's text: RI.rt_psegs ->
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs; W.rt_whole /
      W.rt_main_exit -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_whole /
    rtu_main_exit; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.pstage ->
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U; PR.moE ->
      RtUEntry.moEU; RPT.sP0 -> RtUEntry.sU0;
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainLawsRt.HRt_entry ->
    RtUEntry.HRt_entryU; lim_source -> lim_target; SrcM.init_pc / phdrs -> the UBSan target's M.init_pc / phdrs.
    The run-premise lemmas (tglob_PhiPl_rt, no_tstuck_rt) and J's silent instance at nstep_rt are image-free and are
    restated here word for word, so this text reads no plain-image text.
    - [u_sinv_moEU]: W5D/RtSinvDrvRt's [rt_sinv_rt] at the plain allocator RtPairA.alP with unit-d's demonic laws at
      nstep_rt (ZL2W/RtPlainLawsRt.plain_laws_rt; rt_sinv_rt is generic in the stage), from moEU (heap: HRt_entryU);
    - [u_ppick_rt]: through the set_tid head, then ITreeInvS.ppick_inv_of_sinv. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog ubsan_halts.Spec.Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim
  UbsanAgrees.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.Lib.ITreeInvS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5D.RtSinvDrvRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2.RtPairPlain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainLawsRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtUEntry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtWireU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtTopUStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtCuSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.


(** ** 1. The run premises at nstep_rt (image-free; RtPlainSinvRt's, word for word) *)

Lemma tglob_PhiPl_rt : forall {R} (t : itree node R) mo, tglob nstep_rt
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl t mo.
Proof.
  intros R t. induction t as [r | n k IH | k IH]; intros mo; cbn [tglob].
  - exact I.
  - split; [exact I|]. intros rsp mo' evs _. apply IH.
  - intros bs. apply IH.
Qed.

Lemma no_tstuck_rt : forall {R} (t : itree node R) mo tr, ~ tstuck nstep_rt t mo tr.
Proof.
  intros R t. induction t as [r | n k IH | k IH]; intros mo tr H; cbn [tstuck] in H.
  - exact H.
  - destruct H as [(_ & Hm & (rsp & mo' & evs & Hn) & Hno) | (rsp & mo' & evs & tr' & _ & Ht & _)].
    + apply (Hno rsp mo' evs). destruct n; cbn in Hm; try contradiction; exact Hn.
    + exact (IH rsp mo' tr' Ht).
  - destruct H as [bs H]. exact (IH bs mo tr H).
Qed.

(** J's silent instance (W5D/SilentJA's three facts) at nstep_rt *)
Lemma silent_obs_rt : forall n, obs_node n -> ~ mem_node n.
Proof. intros n Ho Hm. destruct n; cbn in Ho, Hm; tauto. Qed.

Lemma silent_exit_rt : forall c, ~ mem_node (NExit c).
Proof. intros c Hm. exact Hm. Qed.

Lemma silent_noev_rt : forall n mo1 rsp mo2 evs, mem_node n -> nstep_rt n mo1 rsp mo2 evs -> evs = [].
Proof.
  intros n mo1 rsp mo2 evs Hm Hs.
  destruct n; cbn in Hm; try contradiction; unfold nstep_rt in Hs; cbn [nstep] in Hs; destruct Hs as [He _]; exact He.
Qed.

(** ** 2. sinv at nstep_rt for the UBSan whole program from the U entry model *)

Theorem u_sinv_moEU : forall {CE : Ceiling} cu u2win fuel argv v inp t b mb sp,
  0 < bv_unsigned t < PID_MAX_ENVELOPE -> valid_brk
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs b -> bv_unsigned sp -
    stack_max_size = alloc_ceiling ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5D.ImplJA.sinv nstep_rt nexit mem_node (rt_whole_g alP
    cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U fuel argv
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp inp t)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5D.ImplJA.kexc (fun (_ : Empty_set) (_ :
      Prog.PState) (_ : Model) => t_nil)).
Proof.
  intros CE cu u2win fuel argv v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi.
  Time apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5D.RtSinvDrvRt.rt_sinv_rt mem_node
    silent_obs_rt silent_exit_rt silent_noev_rt
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainLawsRt.HRt alP
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainLawsRt.plain_laws_rt
           cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U fuel
             argv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv v b mb sp inp t)).
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.HRt_entryU v inp t b mb sp Ht Hb
    Hsp Hmb Hcr Hvi).
  - apply tglob_PhiPl_rt.
  - intros tr. apply no_tstuck_rt.
Qed.

(** RtWireU's main-then-exit IS the generic whole program at the U stage (RtPlainSinvRt's two lemmas, at PSTAGE_U) *)
Lemma rtu_whole_g_main : forall (CE : Ceiling) cu u2win (fuel : nat) (argv : list (list Z)),
  rt_whole_g (@alP CE) cu u2win
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U fuel argv
  = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.main_model
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io Prog.raw_malloc
        Prog.raw_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U
        Prog.alloc_init
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.run_g
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.rt_prog_s cu u2win fuel))
           Prog.alloc_count argv)
      (fun code => Driver.exit_model
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io code).
Proof.
  intros CE cu u2win fuel argv. unfold rt_whole_g.
  Time change (rt_main_g (@alP CE) cu u2win
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U fuel argv)
    with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.main_model
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io Prog.raw_malloc
      Prog.raw_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U
      Prog.alloc_init
            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.run_g
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.rt_prog_s cu u2win fuel))
              Prog.alloc_count argv).
  reflexivity.
Qed.

Lemma rtu_main_exit_whole : forall (CE : Ceiling) (fuel : nat) (argv : list (list byte)),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_main_exit CE fuel argv
  = rt_whole_g (@alP CE) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U fuel (Prog.argv_Z
    argv).
Proof.
  intros CE fuel argv. rewrite rtu_whole_g_main. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_main_exit,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_run.
  (* the two exits differ only in the IO record's diag field, which exit_model never reads *)
  unfold Driver.exit_model. cbn [Driver.io_exit
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io_S Driver.io_S].
  Time reflexivity.
Qed.

(** ** 3. THE G2-U STATEMENT (unit-d        s3, word for word) *)

Theorem u_ppick_rt : forall (fuel : nat) (en : ExecEntry) (inp : ProcInput),
  valid_entry (mkImage OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.M.init_pc
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.M.phdrs)
    en inp ->
  valid_input inp ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.Lib.ITreeInvS.ppick_inv node nstep_rt nexit
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_whole (ceiling_of_sp
      (bv_unsigned (en_sp en))) fuel (in_argv inp)
       (Prog.ps_init (Prog.reservedZ
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs)))
    (TopLevel.mo0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs
      Equivalence.ShippedBudgets.lim_target en inp).
Proof.
  intros fuel [sp brk mb draw] inp VE VI.
  rewrite (valid_entry_sv48 _ _ _ (valid_input_va_size _ VI)) in VE.
  destruct VE as (VSP & VB & VMB & _). cbn [en_sp en_brk en_mmap_base en_draw] in *.
  set (CE0 := ceiling_of_sp (bv_unsigned sp)).
  assert (Hsp : bv_unsigned sp - stack_max_size = @alloc_ceiling CE0).
  { subst CE0. destruct VSP as (SPL & SPH & SP16). unfold sp_window_lo, sp_window_hi in *.
    rewrite (ceiling_of_sp_eq (bv_unsigned sp)) by lia. unfold stack_max_size. lia. }
  (* the set_tid head *)
  unfold TopLevel.mo0. cbn [en_sp en_brk en_mmap_base en_draw].
  Time (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_whole,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys, enode;
        cbn [ebind bind OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.Lib.ITreeInvS.ppick_inv]).
  intros rsp mo' evs Hst. unfold nstep_rt in Hst. cbn [nstep] in Hst.
  destruct Hst as (_ & t & -> & Htid).
  (* lps 7706: the vDSO setter keeps the process subsystem *)
  change (m_tid (with_vdso _ ?mm)) with (m_tid mm) in Htid.
  rewrite m_tid_init_model in Htid. destruct Htid as (Ht & ->).
  unfold dec_set_tid. cbn [eff0].
  destruct ((0 <? bv_unsigned t) && (bv_unsigned t <? PID_MAX_ENVELOPE)); [| exact I].
  Time cbn [bind fst snd].
  (* in range: the whole program from the U entry model *)
  Time rewrite (rtu_main_exit_whole CE0 fuel (in_argv inp)).
  change (with_tid t (with_vdso (LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_run_init (ed_vdso draw)) (init_model
    (segments_reserved OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs) brk
    mb sp Equivalence.ShippedBudgets.lim_target inp)))
    with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.moEUv
      (LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_run_init (ed_vdso draw)) brk mb sp inp t).
  change (Prog.ps_init (Prog.reservedZ
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs)) with
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.Lib.ITreeInvS.ppick_inv_of_sinv nstep_rt nexit
    mem_node _ _
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5D.ImplJA.kexc (fun (_ : Empty_set) (_ :
             Prog.PState) (_ : Model) => t_nil))).
  - intros r mo'' tr. destruct r; cbn; tauto.
  - Time exact (@u_sinv_moEU CE0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec fuel (Prog.argv_Z (in_argv
    inp)) (LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_run_init (ed_vdso draw)) inp t brk mb sp Ht VB Hsp
                (proj1 VMB) (valid_input_channel_reader inp VI) (valid_input_image inp VI)).
Qed.
