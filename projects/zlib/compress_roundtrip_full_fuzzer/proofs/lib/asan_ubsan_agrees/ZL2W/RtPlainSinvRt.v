(** * ZL2W.RtPlainSinvRt —                   (row 1 step 1, G2; unit-d        /        /       ,           s7).  NEW.
    The plain whole tree's junk-Pick invariance at the plain run's own step relation [nstep_rt], in the form unit-d's
    ZL2W/RtPlainRow takes (      , word for word): [plain_ppick_rt], Lib/ITreeInvS's [ppick_inv] for RtWire131's
    whole tree (with its set_tid head) at TopLevel.mo0 at ShippedBudgets.lim_source, at every fuel and valid entry.
    - [plain_sinv_moE]: W5D/RtSinvDrvRt's [rt_sinv_rt] at the plain allocator RtPairA.alP with unit-d's demonic laws at
      nstep_rt (ZL2W/RtPlainLawsRt.plain_laws_rt) and J's silent instance mem_node, from the plain entry model
      RtPlainPair.moE (heap: RtPlainLawsRt.HRt_entry); its two run premises are free at nstep_rt:
      [tglob_PhiPl_rt] (PhiPl asks nothing) and [no_tstuck_rt] (a stop needs a memory node that has an nstep answer
      but no nstep_rt answer, and for every node but NOpen nstep_rt IS nstep);
    - [plain_ppick_rt]: through the set_tid head (an answer outside lps's tid range decodes to None, a [Ret Unr]
      leaf; in range the continuation is RtPlainTop.wholeP from moE), then ITreeInvS.ppick_inv_of_sinv. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtPairSim RtPairA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ITreeInvS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.RtSinvDrvRt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainLawsRt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module IS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ITreeInvS expanded *)
(* kitfix4 alias stage: Module IJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA expanded *)
(* kitfix4 alias stage: Module SDR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.RtSinvDrvRt expanded *)
(* kitfix4 alias stage: Module PP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain expanded *)
(* kitfix4 alias stage: Module RLR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainLawsRt expanded *)
(* kitfix4 alias stage: Module PR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair expanded *)
(* kitfix4 alias stage: Module RPT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop expanded *)
(* kitfix4 alias stage: Module W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire131 expanded *)
(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage expanded *)
(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module CSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec expanded *)
(* kitfix4 alias stage: Module TR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt expanded *)
(* kitfix4 alias stage: Module SrcM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M expanded *)

(** ** 1. The run premises at nstep_rt *)

Lemma tglob_PhiPl_rt : forall {R} (t : itree node R) mo, tglob nstep_rt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl t mo.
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

(** ** 2. sinv at nstep_rt for the plain whole program from the plain entry model *)

Theorem plain_sinv_moE : forall {CE : Ceiling} cu u2win fuel argv v inp t b mb sp,
  0 < bv_unsigned t < PID_MAX_ENVELOPE -> valid_brk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage.rt_psegs b -> bv_unsigned sp - stack_max_size = alloc_ceiling ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.sinv nstep_rt nexit mem_node (rt_whole_g alP cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel argv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv v b mb sp inp t)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.kexc (fun (_ : Empty_set) (_ : Prog.PState) (_ : Model) => t_nil)).
Proof.
  intros CE cu u2win fuel argv v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi.
  Time apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.RtSinvDrvRt.rt_sinv_rt mem_node silent_obs_rt silent_exit_rt silent_noev_rt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainLawsRt.HRt alP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainLawsRt.plain_laws_rt
           cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel argv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv v b mb sp inp t)).
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainLawsRt.HRt_entry v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi).
  - apply tglob_PhiPl_rt.
  - intros tr. apply no_tstuck_rt.
Qed.

(** RtWire131's main-then-exit IS RtPlainTop's whole program at the spec's compressor (unit-d         by reflexivity) *)
(* first at an ABSTRACT compressor (RtExit02A's change, which is cheap there), then at the spec's by unfolding only *)
Lemma rt_whole_g_main : forall (CE : Ceiling) cu u2win (fuel : nat) (argv : list (list Z)),
  rt_whole_g (@alP CE) cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel argv
  = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.mbind
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.main_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io Prog.raw_malloc Prog.raw_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage Prog.alloc_init
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.run_g (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.rt_prog_s cu u2win fuel)) Prog.alloc_count argv)
      (fun code => Driver.exit_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io code).
Proof.
  intros CE cu u2win fuel argv. unfold rt_whole_g.
  Time change (rt_main_g (@alP CE) cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel argv)
    with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.main_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io Prog.raw_malloc Prog.raw_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage Prog.alloc_init
            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.run_g (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.rt_prog_s cu u2win fuel)) Prog.alloc_count argv).
  reflexivity.
Qed.

Lemma rt_main_exit_whole : forall (CE : Ceiling) (fuel : nat) (argv : list (list byte)),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_main_exit CE fuel argv = rt_whole_g (@alP CE) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z argv).
Proof.
  intros CE fuel argv. rewrite rt_whole_g_main. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_main_exit, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_run.
  (* the two exits differ only in the IO record's diag field, which exit_model never reads *)
  unfold Driver.exit_model. cbn [Driver.io_exit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io_S Driver.io_S].
  Time reflexivity.
Qed.

(** ** 3. THE G2 STATEMENT (unit-d       , word for word) *)

Theorem plain_ppick_rt : forall (fuel : nat) (en : ExecEntry) (inp : ProcInput),
  valid_entry (mkImage OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage.rt_psegs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs) en inp ->
  valid_input inp ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ITreeInvS.ppick_inv node nstep_rt nexit
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp)
       (Prog.ps_init (Prog.reservedZ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage.rt_psegs)))
    (TopLevel.mo0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage.rt_psegs Equivalence.ShippedBudgets.lim_source en inp).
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
  Time (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_whole, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.mbind,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.msys, enode;
        cbn [ebind bind OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ITreeInvS.ppick_inv]).
  intros rsp mo' evs Hst. unfold nstep_rt in Hst. cbn [nstep] in Hst.
  destruct Hst as (_ & t & -> & Htid).
  (* lps 7706: the vDSO setter keeps the process subsystem *)
  change (m_tid (with_vdso _ ?mm)) with (m_tid mm) in Htid.
  rewrite m_tid_init_model in Htid. destruct Htid as (Ht & ->).
  unfold dec_set_tid. cbn [eff0].
  destruct ((0 <? bv_unsigned t) && (bv_unsigned t <? PID_MAX_ENVELOPE)); [| exact I].
  Time cbn [bind fst snd].
  (* in range: the whole program (RtPlainTop's wholeP form) from the plain entry model *)
  Time rewrite (rt_main_exit_whole CE0 fuel (in_argv inp)).
  change (with_tid t (with_vdso (LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_run_init (ed_vdso draw)) (init_model (segments_reserved OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage.rt_psegs) brk mb sp Equivalence.ShippedBudgets.lim_source inp)))
    with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv (LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_run_init (ed_vdso draw)) brk mb sp inp t).
  change (Prog.ps_init (Prog.reservedZ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage.rt_psegs)) with OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ITreeInvS.ppick_inv_of_sinv nstep_rt nexit mem_node _ _
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.kexc (fun (_ : Empty_set) (_ : Prog.PState) (_ : Model) => t_nil))).
  - intros r mo'' tr. destruct r; cbn; tauto.
  - Time exact (@plain_sinv_moE CE0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec fuel (Prog.argv_Z (in_argv inp)) (LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_run_init (ed_vdso draw)) inp t brk mb sp Ht VB Hsp
                (proj1 VMB) (valid_input_channel_reader inp VI) (valid_input_image inp VI)).
Qed.
