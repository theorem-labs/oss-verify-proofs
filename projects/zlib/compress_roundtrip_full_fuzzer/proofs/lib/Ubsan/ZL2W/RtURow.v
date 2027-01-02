(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtURow (unit-d,           ;           s4: the 1.3.1 UBSan round-trip row, text U2).  NEW.
    [ubsan_row_target]: the UBSan TARGET run of the graded row (alloc_forced_cfg, ShippedBudgets.lim_target = 512 GiB)
    has no error, and its traces are exactly the union over lps's tids of RtPlainTop.Tdef at the target's own ceiling
    (                                  's twin at the UBSan image).  Route:
    - the machine to the tree at 512 GiB: TopLevel.run_scfg_eq and impl_lift (lps 7706: image ++ vDSO), then       's Lib/ITreeInvS.impl_run_traces_pinv_cfg
      at RtWireU.impl_rtu_from_main (premise ZTOPU) and RtWireTopU.rt_whole_fo's fuel (LIM2 <= 16 GiB <= 512 GiB), and
      ITreeFO.impl_run_safe2_cfg for no error;
    - the set_tid head (U twins of RtPlainRow's head lemmas): the tree's first node answers a tid t in range, after
      which the model is RtUEntry.moEU .. t;
    - G1 at U (ZL2W/RtUPair.u_g1) and G2 at U ([PPICK] here, pc-inflate's ZL2W/RtUSinvRt.u_ppick_rt, word for word);
    - the U tree to Tdef: ZL2W/RtUPair.u_entry_tdef_sp (the plain program at the UBSan read stage against the plain
      partner), with the no-Unr fact from the same fuel.
    [ubsan_rt_row]: THE ROW, strong_universal_error_free_T_scfg_budgets alloc_forced_cfg ShippedBudgets.lim_source
    ShippedBudgets.lim_target <plain Src image> <UBSan Tgt image> (render-98kb-rw Proof.v l.320-328, SpuriousCfgM.cfg
    being alloc_forced_cfg by conversion): the source by RtPlainRow.plain_row_source16 (no budget premise needed),
    the target by [ubsan_row_target], the two stack tops' ceilings by RtPlainPair.Tdef_ceiling (W5D/Row1EndA's
    composition). Section hypotheses: ZTOPU (RtWireU's, word for word) and PPICK. *)

From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.RegsEquiv ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITreeFO Core.Lib.ITreeInv
  Core.Lib.RegsEquivFO Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore Core.FO.RzCfg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.MSafeFORt
  UbsanAgrees.ZL2.RtPairA Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtHeapInst2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtTopUStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtMainUStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtModel14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtHalts14U.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtWireU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtWireTopU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtWireHarn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtWireHarnB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtWireMain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainNil.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtCuSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainPair.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainRow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtUEntry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtUPair.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.Lib.ITreeInvS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.


Local Notation usegs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs.
Local Notation PCU :=
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.M.init_pc.
Local Notation PHU :=
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.M.phdrs.
Local Notation L512 := Equivalence.ShippedBudgets.lim_target.
Local Notation s0 := (Prog.ps_init (Prog.reservedZ usegs)).

(** ** 1. The U tree's head: set_tid, then main and the exit *)

(** RtPairA.rt_main_g_P at the UBSan read stage (by conversion) *)
Lemma rt_main_g_PU : forall (CE : Ceiling) cu u2win fuel argv,
  rt_main_g (@alP CE) cu u2win
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U fuel argv
  = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.main_model
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io Prog.raw_malloc
    Prog.raw_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtTopUStmt.PSTAGE_U
    Prog.alloc_init
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.run_g (rt_prog_s cu u2win fuel))
        Prog.alloc_count argv.
Proof. intros. exact eq_refl. Qed.

(** the UBSan main-then-exit IS RtUPair's whole program at the spec's compressor *)
Lemma main_exit_wholeU : forall (CE : Ceiling) fuel inp s,
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_main_exit CE fuel (in_argv inp)
    s = @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUPair.wholeU CE
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec fuel inp s.
Proof.
  intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUPair.wholeU, rt_whole_g. rewrite
    rt_main_g_PU. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_main_exit,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_run.
  assert (E : (fun code : Z => Driver.exit_model (Driver.io_S Prog.ps_so Prog.set_so_ps) code)
              = (fun code : Z => Driver.exit_model
                OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io code)).
  { apply functional_extensionality. exact
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainRow.exit_io_same. }
  rewrite E. reflexivity.
Qed.

(** the whole tree's complete traces: a tid in range, then main and the exit's, from [with_tid t mo] *)
Lemma whole_ttrace_iffU : forall (CE : Ceiling) fuel argv mo, m_tid mo = None ->
  leaves_unreachable_m nstep_rt
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_whole CE fuel argv s0) mo ->
  forall full,
    ttrace nstep_rt nexit (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_whole
      CE fuel argv s0) mo full
    <-> exists t, 0 < bv_unsigned t < PID_MAX_ENVELOPE
                  /\ ttrace nstep_rt nexit
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_main_exit CE
                    fuel argv s0) (with_tid t mo) full.
Proof.
  intros CE fuel argv mo Hn HL full.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_whole,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys, ebind, enode. cbn [ITree.bind
    ttrace].
  split.
  - intros [(code & mo' & Hx & _)|(rsp & mo' & evs & tr' & Hst & Ht & ->)]; [destruct Hx|].
    cbn [nstep_rt nstep] in Hst. destruct Hst as (-> & t & -> & Hm). rewrite Hn in Hm. destruct Hm as (Ht0 & ->).
    exists t. split; [exact Ht0|]. rewrite
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainRow.dec_set_tid_eff0 t Ht0) in Ht. cbn
      [ITree.bind] in Ht. exact Ht.
  - intros (t & Ht0 & Ht). right. exists (eff0 t), (with_tid t mo), [], full.
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainRow.set_tid_step mo t Hn
      Ht0)|]. split; [| reflexivity].
    rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainRow.dec_set_tid_eff0 t Ht0). cbn
      [ITree.bind]. exact Ht.
Qed.

(** no leaf of the main from [with_tid t mo] *)
Lemma whole_leaves_mainU : forall (CE : Ceiling) fuel argv mo t, m_tid mo = None ->
  0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  leaves_unreachable_m nstep_rt
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_whole CE fuel argv s0) mo ->
  leaves_unreachable_m nstep_rt
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_main_exit CE fuel argv s0)
    (with_tid t mo).
Proof.
  intros CE fuel argv mo t Hn Ht HL tr r mo' Hp. apply (HL tr r mo').
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_whole,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys, ebind, enode. cbn [ITree.bind
    tpath].
  exists (eff0 t), (with_tid t mo), [], tr. split; [exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainRow.set_tid_step mo t Hn Ht)|]. split;
    [| reflexivity].
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainRow.dec_set_tid_eff0 t Ht). cbn
    [ITree.bind]. exact Hp.
Qed.

(** hence the entry's no-Unr fact at nstep_ok *)
Lemma unr_entryU : forall (CE : Ceiling) fuel inp mo,
  leaves_unreachable_m nstep_rt
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_main_exit CE fuel (in_argv
    inp) s0) mo ->
  forall tr mo', ~ tpath nstep_ok (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUPair.mainU CE
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec fuel inp
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.sU0) mo tr Unr mo'.
Proof.
  intros CE fuel inp mo HL tr mo' Hp. apply (HL tr Unr mo').
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_main_exit,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind. apply tpath_ebind. left.
    split; [| reflexivity].
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainRow.tpath_ok_rt _ _ _ _ _ Hp).
Qed.

(** ** 2. The target side and the row *)
Section Row.
(** RtWireU's one premise, word for word *)
Hypothesis ZTOPU : forall (CE : Ceiling) (RN : RunRnd) (fuel : nat),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtMainUStmt.rmain_stmtU CE RN
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.rtu_run (CE__ := CE) fuel).

(** G2 at U: pc-inflate's ZL2W/RtUSinvRt.u_ppick_rt, word for word *)
Hypothesis PPICK : forall (fuel : nat) (en : ExecEntry) (inp : ProcInput),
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

Theorem ubsan_row_target : forall (en : ExecEntry) (inp : ProcInput),
  valid_entry (mkImage usegs PCU PHU) en inp -> valid_input inp ->
  ~ bh_errors (run_scfg alloc_forced_cfg (mkImage usegs PCU PHU) L512 en inp)
  /\ forall tr, bh_traces (run_scfg alloc_forced_cfg (mkImage usegs PCU PHU) L512 en inp) tr
     <-> exists t, (0 < bv_unsigned t < 2 ^ 22)
                   /\ @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.Tdef
                     (ceiling_of_sp (bv_unsigned (en_sp en)))
                     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
                     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec inp t tr.
Proof.
  intros en inp VE VI.
  pose proof VE as VE'. rewrite (valid_entry_sv48 _ _ _ (valid_input_va_size _ VI)) in VE'.
  pose proof (Z.le_trans _ _ _
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireTopU.lim2_source_ok
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUEntry.L16_le_L512) as HLIM.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireTopU.rt_whole_fo
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtHeapInst2.BUD2
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtHeapInst2.NLIVE2
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtWireMain.BUD2_ok
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtWireMain.NLIVE2_ok (fun CE =>
    @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtHeapInst2.rt_heap2 CE)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtWireHarn.FOKr
              (fun CE F fuel Y d A1 A2 A3 A4 A5 =>
                 @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtWireHarnB.HFZ_rt CE
                   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtHeapInst2.BUD2
                   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtHeapInst2.NLIVE2
                   (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtHeapInst2.rt_heap2 CE) F fuel
                   Y d A1 A2 A3 A4 A5)
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtWireHarn.HRT_of_RT
                OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtModel14.rt_model14)
                OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtHalts14U.FOKr_monoU
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtHalts14U.lc_rtU L512 en inp
                HLIM VE VI) as [fuel Hw].
  destruct (etwf_fo_leaves _ _ (Hw _ _ (conj eq_refl eq_refl))) as [HL HS].
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireU.impl_rtu_from_main ZTOPU
    fuel en inp VE VI) as Himpl.
  pose proof (PPICK fuel en inp VE VI) as HPI.
  destruct en as [sp brk mb rnd]. cbn [en_sp en_brk en_mmap_base en_draw] in *.
  destruct VE' as (VSP & VBRK & VMB & _).
  set (CE := ceiling_of_sp (bv_unsigned sp)) in *.
  assert (HSP : bv_unsigned sp - stack_max_size = @alloc_ceiling CE).
  { pose proof VSP as (SPL & SPH & SP16). unfold sp_window_lo, sp_window_hi in *. subst CE.
    rewrite ceiling_of_sp_eq by lia. unfold stack_max_size. lia. }
  pose proof VI as (_ & _ & VIM & _ & _ & _ & _ & _ & _ & _ & _ & RDR & _).
  (*         (lps 7706): the run reads the image's list followed by the vDSO pair (TopLevel.run_scfg_eq);
     the tree over the image's list is carried to it by TopLevel.impl_lift, as RtWire14.must_exit does *)
  rewrite run_scfg_eq. cbv zeta. cbn [bh_traces bh_errors en_sp en_brk en_mmap_base en_draw].
  set (V := vdso_segments (in_kernel inp) sp mb).
  pose proof (impl_lift usegs V _ _ (ms0 usegs PCU PHU (mkEntry sp brk mb rnd) inp) (vdso_nonexec _ _ _) Himpl)
    as Himpl'.
  rewrite set_rom_ms0 in Himpl'. cbn [en_sp en_brk en_mmap_base en_draw] in Himpl'.
  destruct (init_behaviour_eqv_cfg (usegs ++ V) alloc_forced_cfg PCU PHU sp mb rnd inp
              (mo0 usegs L512 (mkEntry sp brk mb rnd) inp)) as (BT & BE & _ & _).
  assert (HN : m_tid (mo0 usegs L512 (mkEntry sp brk mb rnd) inp) = None)
    by (first [reflexivity | unfold mo0; change (m_tid (with_vdso _ ?mm)) with (m_tid mm); apply m_tid_init_model]).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.Lib.ITreeInvS.impl_run_traces_pinv_cfg
    alloc_forced_cfg node (usegs ++ V) (at_node (usegs ++ V)) nstep_rt nexit minv nsafe_rt
                (nodes_sound_fo_rt (usegs ++ V)) _ _ _ _ HPI Himpl' HL (mo0_not_halted _ _ _ _) (mo0_minv _ _ _ _ RDR VIM) HS) as TRS.
  split.
  - intros HB. apply BE in HB.
    exact (impl_run_safe2_cfg alloc_forced_cfg node (usegs ++ V) (at_node (usegs ++ V)) nstep_rt nexit minv nsafe_rt
             (nodes_sound_fo_rt (usegs ++ V)) _ _ _ _ Himpl' HL (mo0_not_halted _ _ _ _) (mo0_minv _ _ _ _ RDR VIM) HS HB).
  - intros tr. split.
    + intros HB. apply (proj1 (BT tr)) in HB. apply (proj1 (TRS tr)) in HB. destruct HB as (full & Hf & Hp).
      destruct (proj1 (whole_ttrace_iffU CE fuel (in_argv inp) _ HN HL full) Hf) as (t & Ht & Hm).
      exists t. split; [exact Ht|].
      pose proof (whole_leaves_mainU CE fuel (in_argv inp) _ t HN Ht HL) as HLm.
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUPair.u_entry_tdef_sp
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec CE
        (LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_run_init (ed_vdso rnd)) inp t brk mb sp Ht VBRK VSP (proj1 VMB)
        (valid_input_channel_reader inp VI) (valid_input_image inp VI)) as (_ & HT).
      apply (proj2 (HT fuel (unr_entryU CE fuel inp _ HLm) tr)).
      apply (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainPair.tsem_knil_ttrace _ _
        tr)).
      exists full. split; [| exact Hp].
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUPair.u_g1 CE
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec fuel
        (LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_run_init (ed_vdso rnd)) inp t brk mb sp full Ht VBRK HSP (proj1
        VMB) (valid_input_channel_reader inp VI) (valid_input_image inp VI)).
      rewrite <- main_exit_wholeU. exact Hm.
    + intros (t & Ht & HTd).
      pose proof (whole_leaves_mainU CE fuel (in_argv inp) _ t HN Ht HL) as HLm.
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtUPair.u_entry_tdef_sp
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec CE
        (LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_run_init (ed_vdso rnd)) inp t brk mb sp Ht VBRK VSP (proj1 VMB)
        (valid_input_channel_reader inp VI) (valid_input_image inp VI)) as (_ & HT).
      apply (proj1 (HT fuel (unr_entryU CE fuel inp _ HLm) tr)) in HTd.
      apply (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainPair.tsem_knil_ttrace _ _
        tr)) in HTd. destruct HTd as (full & Hf & Hp).
      apply (proj2 (BT tr)). apply (proj2 (TRS tr)).
      exists full. split; [| exact Hp].
      apply (proj2 (whole_ttrace_iffU CE fuel (in_argv inp) _ HN HL full)).
      exists t. split; [exact Ht|]. rewrite main_exit_wholeU. exact
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainRow.ttrace_ok_rt _ _ _ Hf).
Qed.

(** the row's two images, as Proof.v writes them *)
Definition src_img : Image := mkImage
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs.
Definition tgt_img_u : Image := mkImage
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.M.loaded_segments
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.M.init_pc
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.M.phdrs.

(** THE ROW at alloc_forced_cfg (= Proof.v's SpuriousCfgM.cfg) and ShippedBudgets *)
Theorem ubsan_rt_row : strong_universal_error_free_T_scfg_budgets alloc_forced_cfg
  Equivalence.ShippedBudgets.lim_source Equivalence.ShippedBudgets.lim_target src_img tgt_img_u.
Proof.
  intros en_s en_t inp Hs Ht Hv _.
  unfold strong_equiv_error_free_budgets_scfg, error_free, trace_equiv.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainRow.plain_row_source16 en_s inp
    Hs Hv) as (Hse & Hstr).
  destruct (ubsan_row_target en_t inp Ht Hv) as (Hte & Httr).
  split; [exact Hse|]. split; [exact Hte|].
  intros tr. split.
  - intros H. apply (proj2 (Httr tr)). destruct (proj1 (Hstr tr) H) as (t & Hb' & HT).
    exists t. split; [exact Hb'|].
    exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainPair.Tdef_ceiling
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec _ _ inp t Hb'
      (valid_input_channel_reader inp Hv) (valid_input_image inp Hv) tr) HT).
  - intros H. apply (proj2 (Hstr tr)). destruct (proj1 (Httr tr) H) as (t & Hb' & HT).
    exists t. split; [exact Hb'|].
    exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainPair.Tdef_ceiling
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec _ _ inp t Hb'
      (valid_input_channel_reader inp Hv) (valid_input_image inp Hv) tr) HT).
Qed.
End Row.
