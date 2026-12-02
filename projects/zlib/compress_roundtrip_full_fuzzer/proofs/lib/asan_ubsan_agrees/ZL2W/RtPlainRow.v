(** * ZL2W.RtPlainRow (unit-d,           ;           s3,                step 1 of row 1's back half). NEW.
    [plain_row_source]: the plain SOURCE run of the graded row (alloc_forced_cfg, SanitizerBudgets' 2 GiB) has no
    error, and its traces are exactly the union over lps's tids of Tdef at the source's own ceiling.
    Route:
    - 2 GiB -> 16 GiB: LM/LimMonoUp.lim_mono_q_up, with no mremap at 16 GiB (ZL2W/RtNoMremap, LIM2 <= 16 GiB);
    - the machine to the tree at 16 GiB: TopLevel.run_scfg_eq and impl_lift (lps 7706: image ++ vDSO), then       's Lib/ITreeInvS.impl_run_traces_pinv_cfg
      at RtWire14.impl_rt_from_main and RtWireTop.rt_whole_fo's fuel, and ITreeFO.impl_run_safe2_cfg for no error;
    - the set_tid head: the tree's first node answers a tid t in range, after which the model is moE .. t;
    - G1, the refusal cover (ZL2W/RtPlainG1.plain_g1): every complete nstep_rt trace of the plain whole from moE is an
      nstep_ok one. lps may place an anonymous mmap right above the break and then force-refuse a brk grow (Prog
      answers BrkSame), so the machine's relation nstep_rt keeps refusals that A4's / Tdef's nstep_ok does not;
    - G2, the junk Picks (      's ZL2W/RtPlainSinvRt.plain_ppick_rt): the plain tree's prefix-level Pick invariance;
    - the tree to Tdef: ZL2W/RtPlainPair.plain_entry_tdef_sp, with the no-Unr fact from the same fuel. *)

From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Exec ITree Nodes Decode RegsEquiv Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITreeFO ITreeInv RegsEquivFO NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.FO Require Import FOCore RzCfg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import MSafeFORt RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtHeapInst2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Driver.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.LBC.Unforced2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.
(*         B port of U6 (       ): RtModel14.rt_model14 -> RtPlainNil.RTM131 (both WH.RT_MODEL_txt); the B tree keeps the [14] Z2Inst, under which Z2Glue14 (RtModel14's import) does not end *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLaunchRA.
(*         (B): RtHalts14C is NOT loaded here (it loads RtModel14 -> Z2Glue14, which does not end under the B tree's
   [14] Z2Inst); its launch-clause lemma lc4 (RtHalts14C l.53-65, word for word but for the module names) is local *)
Lemma lc4_b :
  (forall inp, valid_input inp -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLaunchRA.lc_cwd_off_root (in_cwd inp)) /\
  (forall inp, valid_input inp -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLaunchRA.lc_cwd_off_dev (in_cwd inp)) /\
  (forall inp, valid_input inp -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLaunchRA.lc_links_off_proc_sys (in_fs inp)) /\
  (forall inp, valid_input inp -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLaunchRA.lc_links_off_devices (in_fs inp)).
Proof.
  split; [|split; [|split]]; intros inp VI; pose proof VI as (_ & _ & VIMG & _).
  - pose proof (Run.valid_image_cwd_off_root inp VIMG) as H. unfold Run.cwd_off_rootb in H.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLaunchRA.lc_cwd_off_root. apply negb_true_iff in H. exact H.
  - pose proof (Run.valid_image_cwd_off_dev inp VIMG) as H. unfold Run.cwd_off_devb in H.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLaunchRA.lc_cwd_off_dev. apply negb_true_iff in H. exact H.
  - pose proof (Run.valid_image_links_off_proc_sys inp VIMG) as H.
    intros k b L c Hc. pose proof (Run.links_off_proc_sysb_at _ k b H L) as HB.
    unfold Run.link_body_off_proc_sysb in HB. rewrite forallb_forall in HB.
    specialize (HB c Hc). cbv beta in HB. apply negb_true_iff, orb_false_iff in HB. exact HB.
  - exact (Run.valid_image_links_off_devices inp VIMG).
Qed.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNil.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtOpenSafeB.   (*          (G21): open_safe_at *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtNoMremap.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainG1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireModel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainSinvRt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ITreeInvS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimTableQ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimMonoUp.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimNoMr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World Require Import Src_zlib_compress_roundtrip_full_fuzzer_repro.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* kitfix4 alias stage: Module W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire131 expanded *)
(* kitfix4 alias stage: Module WT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop expanded *)
(* kitfix4 alias stage: Module WH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn expanded *)
(* kitfix4 alias stage: Module WB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB expanded *)
(* kitfix4 alias stage: Module WN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain expanded *)
(* kitfix4 alias stage: Module HI2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2 expanded *)
(* kitfix4 alias stage: Module PN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNil expanded *)
(* kitfix4 alias stage: Module NM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtNoMremap expanded *)
(* kitfix4 alias stage: Module CS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec expanded *)
(* kitfix4 alias stage: Module RPT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop expanded *)
(* kitfix4 alias stage: Module PR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair expanded *)
(* kitfix4 alias stage: Module G1P := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainG1 expanded *)
(* kitfix4 alias stage: Module RPS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainSinvRt expanded *)
(* kitfix4 alias stage: Module IIS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ITreeInvS expanded *)
(* kitfix4 alias stage: Module IJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA expanded *)
(* kitfix4 alias stage: Module JB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JBehaviorA expanded *)
(* kitfix4 alias stage: Module LTQ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimTableQ expanded *)
(* kitfix4 alias stage: Module LMU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimMonoUp expanded *)
(* kitfix4 alias stage: Module LNM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimNoMr expanded *)
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module DRV := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt expanded *)

Local Notation psegs := RtImage.rt_psegs.
Local Notation SEGS := Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments.
Local Notation PC := Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc.
Local Notation PH := Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs.
Local Notation L16 := Equivalence.ShippedBudgets.lim_source.
Local Notation L2 := Equivalence.SanitizerBudgets.lim_source.
Local Notation knil := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.kexc (fun (_ : Empty_set) (_ : Prog.PState) (_ : Model) => t_nil)).
Local Notation s0 := (Prog.ps_init (Prog.reservedZ psegs)).

(** ** 1. The tree's head: set_tid, then main and the exit *)

(** the exit reads only the io's flush, which Spec's io_S and Driver_rt's io share (their diag texts differ at
    DTooBig, so never ask conversion to compare the two records whole) *)
Lemma exit_io_same : forall code : Z,
  Driver.exit_model (Driver.io_S Prog.ps_so Prog.set_so_ps) code = Driver.exit_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io code.
Proof. intros code. unfold Driver.exit_model. cbn [Driver.io_exit Driver.io_S OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io_S]. reflexivity. Qed.

Lemma main_exit_whole : forall (CE : Ceiling) fuel inp s,
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_main_exit CE fuel (in_argv inp) s = @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.wholeP CE OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec fuel inp s.
Proof.
  intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.wholeP, rt_whole_g. rewrite rt_main_g_P. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_main_exit, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_run.
  assert (E : (fun code : Z => Driver.exit_model (Driver.io_S Prog.ps_so Prog.set_so_ps) code)
              = (fun code : Z => Driver.exit_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io code)).
  { apply functional_extensionality. exact exit_io_same. }
  rewrite E. reflexivity.
Qed.

Lemma dec_set_tid_eff0 : forall t, 0 < bv_unsigned t < PID_MAX_ENVELOPE -> dec_set_tid (eff0 t) = Some (bv_unsigned t).
Proof.
  intros t [H1 H2]. unfold dec_set_tid, eff0. cbn.
  replace (0 <? bv_unsigned t) with true by (symmetry; apply Z.ltb_lt; exact H1).
  replace (bv_unsigned t <? PID_MAX_ENVELOPE) with true by (symmetry; apply Z.ltb_lt; exact H2).
  reflexivity.
Qed.

Lemma set_tid_step : forall mo t, m_tid mo = None -> 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  nstep_rt NSetTid mo (eff0 t) (with_tid t mo) [].
Proof.
  intros mo t Hn Ht. cbn [nstep_rt nstep]. split; [reflexivity|]. exists t. split; [reflexivity|].
  rewrite Hn. split; [exact Ht| reflexivity].
Qed.

(** the whole tree's complete traces: a tid in range, then main and the exit's, from [with_tid t mo] *)
Lemma whole_ttrace_iff : forall (CE : Ceiling) fuel argv mo, m_tid mo = None ->
  leaves_unreachable_m nstep_rt (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_whole CE fuel argv s0) mo ->
  forall full,
    ttrace nstep_rt nexit (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_whole CE fuel argv s0) mo full
    <-> exists t, 0 < bv_unsigned t < PID_MAX_ENVELOPE
                  /\ ttrace nstep_rt nexit (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_main_exit CE fuel argv s0) (with_tid t mo) full.
Proof.
  intros CE fuel argv mo Hn HL full.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_whole, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.mbind, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.msys, ebind, enode. cbn [ITree.bind ttrace].
  split.
  - intros [(code & mo' & Hx & _)|(rsp & mo' & evs & tr' & Hst & Ht & ->)]; [destruct Hx|].
    cbn [nstep_rt nstep] in Hst. destruct Hst as (-> & t & -> & Hm). rewrite Hn in Hm. destruct Hm as (Ht0 & ->).
    exists t. split; [exact Ht0|]. rewrite (dec_set_tid_eff0 t Ht0) in Ht. cbn [ITree.bind] in Ht. exact Ht.
  - intros (t & Ht0 & Ht). right. exists (eff0 t), (with_tid t mo), [], full.
    split; [exact (set_tid_step mo t Hn Ht0)|]. split; [| reflexivity].
    rewrite (dec_set_tid_eff0 t Ht0). cbn [ITree.bind]. exact Ht.
Qed.

(** no leaf of the main from [with_tid t mo], hence the entry's no-Unr fact at nstep_ok *)
Lemma whole_leaves_main : forall (CE : Ceiling) fuel argv mo t, m_tid mo = None -> 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  leaves_unreachable_m nstep_rt (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_whole CE fuel argv s0) mo ->
  leaves_unreachable_m nstep_rt (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_main_exit CE fuel argv s0) (with_tid t mo).
Proof.
  intros CE fuel argv mo t Hn Ht HL tr r mo' Hp. apply (HL tr r mo').
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_whole, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.mbind, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.msys, ebind, enode. cbn [ITree.bind tpath].
  exists (eff0 t), (with_tid t mo), [], tr. split; [exact (set_tid_step mo t Hn Ht)|]. split; [| reflexivity].
  rewrite (dec_set_tid_eff0 t Ht). cbn [ITree.bind]. exact Hp.
Qed.

Lemma tpath_ok_rt : forall {R} (t : itree node R) mo tr r mo',
  tpath nstep_ok t mo tr r mo' -> tpath nstep_rt t mo tr r mo'.
Proof. intros R t mo tr r mo' H. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNil.pn_mono nstep_ok nstep_rt t mo tr r mo' (fun n m r0 m' e H0 => proj1 H0) H). Qed.

Lemma ttrace_ok_rt : forall {R} (t : itree node R) mo tr,
  ttrace nstep_ok nexit t mo tr -> ttrace nstep_rt nexit t mo tr.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo tr H; cbn [ttrace] in *.
  - exact H.
  - destruct H as [Hx|(rsp & mo' & evs & tr' & Hst & Ht & ->)]; [left; exact Hx|].
    right. exists rsp, mo', evs, tr'. split; [exact (proj1 Hst)|]. split; [exact (IH rsp mo' tr' Ht)| reflexivity].
  - destruct H as [bs H]. exists bs. exact (IH bs mo tr H).
Qed.

Lemma unr_entry : forall (CE : Ceiling) fuel inp mo,
  leaves_unreachable_m nstep_rt (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_main_exit CE fuel (in_argv inp) s0) mo ->
  forall tr mo', ~ tpath nstep_ok (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.mainP CE OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0) mo tr Unr mo'.
Proof.
  intros CE fuel inp mo HL tr mo' Hp. apply (HL tr Unr mo').
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.rt_main_exit, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.mbind. apply tpath_ebind. left. split; [| reflexivity].
  exact (tpath_ok_rt _ _ _ _ _ Hp).
Qed.


(** ** 2. The row's source side, from G1 and G2 *)

(*          (G21,    ): the driver's one open at the plain entry model moEv is safe: RtOpenSafeB.open_safe_at, as
   RtOpenSafeB.open_safe_moP proves it at RtPlainP1.moP, from the launch premise LC_RT_prop.  G1's open premise. *)
Lemma open_safe_moEv : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop ->
  forall v (b mb sp : word) (inp : ProcInput) (t : word), valid_input inp ->
  Z.of_nat (length (Prog.argv_Z (in_argv inp))) = 2%Z ->
  nsafe (NOpenR (map (Z_to_bv 8) (nth 1 (Prog.argv_Z (in_argv inp)) [])))
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv v b mb sp inp t).
Proof.
  intros HLC v b mb sp inp t VI E. pose proof VI as (VARGV & _).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.argv_facts (in_argv inp) VARGV) as [Ha1 _].
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtOpenSafeB.open_safe_at (in_fs inp) (in_cwd inp)).
  - exact (proj2 (Ha1 E)).
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv. rewrite m_fds_with_tid.
    change (m_fds (with_vdso ?w ?M)) with (m_fds M). rewrite m_fds_init_model. reflexivity.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv. rewrite m_fs_with_tid.
    change (m_fs (with_vdso ?w ?M)) with (m_fs M). rewrite m_fs_init_model. reflexivity.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv. reflexivity.
  - exact (HLC inp VI).
Qed.

(* the plain entry model moEv holds the starting descriptor table and no stat pin: G1's entry premise *)
Lemma entry_moEv : forall v (b mb sp : word) (inp : ProcInput) (t : word),
  m_fds (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv v b mb sp inp t) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireModel.fds0
  /\ m_statpins (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv v b mb sp inp t) = [].
Proof.
  intros v b mb sp inp t. split.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv. rewrite m_fds_with_tid.
    change (m_fds (with_vdso ?w ?M)) with (m_fds M). rewrite m_fds_init_model. reflexivity.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv. rewrite m_statpins_with_tid.
    change (m_statpins (with_vdso ?w ?M)) with (m_statpins M). reflexivity.
Qed.

(** G1 (the refusal cover, ZL2W/RtPlainG1): every complete nstep_rt trace of the plain whole from the entry model is an
    nstep_ok one *)
Lemma G1 : forall (CE : Ceiling) (fuel : nat) v (inp : ProcInput) (t b mb sp : word) (full : list event),
  0 < bv_unsigned t < PID_MAX_ENVELOPE -> valid_brk psegs b -> bv_unsigned sp - stack_max_size = @alloc_ceiling CE ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  (*          (G21,    ): RtPlainG1.plain_g1's new open premise *)
  (Z.of_nat (length (Prog.argv_Z (in_argv inp))) = 2 ->
     nsafe (NOpenR (map (Z_to_bv 8) (nth 1 (Prog.argv_Z (in_argv inp)) [])))
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv v b mb sp inp t)) ->
  (* the refusal cover's entry premise *)
  (m_fds (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv v b mb sp inp t) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireModel.fds0
   /\ m_statpins (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv v b mb sp inp t) = []) ->
  ttrace nstep_rt nexit (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.wholeP CE OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv v b mb sp inp t) full ->
  ttrace nstep_ok nexit (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.wholeP CE OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.moEv v b mb sp inp t) full.
Proof. intros CE. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainG1.plain_g1 CE OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec). Qed.


(** at 16 GiB *)
Theorem plain_row_source16 : forall (en : ExecEntry) (inp : ProcInput),
  valid_entry (mkImage psegs PC PH) en inp -> valid_input inp ->
  ~ bh_errors (run_scfg alloc_forced_cfg (mkImage psegs PC PH) L16 en inp)
  /\ forall tr, bh_traces (run_scfg alloc_forced_cfg (mkImage psegs PC PH) L16 en inp) tr
     <-> exists t, (0 < bv_unsigned t < 2 ^ 22)
                   /\ @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef (ceiling_of_sp (bv_unsigned (en_sp en))) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec inp t tr.
Proof.
  intros en inp VE VI.
  pose proof VE as VE'. rewrite (valid_entry_sv48 _ _ _ (valid_input_va_size _ VI)) in VE'.
  assert (HLC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop)
    by (destruct lc4_b as (H1 & H2 & H3 & H4);
        exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLaunchRA.LC_RT_of_clauses H1 H2 H3 H4)).
  destruct (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.rt_whole_fo OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.BUD2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.NLIVE2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.BUD2_ok OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.NLIVE2_ok (fun CE => @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.FOKr
              (fun CE F fuel Y d H1 H2 H3 H4 H5 =>
                 @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB.HFZ_rt CE OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.BUD2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.NLIVE2 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE) F fuel Y d H1 H2 H3 H4 H5)
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.HRT_of_RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNil.RTM131) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.FOKr_mono HLC L16 en inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.lim2_source_ok VE VI) as [fuel Hw].
  destruct (etwf_fo_leaves _ _ (Hw _ _ (conj eq_refl eq_refl))) as [HL HS].
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.impl_rt_from_main fuel en inp VE VI) as Himpl.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainSinvRt.plain_ppick_rt fuel en inp VE VI) as HPI.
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
  pose proof (impl_lift psegs V _ _ (ms0 psegs PC PH (mkEntry sp brk mb rnd) inp) (vdso_nonexec _ _ _) Himpl)
    as Himpl'.
  rewrite set_rom_ms0 in Himpl'. cbn [en_sp en_brk en_mmap_base en_draw] in Himpl'.
  destruct (init_behaviour_eqv_cfg (psegs ++ V) alloc_forced_cfg PC PH sp mb rnd inp
              (mo0 psegs L16 (mkEntry sp brk mb rnd) inp)) as (BT & BE & _ & _).
  assert (HN : m_tid (mo0 psegs L16 (mkEntry sp brk mb rnd) inp) = None)
    by (first [reflexivity | unfold mo0; change (m_tid (with_vdso _ ?mm)) with (m_tid mm); apply m_tid_init_model]).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ITreeInvS.impl_run_traces_pinv_cfg alloc_forced_cfg node (psegs ++ V) (at_node (psegs ++ V)) nstep_rt nexit minv nsafe_rt
                (nodes_sound_fo_rt (psegs ++ V)) _ _ _ _ HPI Himpl' HL (mo0_not_halted _ _ _ _) (mo0_minv _ _ _ _ RDR VIM) HS) as TR.
  split.
  - intros HB. apply BE in HB.
    exact (impl_run_safe2_cfg alloc_forced_cfg node (psegs ++ V) (at_node (psegs ++ V)) nstep_rt nexit minv nsafe_rt
             (nodes_sound_fo_rt (psegs ++ V)) _ _ _ _ Himpl' HL (mo0_not_halted _ _ _ _) (mo0_minv _ _ _ _ RDR VIM) HS HB).
  - intros tr. split.
    + intros HB. apply (proj1 (BT tr)) in HB. apply (proj1 (TR tr)) in HB. destruct HB as (full & Hf & Hp).
      destruct (proj1 (whole_ttrace_iff CE fuel (in_argv inp) _ HN HL full) Hf) as (t & Ht & Hm).
      exists t. split; [exact Ht|].
      pose proof (whole_leaves_main CE fuel (in_argv inp) _ t HN Ht HL) as HLm.
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.plain_entry_tdef_sp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec CE (LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_run_init (ed_vdso rnd)) inp t brk mb sp Ht VBRK VSP (proj1 VMB) (valid_input_channel_reader inp VI) (valid_input_image inp VI)) as (_ & HT).
      apply (proj2 (HT fuel (unr_entry CE fuel inp _ HLm) tr)).
      apply (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.tsem_knil_ttrace _ _ tr)).
      exists full. split; [| exact Hp].
      apply (G1 CE fuel (LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_run_init (ed_vdso rnd)) inp t brk mb sp full Ht VBRK HSP (proj1 VMB) (valid_input_channel_reader inp VI) (valid_input_image inp VI) (open_safe_moEv HLC _ _ _ _ inp t VI) (entry_moEv _ _ _ _ inp t)). rewrite <- main_exit_whole. exact Hm.
    + intros (t & Ht & HTd).
      pose proof (whole_leaves_main CE fuel (in_argv inp) _ t HN Ht HL) as HLm.
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.plain_entry_tdef_sp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec CE (LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_run_init (ed_vdso rnd)) inp t brk mb sp Ht VBRK VSP (proj1 VMB) (valid_input_channel_reader inp VI) (valid_input_image inp VI)) as (_ & HT).
      apply (proj1 (HT fuel (unr_entry CE fuel inp _ HLm) tr)) in HTd.
      apply (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainPair.tsem_knil_ttrace _ _ tr)) in HTd. destruct HTd as (full & Hf & Hp).
      apply (proj2 (BT tr)). apply (proj2 (TR tr)).
      exists full. split; [| exact Hp].
      apply (proj2 (whole_ttrace_iff CE fuel (in_argv inp) _ HN HL full)).
      exists t. split; [exact Ht|]. rewrite main_exit_whole. exact (ttrace_ok_rt _ _ _ Hf).
Qed.

(** THE ROW'S SOURCE SIDE (      's        shape), at the row's 2 GiB *)
Theorem plain_row_source : forall (en : ExecEntry) (inp : ProcInput),
  valid_entry (mkImage SEGS PC PH) en inp ->
  valid_input inp ->
  ~ run_scfg_budget_refused alloc_forced_cfg (mkImage SEGS PC PH) L2 en inp ->
  ~ bh_errors (run_scfg alloc_forced_cfg (mkImage SEGS PC PH) L2 en inp)
  /\ forall tr, bh_traces (run_scfg alloc_forced_cfg (mkImage SEGS PC PH) L2 en inp) tr
     <-> exists t, (0 < bv_unsigned t < 2 ^ 22)
                   /\ @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef (ceiling_of_sp (bv_unsigned (en_sp en))) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec inp t tr.
Proof.
  intros en inp VE VI HNR.
  assert (HLE : L2 <= L16) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (HLC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop)
    by (destruct lc4_b as (H1 & H2 & H3 & H4);
        exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLaunchRA.LC_RT_of_clauses H1 H2 H3 H4)).
  assert (HNM : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimTableQ.run_no_mremap alloc_forced_cfg (mkImage SEGS PC PH) L16 en inp).
  { destruct en as [sp brk mb rnd].
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimNoMr.run_no_mremap_of_neq.
    exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtNoMremap.rt_no_mremap14 HLC L16 (mkEntry sp brk mb rnd) inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.lim2_source_ok VE VI alloc_forced_cfg
             (cfg_le_refl _)). }
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimMonoUp.lim_mono_q_up alloc_forced_cfg (mkImage SEGS PC PH) en inp L2 L16 HLE HNR HNM)
    as (ET & EE & _ & _).
  destruct (plain_row_source16 en inp VE VI) as (NE & HT).
  split.
  - intros HB. apply NE. apply EE. exact HB.
  - intros tr. rewrite (ET tr). exact (HT tr).
Qed.

