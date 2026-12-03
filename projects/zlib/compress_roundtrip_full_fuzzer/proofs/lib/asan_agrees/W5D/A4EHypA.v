(** * W5D.A4EHypA — A5 (      ,           ): AsmTopRtJ r7's [A4E] hypothesis, DISCHARGED at the instance.  NEW.
    r4 (      ): at A4 r5b (          stage-a4r5c-1109: lawA_dm / lawA_gm gain the byte and block-count budgets; the
    r3 ANG at r5 was UNSATISFIABLE, unit-d       ); [FRm] is W5D/FrmA's at this Section's arguments.  The text of
    ANG and of a4e_hyp is r3's; only the law record behind ANG changed.
    r3 (         ; A4 r5 landed in stage at       , unit-d's plain_core       ): T := unit-d's canonical
    [RtPlainTop.Tdef cu u2win] (no longer a Variable), the plain side is unit-d's CLOSED [RtPlainTop.plain_core] at its
    fixed partner (sP0, P1.moP), and A4E goes through A4 r5's no-cut form ([A4ENA.a4e_mainN] at
    [RtPairADrvN.rt_pairA_tracesN]): the plain no-stop is gone.  r2's [PLAIN] hypothesis is replaced by ONE Section
    hypothesis [ANG]: a second plain invariant with its ANGELIC laws (alloc_laws_ang at RtPairA.alP) that holds at the
    partner, unit-d's to prove (                 s4, about 7 h).
    r2 text below this line describes r2; the proof of [a4e_hyp] is r3's.
    The instance: RT := RTBA (W5D/RtbArA, at the Section's AsanRes), step := nstep_ok, nexit := Lib/Nodes' nexit,
    mtop := clear_mat (W5D/JInstS), and the frame FR := [FRm]: the hole model's mstrip is the ASan run's initial
    model's (       's frame), its entry counts and its limit (       's            MAIN facts, in numeric form).
    [a4e_hyp] proves A4E's statement from:
    - A4 (rt_pairA_traces_stmt) and both allocators' laws (the plain bridge's;               's asan_laws at AR);
    - the ASan side at the hole: [HAI] (HA [] at clear_mat,               's HA_init) and [TGA] (tglob PhiA,
                    's tglob_PhiA);
    - the PLAIN side, [PLAIN]: a plain main-entry state on the same input with the same tid, with HP [], tglob PhiP,
      no refusal stop, and T inp t as its trace set (the plain top's facts, R1 row PT);
    and, discharged HERE: the ASan no refusal stop (asan_nr via InvMainA / InvMainGlueA.main_facts_glue_at, the
    layout link from RTBA), the OBS between hole and partner (the frame, A5PartnerA), and the program identity
    (AsmTopRtJ.Wm IS A4EAw.WmA). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA Nodes RzCPS NodesA Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct AsanPlacement.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtMSpec RtPairSim RtPairA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_rec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A4EA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A4EAw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A5PartnerA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A4EInstA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.InvMainA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.InvMainGlueA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A4EMainA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtPairADrv.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.PlainUnrA.
(* r3: A4 r5's no-cut form and unit-d's closed plain top *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtPairAN.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairADrvN.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A4ENA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.FrmA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImage.
Require LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.
(* kitfix4 alias stage: Module RPT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop expanded *)
(* kitfix4 alias stage: Module P1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1 expanded *)
(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module DIA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA expanded *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecALaws.
(* kitfix4 alias stage: Module RMAL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecALaws expanded *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_defs.slia_W5P_P_Z_infl_defs. (* slia pin (        applier): winner W5P/P/Z_infl_defs.v *)
(* kitfix4 alias stage: Module RPP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain expanded *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
(* kitfix4 alias stage: Module DMH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1 expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RMSAP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair expanded *)
(* kitfix4 alias stage: Module APSd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module IMG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.InvMainGlueA expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module ATJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ expanded *)
Local Notation asegs := RtImageA.rta_psegs.
Local Notation knil := (kexc (fun (_ : Empty_set) (_ : PState) (_ : Model) => t_nil)).

Section A4EHyp.
Context {CE__ : Ceiling} {RN__ : RunRnd} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
(* r7 (RtbArA r4): RTBA at the run's layout LAY *)
Context {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Variables (OUT_rep : stdout_st -> mem -> Prop) (ERR_rep : mem -> Prop) (XENV : mem -> Prop) (LIB : mem -> Prop).
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
(* r3: no T Variable; A4E is proved at T := RPT.Tdef cu u2win *)
(* the ASan run's initial-model arguments (TopLevel.mo0's: the image's reserved list, brk, mmap base, sp, limit) *)
Variables (rA : list (word * word)) (bA mbA spA : word) (limA : Z).

(** the hole's frame as A5 consumes it.  r4: W5D/FrmA's (split out so A5TopA need not Require this file), at this
    Section's initial-model arguments *)
Definition FRm (c : config) (inp : ProcInput) : Prop :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.FrmA.FRm rA bA mbA spA limA c inp /\ valid_input inp.

Let s0 : PState := ps_init (reservedZ asegs).

(** r2: the ASan side's laws and start are               's CLOSED texts (ZL2/RtMSpecALaws: PhiA, HA, asan_laws,
    tglob_PhiA, HA_init), not hypotheses: r1's [HAI : forall mo, HA [] s0 (clear_mat mo)] was false at HA's real
    instance (HA reads alloc_top <= alloc_ceiling), and A4E's own alloc_top premise gives HA_init its bound. *)
Notation PhiA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecALaws.PhiA.
Notation HA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecALaws.HA.
(** r2: the plain side's laws are          's CLOSED plain bridge (ZL2/RtPairPlain: PhiPl, HPl, plain_laws at
    RtPairA.alP) *)
Notation PhiP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.PhiPl.
Notation HP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.HPl.
Notation alP' := RtPairA.alP.

(** a node condition that is True holds along every tree *)
Lemma tglob_true : forall {R} (t : itree node R) mo, tglob nstep_ok (fun _ _ => True) t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo; cbn [tglob].
  - exact I.
  - split; [exact I|]. intros rsp mo' evs _. apply IH.
  - intros bs. apply IH.
Qed.
(** r3: the ONE Section hypothesis, A4 r5's angelic plain law at unit-d's partner (                 s4): a second
    plain invariant HPa with alloc_laws_ang at RtPairA.alP (PhiP = PhiPl), holding at the plain start [RPT.sP0] /
    [P1.moP inp t] for every in-range tid.  Its witness is unit-d's (the angelic twin of membedL2, about 7 h).
    r2's PLAIN is DISCHARGED: its plain core is RPT.plain_core (closed), and its no-stop conjunct is not needed at r5. *)
Hypothesis ANG : exists HPa : list (bptr * Z) -> PState -> Model -> Prop,
  alloc_laws_ang PhiP HPa alP'
  /\ forall (inp : ProcInput) (t : word), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.APS.tid_ok t ->
       in_channel_reader inp = true -> valid_image inp -> HPa [] OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.sP0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.moP inp t).

(** AsmTopRtJ's Wm IS A4EAw's WmA (the same body) *)
Lemma wm_wma : forall fuel argv, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ.Wm cu u2win fuel argv = WmA cu u2win fuel argv.
Proof. reflexivity. Qed.

Theorem a4e_hyp : forall (fuel : nat) (inp : ProcInput) (fs : Fs) (B : rtsB) (usp ap : Z) (ms : machine_state)
    (c : config),
  valid_argv (in_argv inp) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM RTBA OUT_rep ERR_rep XENV LIB (in_argv inp) B usp ap ms -> GH RTBA B ms c ->
  m_fds (cfg_model c) = fds0 -> m_fs (cfg_model c) = fs -> alloc_top (m_vmmaps (cfg_model c)) <= alloc_ceiling ->
  forall (t : word), FRm c inp -> m_tid (cfg_model c) = Some t ->
  unr_free nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ.Wm cu u2win fuel (in_argv inp) s0) (clear_mat (cfg_model c)) ->
  t_eq (tsem nstep_ok nexit (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ.Wm cu u2win fuel (in_argv inp) s0) (clear_mat (cfg_model c)) knil)
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.Tdef cu u2win inp t).
Proof.
  intros fuel inp fs B usp ap ms c VA HS HG HFD HFS HTOP t ((HST & He & Ht & Hl & Hv & Hok) & Hvin) HT HU.
  pose proof Hvin as (_ & _ & Hvim & _ & _ & _ & _ & _ & _ & _ & _ & Hcr & _).
  rewrite (wm_wma fuel (in_argv inp)) in HU |- *.
  set (argv := in_argv inp) in *.
  (* the start state's runtime facts at RTBA: layout + link *)
  destruct HS as (gp & t0 & t1 & t2 & s0' & s1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & _ & HART & _).
  (* r5: RTBA's ART is ART_B /\ lay_link /\ drv_consts (AF_DRV route (a)) *)
  destruct HART as ((HAA & _) & (Elay & Lsb & Lpab & _) & _).
  (* r7: the link now speaks of LAY, which IS B's layout *)
  rewrite <- Elay in Lsb, Lpab.
  pose proof HAA as ((HL & _) & _).
  (* the model facts at the hole: ARTM_A from GH *)
  destruct HG as (_ & _ & (HARTM & _) & _).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.InvMainGlueA.main_facts_glue_at (fst B) (cfg_model c) (clear_mat (cfg_model c)) HL HARTM eq_refl eq_refl eq_refl
                He Ht Hl Hv AR__ (eq_sym Lsb) (eq_sym Lpab)) as HMF.
  (* r3: the plain side at unit-d's fixed partner (closed), and the angelic law there (ANG) *)
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.plain_core cu u2win inp t (reservedZ asegs) (Hok t HT) Hcr Hvim) as (Hso & H1 & HTf).
  pose proof ANG as (HPa & LPa & HPa0).
  pose proof (HPa0 inp t (Hok t HT) Hcr Hvim) as H1a. clear HPa0.
  set (sP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.sP0) in Hso, H1, H1a, HTf |- *. set (stP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.pstage).
  set (rP := segments_reserved OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImage.rt_psegs).
  set (bP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.brkP). set (mbP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.mbP). set (spP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.spP).
  set (limP := LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_source).
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.moP inp t) with (with_tid t (init_model rP bP mbP spP limP inp)) in H1, H1a.
  pose proof (tglob_true (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) sP)
                (with_tid t (init_model rP bP mbP spP limP inp))) as G1.
  (* the frame: the hole is strip-equal to the ASan initial model with the tid set *)
  pose proof (strip_eq_of_parts (cfg_model c) (init_model rA bA mbA spA limA inp) t
                (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.APS.mstrip_parts _ _ HST) HT) as HF.
  (* route (b): the ASan whole program is unr-free (A4E's premise) and stops nowhere (asan_nr), so the plain main
     reaches no Unr at this fuel (A4's rsim + rsim_unr) *)
  pose proof (nr_wm (clear_mat (cfg_model c)) _ _ HMF cu u2win fuel argv s0) as N2.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecALaws.tglob_PhiA (WmA cu u2win fuel argv s0) (clear_mat (cfg_model c))) as G2.
  (* the ASan start at the hole: HA_init from A4E's own alloc_top premise (clear_mat keeps the VM) *)
  assert (HAI : HA [] s0 (clear_mat (cfg_model c))) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecALaws.HA_init s0 (clear_mat (cfg_model c)) HTOP).
  rewrite (WmA_whole cu u2win fuel argv) in HU, N2, G2.
  pose proof (plain_main_unr rt_pairA PhiP PhiA HP HA alP' OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair.alA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.plain_laws OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecALaws.asan_laws cu u2win stP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA.pstageA fuel
                (argv_Z argv) sP s0 (with_tid t (init_model rP bP mbP spP limP inp)) (clear_mat (cfg_model c)) H1 HAI
                (OBS_of_strip sP s0 _ _ Hso (hole_partner_strip (cfg_model c) rA bA mbA spA limA rP bP mbP spP limP inp t HF))
                G1 G2 HU N2) as HUP.
  (* T's meaning at this fuel: unit-d's fuel stability through plain_core (unrP is HUP) *)
  pose proof (HTf fuel HUP) as HTm.
  exact (a4e_mainN RtPairADrvN.rt_pairA_tracesN PhiP PhiA HP HA alP' OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.plain_laws OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecALaws.asan_laws cu u2win stP fuel
           argv rP bP mbP spP limP rA bA mbA spA limA sP s0 inp t (cfg_model c) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.Tdef cu u2win inp t) _ _ HF Hso H1 HAI
           G1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecALaws.tglob_PhiA (WmA cu u2win fuel argv s0) (clear_mat (cfg_model c))) HPa LPa H1a HMF HTm).
Qed.
End A4EHyp.
