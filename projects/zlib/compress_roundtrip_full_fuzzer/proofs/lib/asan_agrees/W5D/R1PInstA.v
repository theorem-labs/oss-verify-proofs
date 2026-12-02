(*          (              (c) /    , N-11-25): the B twin                      's two changes in A: (1)     /
   rd61: r1p_plain_stmt and r1p_inst take valid_input inp (A11's RtPlainR1P.r1p_unr_tsafe needs it), plain_core and
   HPa_start take its reader / image clauses; (2)     /      r1p_plain_stmt's THIRD conjunct, the plain partner's
   RtSafeX.r1p_pr safety; r1p_plain_stmt_131 from r1p_unr_tsafe at RtPlainNil.RTM131 and RtLaunchRA.LC_RT_valid. *)
(** * W5D.R1PInstA — R1P composed at the A5 instance (      ,           ;           s3,               ).  NEW.
           's W5D/R1PA.r1p_core gives R1P's three model premises at ONE fuel from A4's start relation (HP [] / HA []
    / OBS) and the accounting invariant at main entry (INV A mo WHOLEB), under ONE named foreign hypothesis, the
    plain whole program's fuel adequacy (unit-d's [R1P_PLAIN]).  This text supplies r1p_core's premises at the
    instance, exactly as W5D/A4EHypA does for A4E:
    - HP []: unit-d's plain partner (RtPlainTop.plain_core) at the plain start sP0 / moP inp t;
    - HA []:               's RtMSpecALaws.HA_init at the hole's model clear_mat (cfg_model c), from its alloc_top;
    - OBS: the hole's frame FRm (A5PartnerA.strip_eq_of_parts / hole_partner_strip / OBS_of_strip);
    - INV [] (clear_mat ..) WHOLEB: InvMainA.inv_main over InvMainGlueA.main_facts_glue_at (the layout link from
      RTBA's lay_link).
    So R1P binds the INPUT and the tid as A4E does (AsmTopRtJ: R1P restated with inp / t / FR, a WEAKER slot), and
    its only open premise is [r1p_plain_stmt] (unit-d).
    r2 (unit-d       ): r1's r1p_plain_stmt quantified over every argv and every HPl [] state, and is FALSE (an
    over-long argv string, an empty fd table, no budget).  r2 states it AT THE PARTNER (sP0, moP inp t) for a valid
    argv and an in-range tid, the form unit-d proves, and hands it to        's R1PA r2 r1p_core (eac065a6), whose
    last premise is the plain fuel adequacy at its own s1 / mo1 / argv (no Section hypothesis).
    r3 (          s2,               , over R1PA r3         ): r1p_core's law is the budgeted ANGELIC
    RtPairAN.alloc_laws_ang, instantiated by unit-d's RtPlainAngR.plain_laws_ang at its invariant HPa (HPa [] at the
    plain start: RtPlainAngI.HPa_start); its new premise INVF mo1 is unit-d's RtPlainR1P.INVF_moP; and the plain
    premise (r1p_plain_stmt) has TWO conjuncts, tglob and no Unr (ruling (C): no no-tcut, no plain prog_free).
    r4 (        , team-lead     /    ): a THIRD conjunct, the plain partner's safety at the nodes the PIO walk reads
    (ZL2/RtSafeX.r1p_pr), which R1PA r1p_core carries to the ASan program (ZL2W/RtMSpecAR1S.asan_whole_safeN); and
    the plain fact at valid_input (as the B twin).
    The slot's named witness at the spec's cu / u2win: [r1p_plain_stmt_131], from unit-d's r1p_plain_three131. *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A4EAw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A5PartnerA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.InvMainA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.InvMainGlueA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.FrmA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.R1PA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImage.
Require LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecALaws.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngI.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainR1P.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainNil.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLaunchRA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtSafeX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_defs.slia_W5P_P_Z_infl_defs. (* slia pin (        applier): winner W5P/P/Z_infl_defs.v *)
(* kitfix4 alias stage: Module RPT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop expanded *)
(* kitfix4 alias stage: Module ARa := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngR expanded *)
(* kitfix4 alias stage: Module AIa := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngI expanded *)
(* kitfix4 alias stage: Module RPR1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainR1P expanded *)
(* kitfix4 alias stage: Module CSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec expanded *)
(* kitfix4 alias stage: Module P1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1 expanded *)
(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module DIA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA expanded *)
(* kitfix4 alias stage: Module RMAL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecALaws expanded *)
(* kitfix4 alias stage: Module RPP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain expanded *)
(* kitfix4 alias stage: Module DMH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1 expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RMSAP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair expanded *)
(* kitfix4 alias stage: Module APSd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module IMG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.InvMainGlueA expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module ATJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ expanded *)
(* kitfix4 alias stage: Module R1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.R1PA expanded *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation asegs := RtImageA.rta_psegs.
Local Notation knil := (kexc (fun (_ : Empty_set) (_ : PState) (_ : Model) => t_nil)).

(** unit-d's NAMED fact (R1PA's plain premise), r3 (ruling (C)): AT THE PLAIN PARTNER only, unit-d's start
    (RtPlainTop.sP0, RtPlainP1.moP inp t) for a valid argv and an in-range tid, the plain whole program has SOME fuel
    with tglob, no Unr path and (r4,         ) the safety at the nodes the PIO walk reads (RtSafeX.r1p_pr along
    nstep_ok), at a valid input.  r1p_inst feeds exactly these argv / s1 / mo1. *)
Definition r1p_plain_stmt {CE__ : Ceiling} (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool)
    : Prop :=
  forall (inp : ProcInput) (t : word), valid_input inp -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.APS.tid_ok t ->
  exists fuel : nat,
    tglob nstep_ok OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.PhiPl
      (rt_whole_g RtPairA.alP cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.pstage fuel (argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.moP inp t)
    /\ (forall tr mo', ~ tpath nstep_ok
          (rt_whole_g RtPairA.alP cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.pstage fuel (argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.moP inp t) tr Unr mo')
    /\ tsafe nstep_ok OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtSafeX.r1p_pr
         (rt_whole_g RtPairA.alP cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.pstage fuel (argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.moP inp t).

(** the slot's witness at the spec's compressor / window predicate: unit-d's r1p_unr_tsafe closed at 1.3.1
    (RtPlainNil.RTM131, the launch premise RtLaunchRA.LC_RT_valid): its no Unr, and its safety cut to the PIO walk's
    nodes (r4,           RtSafeX.tsafe_rt_pr); tglob by tglob_true *)
Lemma r1p_plain_stmt_131 {CE__ : Ceiling} : r1p_plain_stmt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.u2win_spec.
Proof.
  intros inp t VI Ht.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainR1P.r1p_unr_tsafe OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainNil.RTM131
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLaunchRA.LC_RT_valid inp t VI Ht) as (fuel & U & S).
  exists fuel. split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainR1P.tglob_true nstep_ok _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.moP inp t))|].
  split; [exact U|]. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtSafeX.tsafe_rt_pr _ _ S).
Qed.

Section R1PInst.
Context {CE__ : Ceiling} {RN__ : RunRnd} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Variables (OUT_rep : stdout_st -> mem -> Prop) (ERR_rep : mem -> Prop) (XENV : mem -> Prop) (LIB : mem -> Prop).
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
Variables (rA : list (word * word)) (bA mbA spA : word) (limA : Z).
Hypothesis R1P_PLAIN : r1p_plain_stmt cu u2win.

Let s0 : PState := ps_init (reservedZ asegs).

(** AsmTopRtJ's R1P (input-bound form) at the instance: mtop := clear_mat, step := nstep_ok, silent := mem_node *)
Theorem r1p_inst : forall (inp : ProcInput) (fs : Fs) (B : rtsB) (usp ap : Z) (ms : machine_state) (c : config),
  valid_argv (in_argv inp) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM RTBA OUT_rep ERR_rep XENV LIB (in_argv inp) B usp ap ms -> GH RTBA B ms c ->
  m_fds (cfg_model c) = fds0 -> m_fs (cfg_model c) = fs -> alloc_top (m_vmmaps (cfg_model c)) <= alloc_ceiling ->
  forall (t : word), FrmA.FRm rA bA mbA spA limA c inp /\ valid_input inp -> m_tid (cfg_model c) = Some t ->
  exists fuel : nat,
    unr_free nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ.Wm cu u2win fuel (in_argv inp) s0) (clear_mat (cfg_model c))
    /\ prog_free nstep_ok nexit mem_node (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ.Wm cu u2win fuel (in_argv inp) s0) (clear_mat (cfg_model c))
    /\ sinv nstep_ok nexit mem_node (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ.Wm cu u2win fuel (in_argv inp) s0) (clear_mat (cfg_model c)) knil.
Proof.
  intros inp fs B usp ap ms c VA HS HG HFD HFS HTOP t ((HST & He & Ht & Hl & Hv & Hok) & Hvin) HT.
  pose proof Hvin as (_ & _ & Hvim & _ & _ & _ & _ & _ & _ & _ & _ & Hcr & _).
  set (argv := in_argv inp) in *.
  (* the start state's runtime facts at RTBA: layout + link (as A4EHypA) *)
  destruct HS as (gp & t0 & t1 & t2 & s0' & s1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & _ & HART & _).
  destruct HART as ((HAA & _) & (Elay & Lsb & Lpab & _) & _).
  rewrite <- Elay in Lsb, Lpab.
  pose proof HAA as ((HL & _) & _).
  destruct HG as (_ & _ & (HARTM & _) & _).
  (* INV at main entry: MainFacts at the hole's model, then inv_main *)
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.InvMainGlueA.main_facts_glue_at (fst B) (cfg_model c) (clear_mat (cfg_model c)) HL HARTM eq_refl eq_refl eq_refl
                He Ht Hl Hv AR__ (eq_sym Lsb) (eq_sym Lpab)) as HMF.
  pose proof (inv_main _ _ _ HMF) as HI.
  (* HP []: unit-d's plain partner *)
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.plain_core cu u2win inp t (reservedZ asegs) (Hok t HT) Hcr Hvim) as (Hso & H1 & _).
  set (rP := segments_reserved OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImage.rt_psegs).
  set (bP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.brkP). set (mbP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.mbP). set (spP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.spP).
  set (limP := LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_source).
  (* OBS: the hole's frame (the partner model P1.moP inp t is with_tid t (init_model rP bP mbP spP limP inp)) *)
  pose proof (strip_eq_of_parts (cfg_model c) (init_model rA bA mbA spA limA inp) t
                (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.APS.mstrip_parts _ _ HST) HT) as HF.
  pose proof (OBS_of_strip OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.sP0 s0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.moP inp t) _ Hso
                (hole_partner_strip (cfg_model c) rA bA mbA spA limA rP bP mbP spP limP inp t HF)) as HO.
  (* HA []: HA_init from the alloc_top bound *)
  assert (HAI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecALaws.HA [] s0 (clear_mat (cfg_model c))) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecALaws.HA_init s0 (clear_mat (cfg_model c)) HTOP).
  (* r3:        's R1PA r3 r1p_core at the ANGELIC law (unit-d's plain_laws_ang over HPa; HPa [] at the plain start
     by HPa_start), INVF at the plain start (INVF_moP), and its last premise unit-d's plain facts AT THE PARTNER *)
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngI.HPa_start inp t (Hok t HT) Hcr Hvim) as H1a.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.R1PA.r1p_core OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.PhiPl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngR.HPa RtPairA.alP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngR.plain_laws_ang cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.pstage OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA.pstageA (argv_Z argv)
              [] OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.sP0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.moP inp t) s0 (clear_mat (cfg_model c)) H1a HAI HO HI (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainR1P.INVF_moP inp t)
              (*          (    /    ): R1P_PLAIN at valid_input; its third conjunct is the plain RtSafeX.r1p_pr safety *)
              (R1P_PLAIN inp t Hvin (Hok t HT)))
    as (fuel & U & P & S).
  exists fuel.
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ.Wm cu u2win fuel argv) with (WmA cu u2win fuel argv).
  rewrite (WmA_whole cu u2win fuel argv).
  exact (conj U (conj P S)).
Qed.

End R1PInst.
