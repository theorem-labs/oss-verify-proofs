(*               (          ): W5E/R1PInstA.v from W5D/R1PInstA.v, stage md5                                  *)
(*          (team-lead     /    , N-11-25): r1p_plain_stmt gains a THIRD conjunct, the plain partner's safety at
   the nodes the PIO walk reads (ZL2/RtSafeX.r1p_pr along nstep_ok); r1p_plain_stmt_131 proves it from
   RtPlainR1PB.r1p_unr_tsafe; r1p_inst's r1p_core call is unchanged but for its comment. *)
(** * W5E.R1PInstA — R1P composed at the A5 instance (      ,           ;           s3,               ).  NEW.
           's W5D/R1PA.r1p_core gives R1P's three model premises at ONE fuel from A4's start relation (HP [] / HA []
    / OBS) and the accounting invariant at main entry (INV A mo WHOLEB), under ONE named foreign hypothesis, the
    plain whole program's fuel adequacy (unit-d's [R1P_PLAIN]).  This text supplies r1p_core's premises at the
    instance, exactly as W5D/A4EHypA does for A4E:
    - HP []: unit-d's plain partner (RtPlainTopB.plain_core) at the plain start sP0 / moP inp t;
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
    plain start: RtPlainAngI.HPa_start); its new premise INVF mo1 is unit-d's RtPlainR1PB.INVF_moP; and the plain
    premise (r1p_plain_stmt) has TWO conjuncts, tglob and no Unr (ruling (C): no no-tcut, no plain prog_free).
    r4 (        , team-lead     /    ): a THIRD conjunct, the plain partner's safety at the nodes the PIO walk reads
    (ZL2/RtSafeX.r1p_pr), which R1PA r1p_core carries to the ASan program (ZL2W/RtMSpecAR1S.asan_whole_safeN).
    The slot's named witness at the spec's cu / u2win: [r1p_plain_stmt_131], from unit-d's r1p_plain_three131. *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5P_P_Z_infl_defs.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA Nodes RzCPS NodesA Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct AsanPlacement.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtMSpec RtPairSim RtPairA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecAPair.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanSound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_rec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvMainA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A4EAw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A5PartnerA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.InvMainA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.InvMainGlueA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.AsmTopRtJ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.FrmA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.R1PA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_ifaceA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage.
Require LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecALaws.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngI.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtSafeX.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5P_P_Z_infl_defs.slia_W5P_P_Z_infl_defs. (* slia pin (        applier): winner W5P/P/Z_infl_defs.v *)
Module RPT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.
Module ARa := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.
Module AIa := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngI.
Module RPR1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.
Module CSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.
Module P1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.
Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.
Module DIA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_ifaceA.
Module RMAL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecALaws.
Module RPP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.
Module DMH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvMainA1.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RMSAP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecAPair.
Module APSd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanSound.
Module IMG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.InvMainGlueA.
Module ATJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.AsmTopRtJ.
Module R1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.R1PA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation knil := (kexc (fun (_ : Empty_set) (_ : PState) (_ : Model) => t_nil)).

(** unit-d's NAMED fact (R1PA's plain premise), r3 (ruling (C)): AT THE PLAIN PARTNER only, unit-d's start
    (RtPlainTopB.sP0, RtPlainP1.moP inp t) for a valid argv and an in-range tid, the plain whole program has SOME fuel
    with tglob, no Unr path and (r4,         ) the safety at the nodes the PIO walk reads (RtSafeX.r1p_pr along
    nstep_ok).  r1p_inst feeds exactly these argv / s1 / mo1. *)
Definition r1p_plain_stmt {CE__ : Ceiling} (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool)
    : Prop :=
  forall (inp : ProcInput) (t : word), valid_input inp -> APSd.APS.tid_ok t ->
  exists fuel : nat,
    tglob nstep_ok RPP.PhiPl
      (rt_whole_g RtPairA.alP cu u2win DR.pstage fuel (argv_Z (in_argv inp)) RPT.sP0) (P1.moP inp t)
    /\ (forall tr mo', ~ tpath nstep_ok
          (rt_whole_g RtPairA.alP cu u2win DR.pstage fuel (argv_Z (in_argv inp)) RPT.sP0) (P1.moP inp t) tr Unr mo')
    /\ tsafe nstep_ok OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtSafeX.r1p_pr
         (rt_whole_g RtPairA.alP cu u2win DR.pstage fuel (argv_Z (in_argv inp)) RPT.sP0) (P1.moP inp t).

(** the slot's witness at the spec's compressor / window predicate: unit-d's r1p_unr_tsafe closed at 1.3.1
    (RtPlainNilB.RTM131, as r1p_plain_three131): its no Unr, and its safety cut to the PIO walk's nodes
    (r4,           RtSafeX.tsafe_rt_pr); tglob by tglob_true *)
Lemma r1p_plain_stmt_131 {CE__ : Ceiling} : r1p_plain_stmt CSp.cu_spec CSp.u2win_spec.
Proof.
  intros inp t VI Ht.
  destruct (RPR1.r1p_unr_tsafe OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.RTM131
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.pn_lc_rt inp t VI Ht) as (fuel & U & S).
  exists fuel. split; [exact (RPR1.tglob_true nstep_ok _ (P1.moP inp t))|]. split; [exact U|].
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtSafeX.tsafe_rt_pr _ _ S).
Qed.

Section R1PInst.
Context {CE__ : Ceiling} {RN__ : RunRnd} {AR__ : RMSA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Variables (OUT_rep : stdout_st -> mem -> Prop) (ERR_rep : mem -> Prop) (XENV : mem -> Prop) (LIB : mem -> Prop).
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
Variables (rA : list (word * word)) (bA mbA spA : word) (limA : Z).
Hypothesis R1P_PLAIN : r1p_plain_stmt cu u2win.

Let s0 : PState := ps_init (reservedZ asegs).

(** AsmTopRtJ's R1P (input-bound form) at the instance: mtop := clear_mat, step := nstep_ok, silent := mem_node *)
Theorem r1p_inst : forall (inp : ProcInput) (fs : Fs) (B : rtsB) (usp ap : Z) (ms : machine_state) (c : config),
  valid_argv (in_argv inp) -> DMH.STARTM RTBA OUT_rep ERR_rep XENV LIB (in_argv inp) B usp ap ms -> GH RTBA B ms c ->
  m_fds (cfg_model c) = fds0 -> m_fs (cfg_model c) = fs -> alloc_top (m_vmmaps (cfg_model c)) <= alloc_ceiling ->
  forall (t : word), FrmA.FRm rA bA mbA spA limA c inp /\ valid_input inp -> m_tid (cfg_model c) = Some t ->
  exists fuel : nat,
    unr_free nstep_ok (ATJ.Wm cu u2win fuel (in_argv inp) s0) (clear_mat (cfg_model c))
    /\ prog_free nstep_ok nexit mem_node (ATJ.Wm cu u2win fuel (in_argv inp) s0) (clear_mat (cfg_model c))
    /\ sinv nstep_ok nexit mem_node (ATJ.Wm cu u2win fuel (in_argv inp) s0) (clear_mat (cfg_model c)) knil.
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
  pose proof (IMG.main_facts_glue_at (fst B) (cfg_model c) (clear_mat (cfg_model c)) HL HARTM eq_refl eq_refl eq_refl
                He Ht Hl Hv AR__ (eq_sym Lsb) (eq_sym Lpab)) as HMF.
  pose proof (inv_main _ _ _ HMF) as HI.
  (* HP []: unit-d's plain partner *)
  pose proof (RPT.plain_core cu u2win inp t (reservedZ asegs) (Hok t HT) Hcr Hvim) as (Hso & H1 & _).
  set (rP := segments_reserved OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage.rt_psegs).
  set (bP := P1.brkP). set (mbP := P1.mbP). set (spP := P1.spP).
  set (limP := LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_source).
  (* OBS: the hole's frame (the partner model P1.moP inp t is with_tid t (init_model rP bP mbP spP limP inp)) *)
  pose proof (strip_eq_of_parts (cfg_model c) (init_model rA bA mbA spA limA inp) t
                (APSd.APS.mstrip_parts _ _ HST) HT) as HF.
  pose proof (OBS_of_strip RPT.sP0 s0 (P1.moP inp t) _ Hso
                (hole_partner_strip (cfg_model c) rA bA mbA spA limA rP bP mbP spP limP inp t HF)) as HO.
  (* HA []: HA_init from the alloc_top bound *)
  assert (HAI : RMAL.HA [] s0 (clear_mat (cfg_model c))) by exact (RMAL.HA_init s0 (clear_mat (cfg_model c)) HTOP).
  (* r3:        's R1PA r3 r1p_core at the ANGELIC law (unit-d's plain_laws_ang over HPa; HPa [] at the plain start
     by HPa_start), INVF at the plain start (INVF_moP), and its last premise unit-d's plain facts AT THE PARTNER *)
  pose proof (AIa.HPa_start inp t (Hok t HT) Hcr Hvim) as H1a.
  destruct (R1.r1p_core RPP.PhiPl ARa.HPa RtPairA.alP ARa.plain_laws_ang cu u2win DR.pstage OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.g_read_stage (argv_Z argv)
              [] RPT.sP0 (P1.moP inp t) s0 (clear_mat (cfg_model c)) H1a HAI HO HI (RPR1.INVF_moP inp t)
              (*          (    /    ): R1P_PLAIN's third conjunct is the plain partner's RtSafeX.r1p_pr safety *)
              (R1P_PLAIN inp t Hvin (Hok t HT)))
    as (fuel & U & P & S).
  exists fuel.
  change (ATJ.Wm cu u2win fuel argv) with (WmA cu u2win fuel argv).
  rewrite (WmA_whole cu u2win fuel argv).
  exact (conj U (conj P S)).
Qed.

End R1PInst.
