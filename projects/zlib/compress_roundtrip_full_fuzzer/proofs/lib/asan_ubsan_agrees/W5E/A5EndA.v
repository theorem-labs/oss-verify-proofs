(*               (          ): W5E/A5EndA.v from W5D/A5EndA.v, stage md5                                  *)
(** * W5E.A5EndA -                    (step 4 of the combined halting row,           s2): the B twin of           
    l.1-321, in DEV.  NEW.
    The combined (both-image) round trip's endgame instance: W5E/A5InstA.htop_inst at the spec's compressor, with FRN,
    R1P_PLAIN and T_NIL as at A, every driver and stack slot discharged, and ONE Section premise, FUZZ (B's FUZZ at
    W5E/RtStkA's stacks;        's RtFuzzJBXB5.fuzzJ2B_B5 fills it, interface agreed       );
    [a5_end_srz] / [asan_halts_end] are A's two theorems at the both image (Tgt_compress_roundtrip_full_fuzzer_both,
    W5E/AsanHaltsA's image), names kept as the carried twins keep them.
    Made by:           's s3 mover over W5D/A5EndA (names pass, kit r7 =                 db907dab with zl2w table r2,
    so ZL2W.RtExit02A stays shared; the 4 frame rows of                    for rest_slots), cut before section 5
    (the deflate tops:        's own ZL2W/RtDeflNeBX), every
    `Module X := P.` alias expanded to its full path (                         no Module alias in this file), the
    Requires only the cut part used dropped; then, by hand, only rest_of_fuzz's proof:
    - VPRJ / FPRJ / FWRJ / EXITJ from ZL2W/DrvJRtbaB2 (          ; live's DrvJRtbaB holds the other three);
    - the 4 stack bounds from W5E/RtStkA's CSTK_B / HSTK_B / FCSTK_B / FSSTK_B, restated in rest_slots' shape by the
      bridge lemmas [cstk_slot] .. [fsstk_slot] (LOFIT = LOFIT_B =         ). *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5P_P_Z_infl_defs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA Nodes RzCPS NodesA Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg asan_ubsan_agrees.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtM2DefsB RtM2MemDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM3DefsB RtEnvB0 RtEnvB5 RtEnvBX DrvCallB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A.D_cost.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A.D_trdefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A.D_trpro.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvContractsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvTRunA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvTRunA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvVprLeafA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvFuzzA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvTRunA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvMainA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvMainA3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvContractsJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvTRunJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvMainJ1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import DiagIoIfaceJB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
(* the instance's texts *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_iodefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_xdefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtPairSim.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaVshJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.
(* r5: g-residue's slot texts *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
(* r6:        's MCPY *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.R1PInstA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtPairA RtPairAN.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_both.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.SpinAlg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanSound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A5InstA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A5TopA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_freenullE.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.FO Require Import FOCore.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimTableI.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.RzMustExitA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.TsemGoodA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.AsanHaltsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02A.
(* r2: DEFL5's texts *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaBP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstSP.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
(* KFIX (errno (ii')): the instance statics without errno; RtcaDeflTop's generic tops *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.CstaticNeA.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5P_P_Z_infl_defs.slia_W5P_P_Z_infl_defs. (* slia pin (        applier): winner W5P/P/Z_infl_defs.v *)
(* r4: leaf r5's deflate cost / need / potential at AX (all 0) *)

(** the ASan halts row's exit codes (render Proof.v l.188, ZlibCompressRoundtripFullFuzzerHaltsAsanExits.codes) *)
Definition S02 : list word := [Z_to_bv 64 0; Z_to_bv 64 2].

(** the plain spec's T is good at S02 for every tid and ceiling: unit-d's        facts through TsemGoodA *)
Lemma tdef_good : forall (CE : Ceiling) inp t,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.RzMustExitA.no_kill (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.Tdef CE OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec inp t)
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.RzMustExitA.codes_in S02 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.Tdef CE OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec inp t).
Proof.
  intros CE inp t. split.
  - intros tr (fuel & _ & Ht) sig fs Hin.
    exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.TsemGoodA.tsem_good_P_knil OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.P02 S02 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02A.P02_exits _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02A.tsafe_rt_whole_g_P02 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec fuel (argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t)))
             tr Ht sig fs Hin).
  - intros tr (fuel & _ & Ht) code fs Hin.
    exact (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.TsemGoodA.tsem_good_P_knil OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.P02 S02 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02A.P02_exits _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02A.tsafe_rt_whole_g_P02 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec fuel (argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t)))
             tr Ht code fs Hin).
Qed.

(** ** 1. FRN at RTBA:             's rtbLD_free_null_evt at lay_link's body (RTBA is RTB_LDf L by conversion) *)
Lemma frn_rtba {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.layoutA} : free_null_evtA (@RTBA CE__ AR__ LAY).
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_freenullE.rtbLD_free_null_evt
           (fun l => l = LAY /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.l_SB LAY = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.a_rb /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.l_PAB LAY = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.a_pab /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.l_ACEIL LAY <= alloc_ceiling
                     /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.l_vsh LAY = [])).
Qed.

(** ** 2. The slots still open, at the spec's compressor (cu := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec, u2win := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec): A5InstA's
    Section hypotheses word for word, under its own notations *)
Section Rest.
Context {CE__ : Ceiling} {RN__ : RunRnd} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes}.
Context {LAY : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.layoutA}.
Local Notation RT := (@RTBA CE__ AR__ LAY).
Local Notation step := nstep_ok.
Local Notation silent := mem_node.
Local Notation MR := MRSp.
Local Notation rt_ff5 := ff5_B.
Local Notation rt_slot5 := slot5_B.
Local Notation OUT_rep := OUT_repA.
Local Notation ERR_rep := ERR_repA.
Local Notation IO_FP := IO_FPA.
Local Notation XENV := XENVA.
Local Notation rt_flag5 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.flag5_B.
Local Notation rt_allowB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.allowBA.
Local Notation cu := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec.
Local Notation u2win := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec.
Variable addr : gptr -> Z.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable fcstk : Z.
Variable fsstk : Z.

Definition rest_slots : Prop :=
  vprintf_emit0_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP ps_so set_so_ps
  /\ @fprintf_diag_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP PState
  /\ @fwrite_diag_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP PState
  /\ @read_implJ step nexit silent MR RT PState
  /\ @open_implJ step nexit silent MR RT PState
  /\ @close_implJ step nexit silent MR RT PState
  /\ @rfuzz_one_stmtJ PState gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win) addr RT rt_ff5 rt_slot5 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.CstaticNeA.client_static_ne
       rt_flag5 rt_allowB cstk hstk fcstk fsstk step nexit silent MR
  /\ (forall k, 0 <= cstk k <= LOFIT - 1872)
  /\ (forall h, 0 <= hstk h <= LOFIT - 1856)
  /\ (0 <= fcstk <= LOFIT - 1856)
  /\ (0 <= fsstk <= LOFIT - 1856)
  /\ @exit_implJ step nexit silent MR RT OUT_rep ERR_rep XENV PState ps_so set_so_ps.

(** r2: the one conjunct still open, FUZZJ (g-residue), word for word as in [rest_slots] *)
Definition fuzz_slot : Prop :=
  @rfuzz_one_stmtJ PState gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win) addr RT rt_ff5 rt_slot5 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.CstaticNeA.client_static_ne
    rt_flag5 rt_allowB cstk hstk fcstk fsstk step nexit silent MR.
End Rest.

(** W5E/RtStkA's stack bounds (B's shape: 0 <= c /\ 16 + c <= LOFIT_B - 1696) in rest_slots' shape *)
Lemma cstk_slot : forall k, 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.cstkA k <= LOFIT - 1872.
Proof.
  intros k. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.CSTK_B k) as [H0 H1].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.LOFIT_B in H1. unfold LOFIT. lia.
Qed.
Lemma hstk_slot : forall h, 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.hstkA h <= LOFIT - 1856.
Proof.
  intros h. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.HSTK_B h) as [H0 H1].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.LOFIT_B in H1. unfold LOFIT. lia.
Qed.
Lemma fcstk_slot : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fcstkA <= LOFIT - 1856.
Proof.
  destruct OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.FCSTK_B as [H0 H1].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.LOFIT_B in H1. unfold LOFIT. lia.
Qed.
Lemma fsstk_slot : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fsstkA <= LOFIT - 1856.
Proof.
  destruct OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.FSSTK_B as [H0 H1].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.LOFIT_B in H1. unfold LOFIT. lia.
Qed.

(** r2: every conjunct of [rest_slots] but FUZZJ, discharged: the driver slots by ZL2W/DrvJRtbaB (unit-d), the stack
    bounds by W5D/RtStkA (g-residue) at its stacks *)
Lemma rest_of_fuzz : forall (CE : Ceiling) (AR : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes) (LAY : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.layoutA) (addr : gptr -> Z),
  @fuzz_slot CE AR LAY addr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.cstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.hstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fcstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fsstkA ->
  @rest_slots CE AR LAY addr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.cstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.hstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fcstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fsstkA.
Proof.
  intros CE AR LAY addr FUZZJ.
  exact (conj (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaBP.VPRJ_RTBAP CE AR LAY) (conj (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaBP.FPRJ_RTBAP CE AR LAY) (conj (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaBP.FWRJ_RTBAP CE AR LAY)
        (conj (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaBP.READJ_RTBAP CE AR LAY) (conj (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaBP.OPNJ_RTBAP CE AR LAY) (conj (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaBP.CLSJ_RTBAP CE AR LAY)
        (conj FUZZJ (conj cstk_slot (conj hstk_slot (conj fcstk_slot (conj fsstk_slot
        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaBP.EXITJ_RTBAP CE AR LAY)))))))))))).
Qed.

(** ** 3. The ASan round trip's start-up realization (the halts row's SRZ, row 1's front half) at the endgame instance:
    A5TopA.a5_top_r4 at T := RtPlainTopB.Tdef cu_spec u2win_spec, with HTOP := A5InstA.htop_inst plugged with
    FRN := frn_rtba, R1P_PLAIN := R1PInstA.r1p_plain_stmt_131 (unit-d's, closed at 1.3.1) and the rest as REST (r2:
    [rest_end], from FUZZ by [rest_of_fuzz]); the top's T_NIL := RtPlainNilB.plain_nil1 (unit-d's, closed at 1.3.1) *)
Section End.
Context {RN__ : RunRnd}.
Variable addr : gptr -> Z.
(** r2: the ONE premise, FUZZJ at RtStkA's stacks *)
Hypothesis FUZZ : forall (CE : Ceiling) (AR : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes) (LAY : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.layoutA),
  @fuzz_slot CE AR LAY addr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.cstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.hstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fcstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fsstkA.

Lemma rest_end : forall (CE : Ceiling) (AR : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes) (LAY : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.layoutA),
  @rest_slots CE AR LAY addr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.cstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.hstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fcstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fsstkA.
Proof. intros CE AR LAY. exact (rest_of_fuzz CE AR LAY addr (FUZZ CE AR LAY)). Qed.

Theorem a5_end_srz : forall (en : ExecEntry) (inp : ProcInput),
  valid_entry (mkImage Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments
                 Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs) en inp ->
  valid_input inp ->
  (*         (lps 7706): over the run's list (image ++ vDSO pair), as MustExit.must_exit_in_scfg reads it *)
  srealizes (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
    (init_config (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
       Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs
       (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) SanitizerBudgets.lim_target inp)
    (fun tr => exists t, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanSound.APS.tid_ok t /\ @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.Tdef (ceiling_of_sp (bv_unsigned (en_sp en))) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec inp t tr).
Proof using RN__ addr FUZZ.
  intros en inp Hve Hvi.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A5TopA.a5_top_r4 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.Tdef (ceiling_of_sp (bv_unsigned (en_sp en))) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec) en inp); [| exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.plain_nil1 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.pn_lc_rt inp Hvi) | exact Hve
                                                                      | exact Hvi].
  intros AR LAY inp' fs B usp ap ms c VA HST HG HFD HFS HTOP t HFR HTID.
  destruct (rest_end (ceiling_of_sp (bv_unsigned (en_sp en))) AR LAY)
    as (VPRJ & FPRJ & FWRJ & READJ & OPNJ & CLSJ & FUZZJ & CSTK & HSTK & FCSTK & FSSTK & EXITJ).
  eapply htop_inst;
    [exact frn_rtba | exact VPRJ | exact FPRJ | exact FWRJ | exact READJ | exact OPNJ | exact CLSJ | exact FUZZJ
    | exact CSTK | exact HSTK | exact FCSTK | exact FSSTK | exact EXITJ | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.R1PInstA.r1p_plain_stmt_131
    | exact VA | exact HST | exact HG | exact HFD | exact HFS | exact HTOP | exact HFR | exact HTID].
Qed.

(** ** 4. The ASan halts row at this instance (the graded slot, render Proof.v l.577-582, with
    HaltsCfgForcedOnly.cfg := forced_only_cfg and the codes S02): W5D/AsanHaltsA's chain with SRZ := a5_end_srz and
    TGOOD := good_union over tdef_good; so it rests on FUZZ alone (r2), row 1's one open slot *)
Theorem asan_halts_end : halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source S02 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.AsanHaltsA.asan_img.
Proof using RN__ addr FUZZ.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimTableI.halts_row_mono_inv forced_only_cfg S02 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.AsanHaltsA.asan_img ShippedBudgets.lim_source SanitizerBudgets.lim_target
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.AsanHaltsA.lim_source_le_target).
  intros en inp Hve Hvi _.
  apply (must_exit_in_scfg_mono forced_only_cfg alloc_forced_cfg S02 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.AsanHaltsA.asan_img _ en inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.AsanHaltsA.cfg_le_fo_af
           (run_decided_classic _ _ _ _ _)).
  pose proof (a5_end_srz en inp Hve Hvi) as H.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.AsanHaltsA.good_union S02 (fun t => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanSound.APS.tid_ok t)
                (fun t => @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.Tdef (ceiling_of_sp (bv_unsigned (en_sp en))) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec inp t)
                (fun t => tdef_good _ inp t)) as (NK & CI).
  destruct en as [sp brk0 mbase rnd]. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.AsanHaltsA.asan_img, must_exit_in_scfg.
  cbn [en_sp en_brk en_mmap_base en_draw] in H, NK, CI.
  cbv beta iota zeta.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.RzMustExitA.srealizes_must_exit (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments inp sp mbase) S02 _ _ H NK CI). apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.RzMustExitA.halt_ok_running. reflexivity.
Qed.
End End.
