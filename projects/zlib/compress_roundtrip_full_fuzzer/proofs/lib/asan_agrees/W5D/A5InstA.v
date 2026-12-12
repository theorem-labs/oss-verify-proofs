(** * W5D.A5InstA — A5 (      ,           ): HTOP at the INSTANCE, with only the OPEN slots left.  NEW.
    KFIX (                 , errno (ii'),           s1a): FUZZJ is at rt_cstatic := W5D/CstaticNeA.client_static_ne
    (client_static minus libc's errno cell), and carries DrvFuzzA r5's two entry conjuncts; nothing else moves.
    A5MainA's [HTOP] is AsmTopRtJ.main_realizesJ at RT := RTBA AR for every AR.  This file applies main_realizesJ at
    the instance and plugs in every slot that is already a CLOSED theorem, so its Section hypotheses are exactly the
    slots still open (a census by construction; each statement is AsmTopRtJ's word for word at the instance, by the
    Local Notations below).
    The instance: RT := RTBA AR (W5D/RtbArA), step := nstep_ok, nexit := Lib/Nodes' nexit, silent := RtPairSim's
    mem_node, MR := JInstS.MRS, mtop := clear_mat, rt_ff5 := ff5_B, rt_slot5 := slot5_B, T := RtPlainTop.Tdef cu u2win,
    FR := FrmA.FRm rA bA mbA spA limA.
    PLUGGED (closed): CF_DRV (D_cost.credit_drv_fits_ok), MR_mat (MRS_mat), MR_top (MRS_clear), MALLJ / FREEJ from the
    core contracts (MallocCoreJ), ART_live_place / ART_ff5_slot / ART_slot_place / ART_live_ff_apart (RtbaLawsA),
    ART_vsh_resetJ (RtbaVshJ), A4E (A4EHypA.a4e_hyp, under its ANG).
    r2: the footprints are the ASan image's (OUT_repA / ERR_repA / IO_FPA / XENVA / XENV_FPA / LIB_A, as A5TopA), so
    OUT_loc / ERR_loc / XENV_loc / LIB_loc / IO_img / XENV_img are W5A's OUT_locA / ERR_locA / XENV_locA / LIB_A_loc /
    IO_imgA / XENV_imgA, and XTR is TRINIT plus X_xdefs' XENVA_incb / XENVA_resume / INCB_fpA.
    r3: ANG DISCHARGED (ANG_inst, unit-d's                    ).
    r4: AF_DRV DISCHARGED by RtbArA r2's rtba_drv (route (a): drv_consts in RTBA's ART; the contracts' discharges
    and the start-up carry it, their frame lines /        's witness).
    r5: g-residue's six DISCHARGED (W5D/RtbaSlotsA over RtbArA r2 + DrvKeepA, W5D/FzSoA): AF := AF_RTBA,
    ART_flag_place := ART_flag_place_RTBA at rt_flag5 := RTB_flag.flag5_B, ART_sha := ART_sha_RTBA,
    ART_allowB := ART_allowB_RTBA at rt_allowB := RtbaSlotsA.allowBA, FZ_R0 := FZ_R0_A, FZ_SO := FZ_SO_A.  Each is
    restated below at the slot's own text (the *_inst lemmas), so a conversion slip shows here.
    r6: MCPY DISCHARGED (       's            ,         PASS       ): MCPY_inst := MemcpyEvtRtba.memcpy_evtA_RTBA.
    r7 (RtbArA r3, the MALLC ceiling link): RT := RTBA at the Section's ceiling CE__ (@RTBA CE__ AR__).
    r8 (RtbArA r4,          ): RT := RTBA at the run's layout LAY too (@RTBA CE__ AR__ LAY), a Section Context.
    r8f (          s4): MALLC := MallocJRtba.mallc_RTBA, FREEC := FreeJClosed.freec_RTBA_closed (both closed).
    r9 (        , envAX r14 at the harness call; re-cut over r8f as         ,           s3): AsmTopRtJ's three new
    Section facts are PLUGGED here: SP0 := l_sp0 LAY with NEW rtba_sp0_inst (the layout pin), and LIB_A_of := the
    identity (LIB is LIB_A).
    r10 (      ,           s3; re-cut over          as       ): R1P PLUGGED by W5D/R1PInstA.r1p_inst (AsmTopRtJ's
    R1P now binds inp / t / FR as A4E does); its foreign premise R1P_PLAIN (unit-d: the plain whole program's fuel
    adequacy) is the open slot.
    r11t (TRINIT,          ; carry re-asked       ): TRINIT PLUGGED by NEW W5D/A/X_trinit.tr_xenv_okA (live A/X_trinit
    carried:        's reloc_map7t mover + the w5a text carry by hand, cap29); 14 open.
    OPEN (Section hypotheses here, 14; the next line's TRINIT / MALLC / FREEC are lemmas now): TRINIT, MALLC / FREEC,
    FRN, VPRJ, FPRJ, FWRJ, READJ, OPNJ, CLSJ, FUZZJ, CSTK, HSTK, FCSTK, FSSTK, EXITJ, R1P. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA Nodes RzCPS NodesA Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Rnd.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg asan_agrees.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtM2DefsA RtM2MemDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM3DefsA RtEnvA0 RtEnvA5 RtEnvAX DrvCallA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A.D_cost.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A.D_trdefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A.D_trpro.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvContractsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvTRunA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvTRunA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvVprLeafA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvFuzzA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvTRunA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvContractsJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvTRunJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainJ1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import DiagIoIfaceJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMainJA.
(* the instance's texts *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_iodefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_xdefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtPairSim.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSP.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSPK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaVshJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.FrmA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A4EHypA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngI.
(* r5: g-residue's slot texts *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.FzSoA.
(* r6:        's MCPY *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MemcpyEvtRtba.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocJRtba.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.FreeJClosed.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.R1PInstA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A.X_trinit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.CstaticNeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtPairA RtPairAN.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_defs.slia_W5P_P_Z_infl_defs. (* slia pin (        applier): winner W5P/P/Z_infl_defs.v *)
Local Notation asegs := RtImageA.rta_psegs.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module ATJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ expanded *)
(* kitfix4 alias stage: Module A4H := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A4EHypA expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module RPT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop expanded *)
(* kitfix4 alias stage: Module P1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1 expanded *)
(* kitfix4 alias stage: Module RPP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain expanded *)
(* kitfix4 alias stage: Module FRA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.FrmA expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module RFL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag expanded *)
(* kitfix4 alias stage: Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA expanded *)
(* kitfix4 alias stage: Module FZS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.FzSoA expanded *)
(* kitfix4 alias stage: Module MJR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocJRtba expanded *)
(* kitfix4 alias stage: Module FJC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.FreeJClosed expanded *)
(* kitfix4 alias stage: Module R1PI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.R1PInstA expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module XTRI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A.X_trinit expanded *)
Import ListNotations.
Open Scope Z_scope.

Section A5Inst.
Context {CE__ : Ceiling} {RN__ : RunRnd} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
(** r8 (RtbArA r4): the run's layout *)
Context {LAY : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.layoutA}.

(** the instance, by notation, so the open slots below read as AsmTopRtJ's text *)
Local Notation RT := (@RTBA CE__ AR__ LAY).
Local Notation step := nstep_ok.
Local Notation silent := mem_node.
Local Notation MR := MRSp.
Local Notation rt_ff5 := ff5_B.
Local Notation rt_slot5 := slot5_B.

(** r2: the driver's footprints are the ASan image's (W5A/A I_iodefs / X_xdefs / L_libA, as A5TopA's), and their six
    locality / placement facts are those texts' closed lemmas *)
Local Notation OUT_rep := OUT_repA.
Local Notation ERR_rep := ERR_repA.
Local Notation IO_FP := IO_FPA.
Local Notation XENV := XENVA.
Local Notation XENV_FP := XENV_FPA.
Local Notation LIB := LIB_A.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Variable addr : gptr -> Z.
(* r5: the flag cell and the allowance are g-residue's instance choices (their            note, section 3) *)
Local Notation rt_flag5 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.flag5_B.
Local Notation rt_allowB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable fcstk : Z.
Variable fsstk : Z.
Variables (rA : list (word * word)) (bA mbA spA : word) (limA : Z).

Local Notation T := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.Tdef cu u2win).
Local Notation FR := (fun (c : config) (inp : ProcInput) => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.FrmA.FRm rA bA mbA spA limA c inp /\ valid_input inp).
Local Notation Wm := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ.Wm cu u2win).

(** ** OPEN slots (AsmTopRtJ's text at the instance) *)
(* r5: AF is RtbaSlotsA.AF_RTBA (AF_inst below) *)
(* r4: AF_DRV is RtbArA.rtba_drv (route (a): drv_consts is part of RTBA's ART) *)
(** r2: XTR's three env conjuncts are X_xdefs' closed lemmas; its first conjunct, target_run's prologue walk
    (trinit_contract) at the ASan image: r11t, the carried walk's first conjunct *)
Lemma TRINIT : trinit_contract XENV XENV_FP.
Proof. exact (proj1 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A.X_trinit.tr_xenv_okA). Qed.
(** the core contracts (MALLJ / FREEJ follow by MallocCoreJ) *)
(* r8f (          s4): MALLC and FREEC are PLUGGED, both at RTBA r4 / MRS r6 with no premise:
               's MallocJRtba.mallc_RTBA (        ,         PASS       ) and             's
   FreeJClosed.freec_RTBA_closed (            ,         PASS       ), each A5InstA's slot constant for constant *)
Lemma MALLC : malloc_coreJ step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocJRtba.mallc_RTBA CE__ AR__ LAY OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSPK.artm_kbl_ok). Qed.
Lemma FREEC : free_coreJ step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.FreeJClosed.freec_RTBA_closed CE__ AR__ LAY OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSPK.artm_kbl_ok). Qed.
(* r6: MCPY is        's MemcpyEvtRtba.memcpy_evtA_RTBA (MCPY_inst below) *)
Hypothesis FRN : free_null_evtA RT.
Hypothesis VPRJ : vprintf_emit0_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP ps_so set_so_ps.
Hypothesis FPRJ : @fprintf_diag_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP PState.
Hypothesis FWRJ : @fwrite_diag_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP PState.
Hypothesis READJ : @read_implJ step nexit silent MR RT PState.
Hypothesis OPNJ : @open_implJ step nexit silent MR RT PState.
Hypothesis CLSJ : @close_implJ step nexit silent MR RT PState.
(* KFIX (errno (ii'),                  ): the instance statics without errno (W5D/CstaticNeA) *)
Hypothesis FUZZJ : @rfuzz_one_stmtJ PState gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win) addr RT rt_ff5 rt_slot5
                     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.CstaticNeA.client_static_ne
                     rt_flag5 rt_allowB cstk hstk fcstk fsstk step nexit silent MR.
(* r5: FZ_SO, FZ_R0, ART_sha, ART_allowB, ART_flag_place are g-residue's theorems (the *_inst lemmas below) *)
Hypothesis CSTK : forall k, 0 <= cstk k <= LOFIT - 1792.
Hypothesis HSTK : forall h, 0 <= hstk h <= LOFIT - 1792.
Hypothesis FCSTK : 0 <= fcstk <= LOFIT - 1792.
Hypothesis FSSTK : 0 <= fsstk <= LOFIT - 1792.
Hypothesis EXITJ : @exit_implJ step nexit silent MR RT OUT_rep ERR_rep XENV PState ps_so set_so_ps.
(* r10 (      ,           s3): R1P is PLUGGED by W5D/R1PInstA.r1p_inst (       's R1PA.r1p_core at the
   instance); what stays open is its one foreign premise, unit-d's plain fuel adequacy for every argv *)
Hypothesis R1P_PLAIN : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.R1PInstA.r1p_plain_stmt cu u2win.
(** r5: g-residue's six, each at the slot's own text (AsmTopRtJ's, at the instance) *)
Lemma AF_inst : art_facts RT.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.AF_RTBA. Qed.

Lemma FZ_SO_inst : forall fuel d s r s', mleaf (rt_fuzz_one OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win) fuel d) s r s' ->
  ps_so s' = ps_so s.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.FzSoA.FZ_SO_A cu u2win). Qed.

Lemma FZ_R0_inst : forall fuel d s r s', mleaf (rt_fuzz_one OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win) fuel d) s r s' -> r = 0.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.FZ_R0_A cu u2win). Qed.

Lemma ART_sha_inst : forall Σ m, ART RT Σ m -> sha_consts m.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_sha_RTBA. Qed.

Lemma ART_allowB_inst : forall Σ m, ART RT Σ m -> rt_allowB Σ.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_allowB_RTBA. Qed.

Lemma ART_flag_place_inst : forall Σ m f, ART RT Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= rt_sp0 RT Σ - STACK_WIN_X
  /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (rt_live RT Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA. Qed.

(** r6:        's MCPY at the slot's text *)
Lemma MCPY_inst : memcpy_evtA RT.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MemcpyEvtRtba.memcpy_evtA_RTBA CE__ AR__ LAY). Qed.

(** r3: A4E's one hypothesis (A4EHypA r4) is DISCHARGED by unit-d's                     (58a21a07): the angelic law
    RtPlainAngR.plain_laws_ang at HPa := RtPlainAngR.HPa, and its start RtPlainAngI.HPa_start (tid_ok is
    PID_MAX_ENVELOPE's range by conversion) *)
Lemma ANG_inst : exists HPa : list (bptr * Z) -> PState -> Model -> Prop,
  alloc_laws_ang OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairPlain.PhiPl HPa RtPairA.alP
  /\ forall (inp : ProcInput) (t : word), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.APS.tid_ok t ->
       in_channel_reader inp = true -> valid_image inp ->
       HPa [] OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainTop.sP0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainP1.moP inp t).
Proof.
  exists OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngR.HPa.
  split; [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngR.plain_laws_ang|].
  intros inp t Hok Hcr Hvim. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainAngI.HPa_start inp t Hok Hcr Hvim).
Qed.

(** r2: XTR from TRINIT and X_xdefs' env lemmas *)
Lemma XTR_inst : tr_xenv XENV XENV_FP.
Proof.
  split; [exact TRINIT|]. split; [exact XENVA_incb|]. split; [exact XENVA_resume| exact INCB_fpA].
Qed.

(**          (envAX r14 at the harness call): the run's stack origin is l_sp0 LAY at every RTBA state (the layout
    pin), so AsmTopRtJ's SP0 := l_sp0 LAY; its LIB_A_of is the identity, LIB being LIB_A here *)
Lemma rtba_sp0_inst : forall (B : rts RT) (m : mem), ART RT B m ->
  rt_sp0 RT B = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.l_sp0 LAY.
Proof.
  intros B m H.
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.l_sp0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.lay (fst B))
          = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.l_sp0 LAY).
  rewrite (rtba_lay B m H). reflexivity.
Qed.

(** ** HTOP at this AR, from main_realizesJ with every closed slot plugged in *)
Theorem htop_inst : forall (inp : ProcInput) (fs : Fs) (B : rts RT) (usp ap : Z) (ms : machine_state) (c : config),
  valid_argv (in_argv inp) -> STARTM RT OUT_rep ERR_rep XENV LIB (in_argv inp) B usp ap ms -> GH RT B ms c ->
  m_fds (cfg_model c) = fds0 -> m_fs (cfg_model c) = fs -> alloc_top (m_vmmaps (cfg_model c)) <= alloc_ceiling ->
  forall (t : word), FR c inp -> m_tid (cfg_model c) = Some t ->
  realizes asegs c (T inp t).
Proof.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.AsmTopRtJ.main_realizesJ CE__ RN__ AR__ RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF_inst rtba_drv OUT_locA ERR_locA XENV_locA
           LIB_A_loc IO_imgA XENV_imgA XTR_inst credit_drv_fits_ok step nexit silent MR MRSp_mat
           (mallj_raw_of_core step nexit silent MR RT MALLC) (freej_raw_of_core step nexit silent MR RT FREEC)
           MCPY_inst FRN VPRJ FPRJ FWRJ READJ OPNJ CLSJ cu u2win addr rt_ff5 rt_slot5 rt_flag5 rt_allowB cstk hstk fcstk fsstk
           FUZZJ FZ_SO_inst FZ_R0_inst ART_sha_inst ART_live_place_RTBA ART_ff5_slot_RTBA ART_slot_place_RTBA ART_allowB_inst
           ART_live_ff_apart_RTBA ART_flag_place_inst ART_vsh_resetJ_RTBA CSTK HSTK FCSTK FSSTK
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.l_sp0 LAY) rtba_sp0_inst (fun m H => H) EXITJ clear_mat
           (fun mo H => MRSp_clear mo H) T FR
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.R1PInstA.r1p_inst OUT_rep ERR_rep XENV LIB cu u2win rA bA mbA spA limA R1P_PLAIN)
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A4EHypA.a4e_hyp OUT_rep ERR_rep XENV LIB cu u2win rA bA mbA spA limA ANG_inst)).
Qed.
End A5Inst.
