(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.AsmTopRtJ — r0 (      ,           ; road (A) part A5 at J, R1 option 2).  NEW, in                  Glue only.
    KFIX (                 , errno (ii'),           s1a): FUZZJ is at rt_cstatic := W5D/CstaticNeA.client_static_ne,
    as DrvTRunA4 r3's J call is; nothing else moves.
             (envAX r14 at the harness call, DrvTRunA4 r2): three NEW Section facts passed through to rtarget_run_J,
    SP0 / ART_sp0 (the run's stack origin, the same at every ART state) and LIB_A_of (LIB m -> LIB_A m).

    The ASan top at       's config-level judgment J (W5D/ImplJA's JM, the runtime state the ghost):
      [zlib2_rt_top_131J : forall fuel, rmain_stmtJ step nexit silent MR RT at_mainJ at_exitJ
                                          (run_gA (rt_prog_sA cu u2win fuel))],
                  's ZL2/RtMainJA r1 (        , the ghost-linked exit) instantiated by the driver walk at J
    (W5D/DrvMainA3.rmain_walkJ) and target_run's walk at J (W5D/DrvTRunA4.rtarget_run_J), at road (A)'s allocator
    (              's RtMSpecA          raw_mallocA / raw_freeA, its rt_prog_sA; Driver_ifaceA r2's run_gA / pstageA).
    - [at_mainJ] := main's entry with A's START facts at the ghost (exists usp ap, DrvMainA1.STARTM .. Σ usp ap ms; JM
      adds ASTA at Σ per config):               's RtMainJA header.  [at_exitJ] := W5D/DrvMainJ1.EXITMJ, exit(code) at
      e_exit with exit_implJ's premises at the ghost.
    - The judgment's instance (step, nexit, silent, MR) stays a parameter, with MR_mat its one law here.        's MR
             (      ): MR := same_but_materialized plus fds 1 and 2 FdChannel; J_obs's instance is A5's next step.
    - Whatever this file cannot discharge from a package stays a Section Hypothesis, named, so a planted       lists it:
      the runtime record's facts (RT := g-residue's RT_B), the callee contracts at J (unit-d's DiagIoIfaceJ r1, my
      DrvContractsJ), the harness call at J (DrvFuzzA.rfuzz_one_stmtJ) and its model leaf facts, L3 at J
      (ART_vsh_resetJ; g-residue's ART_vsh_resetJ_RTB at RT_B).  The evt-level contracts (memcpy, free(NULL)) are the
      same as at implM. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg
  Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.RtM2MemDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtM3DefsA
  AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX AsanOnly.ZL2W.DrvCallA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_cost.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_trdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_trpro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvVprLeafA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvFuzzA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvMainA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvMainA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvMainJ1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.DiagIoIfaceJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5P.P.Driver_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2.RtMainJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.CstaticNeA.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

(*            (   ,          ): the main stage over the run's list (image ++ vDSO pair, the run's ROM), from
   main_realizesJ by Lib/RzLiftJ's lift (every system-call node of [realizes] carries its ROM certificate). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.RzLiftJ.

(* the image carries no vDSO text (a computable fact) *)
Lemma asegs_nve_rtj : forall a, vdso_entry_fn asegs a = None.
Proof. apply RzLiftJ.vdso_entry_fn_none. reflexivity. Qed.

Section TopJ.
(* r10 (a1spec-r10a on): the ASan model (raw_mallocA / raw_freeA / rt_prog_sA) reads the runtime's two reservations
   through {AR__ : AsanRes}; the whole Section sits at one instance, which A5's composition picks per config from
   STARTM's Σ (W5D/InvMainGlueA.AR_main: a_rb = l_SB (lay Σ), a_pab = l_PAB (lay Σ)) *)
Context {CE__ : Ceiling} {RN__ : RunRnd} {AR__ :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.

(** the runtime record and the driver's footprints (RT := g-residue's RT_B) *)
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.
Hypothesis CF_DRV : LOOPMAX + COPYMAX + 4 * FUZZ_COST <= CREDIT_DRV.

(** J's instance: the model's step relation, exit relation, silent nodes, and the kernel-model relation MR *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.

(** the driver's callees at J, at road (A)'s allocator (the pointer's address is snd (fst q)) *)
Definition paddrA (q : Prog.bptr) : Z := snd (fst q).
Hypothesis MALLJ : malloc_implJ step nexit silent MR RT ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.raw_mallocA paddrA.
Hypothesis FREEJ : free_implJ step nexit silent MR RT ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.raw_freeA paddrA.
Hypothesis MCPY : memcpy_evtA RT.
Hypothesis FRN : free_null_evtA RT.
Hypothesis VPRJ : vprintf_emit0_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP ps_so set_so_ps.
Hypothesis FPRJ : @fprintf_diag_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP PState.
Hypothesis FWRJ : @fwrite_diag_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP PState.
Hypothesis READJ : @read_implJ step nexit silent MR RT PState.
Hypothesis OPNJ : @open_implJ step nexit silent MR RT PState.
Hypothesis CLSJ : @close_implJ step nexit silent MR RT PState.

(** the harness at road (A)'s model, at J: the call contract and the model's leaf facts, for every fuel *)
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Variable addr : gptr -> Z.
Variable rt_ff5 : rts RT -> Z.
Variable rt_slot5 : rts RT -> Z -> Prop.
Variable rt_flag5 : rts RT -> Z -> Z.
(** r3 (asan r13): envAX's conjunct 30's runtime parameter (RT_B: allowB), the driver's DrvEnvA r4 *)
Variable rt_allowB : rts RT -> Prop.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable fcstk : Z.
Variable fsstk : Z.
(* KFIX (errno (ii'),                  ): the instance statics without errno (W5D/CstaticNeA) *)
Hypothesis FUZZJ : @rfuzz_one_stmtJ PState gptr
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win) addr RT rt_ff5
  rt_slot5
                     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.CstaticNeA.client_static_ne
                     rt_flag5 rt_allowB cstk hstk fcstk fsstk step nexit silent MR.
Hypothesis FZ_SO : forall fuel d s r s', mleaf (rt_fuzz_one
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win) fuel d) s r s' ->
  ps_so s' = ps_so s.
Hypothesis FZ_R0 : forall fuel d s r s', mleaf (rt_fuzz_one
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win) fuel d) s r s' -> r =
  0.

(** the runtime laws target_run's crossing reads (the R2 list; L1-L4 at RT_B; L3 at J) *)
Hypothesis ART_sha : forall Σ m, ART RT Σ m -> sha_consts m.
Hypothesis ART_live_place : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  RTA_SEGTOP <= p /\ p + n <= rt_sp0 RT Σ - STACK_WIN_X /\ apart_shA (p, p + n).
Hypothesis ART_ff5_slot : forall Σ m, ART RT Σ m -> rt_frames RT Σ = [] -> rt_slot5 Σ (rt_ff5 Σ).
Hypothesis ART_slot_place : forall Σ m f, ART RT Σ m -> rt_slot5 Σ f ->
  ((RTA_SEGTOP <= f /\ f + rta_ff_cls <= shad 0) \/ SHTOP <= f) /\ f + rta_ff_cls <= rt_sp0 RT Σ - STACK_WIN_X
  /\ (shad f + rta_ff_sh <= f \/ f + rta_ff_cls <= shad f).
(** r3 (asan r13): envAX's conjunct 30 at the driver's state (RT_B: from RT_state's rt_wf / aw_credit0) *)
Hypothesis ART_allowB : forall Σ m, ART RT Σ m -> rt_allowB Σ.
Hypothesis ART_live_ff_apart : forall Σ m p n f, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> rt_slot5 Σ f ->
  p + n <= f \/ f + rta_ff_cls <= p.
Hypothesis ART_flag_place : forall Σ m f, ART RT Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= rt_sp0 RT Σ - STACK_WIN_X
  /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (rt_live RT Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
Hypothesis ART_vsh_resetJ : forall Σ m, ART RT Σ m ->
  (forall a, rt_ceil RT Σ <= a -> a + 8 <= USTACK_TOP -> a mod 8 = 0 -> zshR asegs m a 1) ->
  exists Σ', ART RT Σ' m /\ rt_vsh RT Σ' = [] /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
             /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_allow RT Σ' = rt_allow RT Σ /\ (forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo)
             (* r2 (kfix-f1-r2, F3): the reset keeps the credit (RtbaVshJ r2) *)
             /\ rt_credit RT Σ' = rt_credit RT Σ.
Hypothesis CSTK : forall k, 0 <= cstk k <= LOFIT - 1792.
Hypothesis HSTK : forall h, 0 <= hstk h <= LOFIT - 1792.
Hypothesis FCSTK : 0 <= fcstk <= LOFIT - 1792.
Hypothesis FSSTK : 0 <= fsstk <= LOFIT - 1792.
(**          (envAX r14 at the harness call; DrvTRunA4's r14 Section facts): the run's stack origin SP0, the
    same at every ART state (RTBA: l_sp0 LAY), and the driver's LIB is W5A's LIB_A (A5InstA: the identity) *)
Variable SP0 : Z.
Hypothesis ART_sp0 : forall Σ m, ART RT Σ m -> rt_sp0 RT Σ = SP0.
Hypothesis LIB_A_of : forall m, LIB m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.L_libA.LIB_A m.

(** A5's entry state at J (RtMainJA's header): main's entry with A's START facts at the ghost *)
Definition at_mainJ (sp0 : word) (argv envp : list (list byte)) (uid : word) (Σ : rts RT) (ms : machine_state) : Prop :=
  exists (usp ap : Z), STARTM RT OUT_rep ERR_rep XENV LIB argv Σ usp ap ms.

(** A5's exit state at J: exit(code) at e_exit with exit_implJ's premises at the ghost *)
Definition at_exitJ (code : Z) (s : PState) (Σ : rts RT) (ms : machine_state) : Prop := EXITMJ RT OUT_rep ERR_rep XENV code s Σ ms.

(** target_run at J at road (A)'s model, for a fuel *)
Lemma rtarget_run_topJ : forall fuel : nat,
  rtarget_run_stmtJ step nexit silent MR RT OUT_rep ERR_rep XENV LIB
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5P.P.Driver_ifaceA.run_gA
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rt_prog_sA cu u2win fuel)).
Proof using AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR CF_DRV MCPY FRN FZ_SO FZ_R0
  ART_sha ART_live_place ART_ff5_slot ART_slot_place ART_allowB ART_live_ff_apart ART_flag_place CSTK HSTK FCSTK FSSTK
  SP0 ART_sp0 LIB_A_of MR_mat MALLJ VPRJ FREEJ FUZZJ ART_vsh_resetJ.
  intros fuel.
  exact (rtarget_run_J RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR
           CF_DRV Prog.bptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.raw_mallocA
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.raw_freeA paddrA MCPY FRN gptr
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win) addr fuel
             rt_ff5 rt_slot5 rt_flag5 rt_allowB cstk hstk fcstk fsstk (FZ_SO fuel)
           (FZ_R0 fuel) ART_sha ART_live_place ART_ff5_slot ART_slot_place ART_allowB ART_live_ff_apart ART_flag_place
           CSTK HSTK FCSTK FSSTK SP0 ART_sp0 LIB_A_of step nexit silent MR MR_mat MALLJ VPRJ FREEJ FUZZJ ART_vsh_resetJ).
Qed.

(** THE ASAN TOP AT J *)
Theorem zlib2_rt_top_131J : forall fuel : nat,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMainJA.rmain_stmtJ step nexit silent MR RT
    at_mainJ at_exitJ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5P.P.Driver_ifaceA.run_gA
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rt_prog_sA cu u2win fuel)).
Proof using All.
  intros fuel sp0 argv envp uid Σ ms VSP CEIL VARGV VENVP FITS HM.
  destruct HM as (usp & ap & HST).
  refine (rmain_walkJ RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argv AF AF_DRV MCPY VARGV OUT_loc ERR_loc XENV_loc
            LIB_loc IO_img XENV_img Prog.bptr paddrA
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.raw_mallocA
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.raw_freeA CF_DRV
            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5P.P.Driver_ifaceA.run_gA
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rt_prog_sA cu u2win fuel))
              step nexit silent MR MR_mat FPRJ READJ OPNJ CLSJ FWRJ MALLJ FREEJ
            (rtarget_run_topJ fuel) Σ usp ap ms _ HST _).
  reflexivity.
Qed.

(** main, then exit: rmain_stmtJ's post (at_exitJ = EXITMJ, at the exit ghost) is exactly the pre of unit-d's exit
    twin at J (DrvContractsJ.exit_implJ, for any post), composed by JM_bind.  The startup before main (       's) and
    the model premises at the top (rider R1) are the endgame's. *)
Hypothesis EXITJ : @exit_implJ step nexit silent MR RT OUT_rep ERR_rep XENV PState ps_so set_so_ps.

Lemma ps_get_setJ : forall (x : PState) so, ps_so (set_so_ps so x) = so.
Proof. intros [? ? ? ?] so; reflexivity. Qed.
Lemma ps_set_setJ : forall (x : PState) so so', set_so_ps so' (set_so_ps so x) = set_so_ps so' x.
Proof. intros [? ? ? ?] so so'; reflexivity. Qed.
Lemma ps_set_getJ : forall (x : PState), set_so_ps (ps_so x) x = x.
Proof. intros [? ? ? ?]; reflexivity. Qed.

Theorem zlib2_rt_mainexit_131J : forall (fuel : nat) (sp0 : word) (argv envp : list (list byte)) (uid : word)
    (Σ : rts RT) (ms : machine_state),
  valid_sp sp0 -> W5P.P.Driver_iface.ceil_ok sp0 -> valid_argv argv -> valid_envp envp -> entry_stack_fits sp0 argv envp ->
  at_mainJ sp0 argv envp uid Σ ms ->
  JM step nexit silent MR RT
    (ubsan_halts.Spec.Monad.mbind (W5P.P.Driver_rt.main_model W5P.P.Driver_rt.io
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.raw_mallocA
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.raw_freeA
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5P.P.Driver_ifaceA.pstageA alloc_init
                 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5P.P.Driver_ifaceA.run_gA
                   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rt_prog_sA cu u2win
                   fuel)) alloc_count (argv_Z argv))
              (fun code => Spec.Driver.exit_model (Spec.Driver.io_S ps_so set_so_ps) code))
    (ps_init (reservedZ asegs)) (fun (_ : Empty_set) _ _ _ => False) Σ ms.
Proof using All.
  intros fuel sp0 argv envp uid Σ ms VSP CEIL VARGV VENVP FITS HM.
  eapply JM_bind; [exact (zlib2_rt_top_131J fuel sp0 argv envp uid Σ ms VSP CEIL VARGV VENVP FITS HM)|].
  intros code s' Σ' ms' HX. unfold at_exitJ, EXITMJ in HX.
  destruct HX as (ra & sp & gp & t0 & t1 & t2 & s0 & s1 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & -> & HC & HSO & OUT & ERR & XE & ART & MI & CO
                  & SSP).
  exact (EXITJ Σ' ra sp gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1 (Z_to_bv 64 code) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 t3 t4 t5 t6 F fc m s' code lo _ ps_get_setJ ps_set_setJ ps_set_getJ eq_refl HC eq_refl HSO OUT ERR XE ART
           MI CO SSP).
Qed.

(** ** r1: R1 piece 3, the composition (          s5;       's).  The whole program from main ([Wm]); its J triple
    from STARTM alone; and MAIN of        's W5A/A/StartupRtAM.startup_rtAM_target_gh (STARTM, GH at the config, the
    config's fds = fds0 and fs), giving [realizes asegs c (T argv fs)].  What the other R1 owners supply is stated
    here as two NAMED hypotheses, at exactly the configs MAIN sees:
    - [R1P]: J's three model premises of [Wm] at the config's model (pieces 1 and 2:               ,        ; and
      piece 4, the junk Picks, inside sinv);
    - [A4E]: the model's continued trace set at that model is the target's T argv fs (A4 with the plain spec);
    - [MR_top] (r4; r3's MR_fds0): MR between the top's model state [mtop mo] and the config's model (W5D/JInstA.MRJ_fds0
      at MRJ with mtop := id; W5D/JInstS.MRS_clear at MRS with mtop := clear_mat). *)
Definition Wm (fuel : nat) (argv : list (list byte)) : ubsan_halts.Spec.Monad.M PState Empty_set :=
  ubsan_halts.Spec.Monad.mbind (W5P.P.Driver_rt.main_model W5P.P.Driver_rt.io
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.raw_mallocA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.raw_freeA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5P.P.Driver_ifaceA.pstageA alloc_init
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5P.P.Driver_ifaceA.run_gA
                (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rt_prog_sA cu u2win fuel))
                alloc_count (argv_Z argv))
           (fun code => Spec.Driver.exit_model (Spec.Driver.io_S ps_so set_so_ps) code).

Theorem mainexitJ_of_startm : forall (fuel : nat) (argv : list (list byte)) (Σ : rts RT) (usp ap : Z) (ms : machine_state),
  valid_argv argv -> STARTM RT OUT_rep ERR_rep XENV LIB argv Σ usp ap ms ->
  JM step nexit silent MR RT (Wm fuel argv) (ps_init (reservedZ asegs)) (fun (_ : Empty_set) _ _ _ => False) Σ ms.
Proof using All.
  intros fuel argv Σ usp ap ms VARGV HST. unfold Wm.
  eapply JM_bind.
  { refine (rmain_walkJ RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argv AF AF_DRV MCPY VARGV OUT_loc ERR_loc XENV_loc
              LIB_loc IO_img XENV_img Prog.bptr paddrA
                OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.raw_mallocA
                OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.raw_freeA CF_DRV
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5P.P.Driver_ifaceA.run_gA
                (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rt_prog_sA cu u2win fuel))
                step nexit silent MR MR_mat FPRJ READJ OPNJ CLSJ FWRJ MALLJ FREEJ
              (rtarget_run_topJ fuel) Σ usp ap ms _ HST _).
    reflexivity. }
  intros code s' Σ' ms' HX. unfold EXITMJ in HX.
  destruct HX as (ra & sp & gp & t0 & t1 & t2 & s0 & s1 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & -> & HC & HSO & OUT & ERR & XE & ART & MI & CO
                  & SSP).
  exact (EXITJ Σ' ra sp gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1 (Z_to_bv 64 code) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 t3 t4 t5 t6 F fc m s' code lo _ ps_get_setJ ps_set_setJ ps_set_getJ eq_refl HC eq_refl HSO OUT ERR XE ART
           MI CO SSP).
Qed.

(** r4 (             ,           s2 route (ii) at MRS): the model state J_full runs from is [mtop (cfg_model c)], with
    MR between it and the config's model.  At MRJ: mtop := id and MR_top := JInstA.MRJ_fds0.  At MRS (W5D/JInstS):
    mtop := clear_mat (the model has touched nothing; only the first-touch ledger is dropped, so its fds, fs, maps
    and alloc_top are the config's) and MR_top := JInstS.MRS_clear.  R1P and A4E are stated at that model. *)
Variable mtop : Model -> Model.
Hypothesis MR_top : forall mo, m_fds mo = fds0 -> MR (mtop mo) mo.
(** r5 (             ,           s3, route (b) for the tid): T is indexed by the tid the hole pinned (lps picks it at
    set_tid, any 0 < t < PID_MAX_ENVELOPE, and only a tree reaching NSetTid reads it).  A4 at (alP, alP) makes the
    plain traces independent of the VM at a FIXED tid, so [T argv fs t] is the plain main program's trace set at any
    plain main-entry state with tid t; the start-up composes the holes into the union over t, the run's set. *)
(** r6 (             ,           s2 /        s2): T is keyed by the PROCESS INPUT and the tid, [T inp t]: A4's OBS
    includes m_io and m_lim, which init_model takes from inp.  [FR c inp] is the hole's frame (       's
    startup_rtAH_target_fr premise, mstrip (cfg_model c) = mstrip (mo0 .. en inp), and the input's argv / fs are the
    run's), kept abstract here so the top fixes it from        's (b) statement; A4E's discharge reads it through
    W5D/A5PartnerA.hole_partner_strip. *)
Variable T : ProcInput -> word -> TSet.
Variable FR : config -> ProcInput -> Prop.
(** r2 (          s2;                       s2): R1P binds the FUEL to the input (the model's harness loop is munr at
    an exhausted fuel, so "every fuel" is false): for every input, SOME fuel has the three premises; fuel is a model
    artefact the binary does not have, and every J triple here holds at every fuel, so the top loses nothing.  The
    fuel bound's satisfiability for every input is exactly this existential.  R1P and A4E also take the HA bound at
    main's model (alloc_top <= alloc_ceiling,               's (iii); its source is the start-up's: unit-d's
    heap_entry / kl_top, rider R6).  The reference-run fact (the harness checks never fail) is NOT a premise here:
    it is DISCHARGED inside R1P's proof from the plain model's no-Unr through A4 (              's
    asan_whole_unr_free;           s2). *)
(*        (             ,           s3): R1P binds the INPUT and the tid as A4E does (main's argv is
   [in_argv inp], plus the hole's frame [FR c inp] and its tid): the plain partner R1P's discharge (W5D/R1PInstA)
   builds is unit-d's plain start at (inp, t), which a bare argv does not fix.  A WEAKER slot: main_realizesJ has
   inp, t and FR in hand where it uses R1P. *)
Hypothesis R1P : forall (inp : ProcInput) (fs : Fs) (Σ : rts RT) (usp ap : Z) (ms : machine_state)
    (c : config),
  valid_argv (in_argv inp) -> STARTM RT OUT_rep ERR_rep XENV LIB (in_argv inp) Σ usp ap ms -> GH RT Σ ms c ->
  m_fds (cfg_model c) = fds0 -> m_fs (cfg_model c) = fs -> alloc_top (m_vmmaps (cfg_model c)) <= alloc_ceiling ->
  forall (t : word), FR c inp -> m_tid (cfg_model c) = Some t ->
  exists fuel : nat,
    unr_free step (Wm fuel (in_argv inp) (ps_init (reservedZ asegs))) (mtop (cfg_model c))
    /\ prog_free step nexit silent (Wm fuel (in_argv inp) (ps_init (reservedZ asegs))) (mtop (cfg_model c))
    /\ sinv step nexit silent (Wm fuel (in_argv inp) (ps_init (reservedZ asegs))) (mtop (cfg_model c))
         (kexc (fun (_ : Empty_set) (_ : PState) _ => t_nil)).
(** r8 (             ,           s1, unit-d's PLAIN finding (a)): A4E and main_realizesJ bind the INPUT first and read
    main's argv as [in_argv inp]; a separate argv made T inp t depend on an argv the input does not fix (the usage
    line prints argv[0]), so no T could meet A4E.  R1P keeps its argv (it is used at in_argv inp). *)
Hypothesis A4E : forall (fuel : nat) (inp : ProcInput) (fs : Fs) (Σ : rts RT) (usp ap : Z) (ms : machine_state)
    (c : config),
  valid_argv (in_argv inp) -> STARTM RT OUT_rep ERR_rep XENV LIB (in_argv inp) Σ usp ap ms -> GH RT Σ ms c ->
  m_fds (cfg_model c) = fds0 -> m_fs (cfg_model c) = fs -> alloc_top (m_vmmaps (cfg_model c)) <= alloc_ceiling ->
  forall (t : word), FR c inp -> m_tid (cfg_model c) = Some t ->
  unr_free step (Wm fuel (in_argv inp) (ps_init (reservedZ asegs))) (mtop (cfg_model c)) ->
  t_eq (tsem step nexit (Wm fuel (in_argv inp) (ps_init (reservedZ asegs))) (mtop (cfg_model c))
          (kexc (fun (_ : Empty_set) (_ : PState) _ => t_nil)))
       (T inp t).

(** MAIN of        's startup_rtAM_target_gh (plus the HA bound at main's model, which its MAIN must then carry) *)
Theorem main_realizesJ : forall (inp : ProcInput) (fs : Fs) (Σ : rts RT) (usp ap : Z)
    (ms : machine_state) (c : config),
  valid_argv (in_argv inp) -> STARTM RT OUT_rep ERR_rep XENV LIB (in_argv inp) Σ usp ap ms -> GH RT Σ ms c ->
  m_fds (cfg_model c) = fds0 -> m_fs (cfg_model c) = fs -> alloc_top (m_vmmaps (cfg_model c)) <= alloc_ceiling ->
  forall (t : word), FR c inp -> m_tid (cfg_model c) = Some t ->
  realizes asegs c (T inp t).
Proof using All.
  intros inp fs Σ usp ap ms c VARGV HST HG HFD HFS HTOP t HFR HTID.
  destruct (R1P inp fs Σ usp ap ms c VARGV HST HG HFD HFS HTOP t HFR HTID) as (fuel & Hu & Hp & Hs).
  assert (HJ : J asegs step nexit silent MR (Wm fuel (in_argv inp)) (ps_init (reservedZ asegs)) (fun _ _ _ => False) c).
  { eapply J_mono; [exact (mainexitJ_of_startm fuel (in_argv inp) Σ usp ap ms VARGV HST c HG)|].
    intros a s' c' (Σ' & ms' & _ & []). }
  eapply rz_conseq;
    [exact (J_full asegs step nexit silent MR (Wm fuel (in_argv inp)) (ps_init (reservedZ asegs)) c (mtop (cfg_model c))
              HJ (MR_top _ HFD) Hu Hp Hs)|].
  exact (A4E fuel inp fs Σ usp ap ms c VARGV HST HG HFD HFS HTOP t HFR HTID Hu).
Qed.

(**            (   ): MAIN over the run's list.  The premises are main_realizesJ's; the config keeps its machine
    state and model, its ROM becomes the run's. *)
Theorem main_realizes_runJ : forall (inp : ProcInput) (fs : Fs) (Σ : rts RT) (usp ap : Z)
    (ms : machine_state) (c : config) (sp mbase : word),
  valid_argv (in_argv inp) -> STARTM RT OUT_rep ERR_rep XENV LIB (in_argv inp) Σ usp ap ms -> GH RT Σ ms c ->
  m_fds (cfg_model c) = fds0 -> m_fs (cfg_model c) = fs -> alloc_top (m_vmmaps (cfg_model c)) <= alloc_ceiling ->
  forall (t : word), FR c inp -> m_tid (cfg_model c) = Some t ->
  ms_rom (cfg_ms c) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Common.PropExec.seg_rom asegs
    ->
  realizes (run_segments asegs inp sp mbase)
           (RzLiftJ.setrom (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Common.PropExec.seg_rom
             (run_segments asegs inp sp mbase)) c) (T inp t).
Proof using All.
  intros inp fs Σ usp ap ms c sp mbase VARGV HST HG HFD HFS HTOP t HFR HTID HROM.
  exact (RzLiftJ.realizes_run_img asegs inp sp mbase c (T inp t) asegs_nve_rtj HROM
           (main_realizesJ inp fs Σ usp ap ms c VARGV HST HG HFD HFS HTOP t HFR HTID)).
Qed.

(** the same at the run's own config [c'] (its ROM is the run's); the premises are read at the image-ROM config *)
Theorem main_realizes_run_atJ : forall (inp : ProcInput) (fs : Fs) (Σ : rts RT) (usp ap : Z)
    (ms : machine_state) (c' : config) (sp mbase : word),
  ms_rom (cfg_ms c') = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Common.PropExec.seg_rom
    (run_segments asegs inp sp mbase) ->
  let c := RzLiftJ.setrom (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Common.PropExec.seg_rom
    asegs) c' in
  valid_argv (in_argv inp) -> STARTM RT OUT_rep ERR_rep XENV LIB (in_argv inp) Σ usp ap ms -> GH RT Σ ms c ->
  m_fds (cfg_model c) = fds0 -> m_fs (cfg_model c) = fs -> alloc_top (m_vmmaps (cfg_model c)) <= alloc_ceiling ->
  forall (t : word), FR c inp -> m_tid (cfg_model c) = Some t ->
  realizes (run_segments asegs inp sp mbase) c' (T inp t).
Proof using All.
  intros inp fs Σ usp ap ms c' sp mbase HR c VARGV HST HG HFD HFS HTOP t HFR HTID.
  apply (RzLiftJ.realizes_run_at asegs inp sp mbase c' (T inp t) asegs_nve_rtj HR).
  exact (main_realizesJ inp fs Σ usp ap ms c VARGV HST HG HFD HFS HTOP t HFR HTID).
Qed.

End TopJ.
