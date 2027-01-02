(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.DrvMainJ1 — main's exit state and the usage path at J (      ,           ; R1 option 2).  NEW.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    W5D/DrvMainA1 stays as it is (0819dece;        's bridge fold reads its STARTM).  Here:
    - [EXITMJ code s Σ ms]: DrvMainA1.EXITM's body at the runtime ghost [Σ] (EXITM is "exists Σ, ..."); it is
      rmain_stmtJ's exit at A5 (at_exitJ), and exactly the pre of DrvContractsJ.exit_implJ at that ghost;
    - [main_usageJ]: DrvMainA1.main_usageA at the walk-level judgment JM, FPR its DrvContractsJ form. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_usage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_open.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_loopdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvMainA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvMainWalkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Section MainJ1.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis VARGV : valid_argv argvb.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
(** the J instance *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis FPRJ : @fprintf_diag_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP PState.
Local Notation JMs := (JM step nexit silent MR RT (St := PState)).

(** DrvMainA1.EXITM's body at the ghost [Σ] *)
Definition EXITMJ (code : Z) (s : PState) (Σ : rts RT) (ms : machine_state) : Prop :=
  exists (ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (lo : Z),
    ms = entry_st ra sp gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1 (Z_to_bv 64 code) a1 a2 a3 a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_exit m
    /\ 0 <= code < 256
    /\ (ps_so s = stdout_init \/ exists k, (k < 500)%nat /\ ps_so s = so_lines k)
    /\ OUT_rep (ps_so s) m /\ ERR_rep m /\ XENV m /\ ART RT Σ m /\ mem_inv asegs m /\ call_ok RT Σ m sp lo /\ io_ssp m.

(** EXITMJ forgets to EXITM *)
Lemma EXITM_of_EXITMJ : forall code s Σ ms, EXITMJ code s Σ ms -> EXITM RT OUT_rep ERR_rep XENV code s ms.
Proof.
  intros code s Σ ms (ra & sp & gp & t0 & t1 & t2 & s0 & s1 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                      & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & H).
  exists Σ, ra, sp, gp, t0, t1, t2, s0, s1, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11.
  exists t3, t4, t5, t6, F, fc, m, lo. exact H.
Qed.

(** DrvMainA1.main_usageA at J *)
Lemma main_usageJ : forall (Σ : rts RT) (usp ap : Z) (ms : machine_state) (s : PState),
  STARTM RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap ms -> Z.of_nat (length argvb) <> 2 -> ps_so s = stdout_init ->
  JMs (ubsan_halts.Spec.Monad.mbind
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.s_diag
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DUsage (nth 0 (argv_Z argvb) [])))
    (fun _ => ubsan_halts.Spec.Monad.mret 2)) s
    (fun code s' Σ' ms' => EXITMJ code s' Σ' ms') Σ ms.
Proof using AF AF_DRV FPRJ MR_mat VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros Σ usp ap ms s HS HL HSO.
  destruct HS as (gp & t0 & t1 & t2 & s0 & s1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & -> & HART & HMI & HCLX & HARGV & HST & HSIG
                  & U16 & UA & ULO).
  pose proof VARGV as (VA1 & VA2 & VA3 & VA4 & VA5).
  destruct HARGV as (ptrs & ARR & Lptrs & STR & SLKS).
  destruct (nth_error argvb 0) as [arg0|] eqn:Ha0; [| apply nth_error_None in Ha0; lia].
  destruct (nth_error ptrs 0) as [p0|] eqn:Hp0; [| apply nth_error_None in Hp0; lia].
  destruct (STR 0%nat arg0 p0 Ha0 Hp0) as (B0 & P0lo & P0hi).
  destruct (SLKS 0%nat arg0 p0 Ha0 Hp0) as (slack0 & SLK0 & SLKM0 & SLKB0).
  pose proof (proj1 (Forall_forall _ _) VA4 arg0 (nth_error_In _ _ Ha0)) as NZ0.
  pose proof (proj1 (Forall_forall _ _) VA3 arg0 (nth_error_In _ _ Ha0)) as LN0. cbv beta in NZ0, LN0.
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R. unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP in *.
  destruct HSIG as (LV & FRS & CR & USP0 & SPW & HV).
  pose proof (AF_DRV Σ m HART) as (SC0 & _).
  pose proof (u64arr_bound asegs m ap ptrs ARR) as ARB.
  set (lo := rt_sp0 RT Σ - 6144000) in *.
  assert (LOE : lo = rt_sp0 RT Σ - 6144000) by reflexivity.
  rewrite (nth0_argv_Z argvb arg0 Ha0).
  pose proof (usage_walk usp ap gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
             (Z.of_nat (length argvb)) ptrs p0 HL ltac:(lia) HST ltac:(unfold SEGTOP_A; lia) ltac:(lia) U16 ltac:(lia)
             ARR Hp0 UA ltac:(lia) SC0 HMI) as W1.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W1|]. clear W1.
  intros ms1 (m1 & -> & MU1 & WM1 & MI1 & FR1 & ST1).
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 80) HART); [unfold STACK_WIN, ASTK; lia| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. unfold USTACK_TOP. lia. }
  assert (AG1 : forall x, x < SEGTOP_A \/ ap <= x -> outside [(usp - 80, usp)] x)
    by (intros x Hx; cbn; unfold SEGTOP_A in *; split; [lia| exact I]).
  assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1).
  { apply (CLX_munch OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img _ m m1 _ HCLX MU1 WM1).
    intros x Hx. apply AG1. left. unfold SEGTOP_A in *. lia. }
  pose proof CLX1 as (OUT1 & ERR1 & XE1 & _).
  assert (B1 : bytes_at asegs m1 (bv_unsigned p0) (arg0 ++ [Z_to_bv 8 0])).
  { apply (bytes_at_agree asegs m m1 _ _ B0). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. apply AG1. right.
    rewrite length_app in Hx. cbn in Hx. lia. }
  assert (EU1 : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; lia).
  eapply JM_bind.
  { apply (FPRJ Σ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DUsage (map
    bv_unsigned arg0)) (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x1b4)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64
    TP_A)
             t0 t1 t2 (Z_to_bv 64 2) s1 (Z_to_bv 64 STDERR_FILE) (Z_to_bv 64 FMT_usage) p0 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 s lo eq_refl).
    - split; [reflexivity|]. exists arg0, slack0. split; [reflexivity|]. split; [exact B1|]. split; [exact NZ0|].
      split; [lia|]. split; [split|].
      + intros _. split.
        * apply (af_acc_stack RT AF Σ m1 _ _ ART1); rewrite ?(rt_ceil_nil RT Σ HV); unfold STACK_WIN, ASTK, USTACK_TOP; lia.
        * right. right. left. unfold STACK_WIN, ASTK, USTACK_TOP. lia.
      + right. rewrite EU1. lia.
      + split; [rewrite EU1; lia|]. split; [| split; assumption].
        apply (bytes_at_agree asegs m m1 _ _ SLK0). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. apply AG1. right. lia.
    - exact ERR1.
    - io_ssp_tac AF_DRV.
    - exact ART1.
    - rewrite EU1, (rt_ceil_nil RT Σ HV). unfold USTACK_TOP. lia.
    - exact MI1.
    - unfold call_ok. rewrite EU1. split; [exact ST1|]. unfold RT_STACK, STACK_WIN, ASTK, USTACK_TOP. lia. }
  intros u s' Σ2 ms2 (-> & v & m2 & RS & (ART2 & MI2 & WM2 & ST2) & PRES2 & ERR2 & OUTP2 & SEQ). subst s'.
  destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
  rewrite EU1 in ST2, PRES2.
  assert (OUTS : forall x, SEGTOP_A <= x -> outside IO_FP x).
  { intros x Hx. apply outside_of_not_in_ranges. intros Hin. pose proof (client_static_range _ (proj1 (IO_img _ Hin))).
    unfold SEGTOP_A in *. lia. }
  destruct FR1 as (junk & FR1).
  assert (FR2 : rw_cells asegs m2 (usp - 80) [CB 8 junk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 (Z_to_bv 64 MAIN_RA)]).
  { apply (rw_cells_agree asegs m1 m2 _ _ FR1); [| exact WM2]. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES2).
    intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP; lia| apply OUTS; unfold SEGTOP_A; lia]. }
  pose proof (OUTP2 stdout_init OUT1) as OUT2.
  assert (CLX2 : CLX OUT_rep ERR_rep XENV LIB stdout_init m2)
    by exact (CLX_io OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                _ _ m1 m2 _ _ _ CLX1 PRES2 WM2 OUT2 ERR2).
  pose proof CLX2 as (_ & _ & XE2 & _).
  pose proof (usage_ret_walk usp gp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                F' fc' m2 lo s0 s1 s2 s3 s4 s5 s6 s7 junk ST2 ltac:(unfold SEGTOP_A; lia) ltac:(lia) U16 ltac:(lia) FR2 MI2) as W2.
  rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0x1b4)%Z)) by lia.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W2|]. intros ms3 (-> & ST3).
  apply JM_ret.
  exists (Z_to_bv 64 (symaddr Symbols.Asan.s___copy_tls)), (Z_to_bv 64 usp), gp, t0', t1', t2', s0, s1, a1', a2', a3', a4', a5', a6', a7'.
  exists s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3', t4', t5', t6', F', fc', m2, lo.
  split; [reflexivity|]. split; [lia|]. split; [left; exact HSO|]. rewrite HSO.
  split; [exact OUT2|]. split; [exact ERR2|]. split; [exact XE2|]. split; [exact ART2|]. split; [exact MI2|].
  split; [unfold call_ok; rewrite unsigned_lit by lia; split; [exact ST3|]; unfold RT_STACK, STACK_WIN, ASTK, USTACK_TOP; lia|].
  eapply (io_ssp_pres_fp IO_FP _ _ _ m1 m2); [| io_ssp_tac AF_DRV| exact (AF_DRV _ _ ART2)| exact PRES2].
  intros x Hx. apply outside_of_not_in_ranges'. intros Hin. apply (proj1 (proj2 (IO_img x Hin))). unfold drv_cell. right; left; exact Hx.
Qed.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, RT_STACK, g_read_stage in *; lia.

(** DrvMainA2.diag_exitA at J: the driver's error tail, fprintf then exit(2), the ghost unchanged *)
Lemma diag_exitJ : forall {X : Type} (Σ : rts RT) (d :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.diag_msg) (usp lo : Z)
    (gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (s : PState) (K : ubsan_halts.Spec.Monad.M PState X)
    (Q : X -> PState -> rts RT -> machine_state -> Prop),
  diag_argsA RT Σ d m (Z_to_bv 64 (usp - 80)) lo a1 a2 ->
  ART RT Σ m -> mem_inv asegs m -> CLXN OUT_rep ERR_rep LIB XENV stdout_init m ->
  stk asegs m lo (usp - 80) -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo + RT_STACK <= usp - 80 -> SEGTOP_A <= lo ->
  usp mod 16 = 0 -> usp <= USTACK_TOP -> rt_vsh RT Σ = [] ->
  ps_so s = stdout_init ->
  (forall (s' : PState) (ms' : machine_state), ps_so s' = stdout_init -> EXITMJ 2 s' Σ ms' -> JMs K s' Q Σ ms') ->
  JMs (ubsan_halts.Spec.Monad.mbind
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.s_diag d) (fun _ => K)) s Q Σ
    (entry_st (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x264)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
       (Z_to_bv 64 STDERR_FILE) a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fprintf m).
Proof using AF AF_DRV FPRJ MR_mat OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros X Σ d usp lo gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s K Q
    DA ART0 MI0 CLX0 ST0 LO1 LO2 LOS U16 UT VS HS KONT.
  pose proof CLX0 as (OUT0 & ERR0 & XE0 & _ & (g0 & SG0) & _). pose proof (drv_ssp m g0 (AF_DRV Σ m ART0) SG0) as SSP0.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  eapply JM_bind.
  { apply (FPRJ Σ d (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x264)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
             (Z_to_bv 64 STDERR_FILE) a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s lo
             eq_refl DA ERR0 SSP0 ART0 ltac:(rewrite EU, (rt_ceil_nil RT Σ VS); ul) MI0
             ltac:(unfold call_ok; rewrite EU; split; [exact ST0| ul])). }
  intros u s' Σ2 ms2 (-> & v & m2 & RS & (ART2 & MI2 & WM2 & ST2) & PRES2 & ERR2 & OUTP2 & SEQ). subst s'.
  destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
  rewrite EU in ST2, PRES2.
  rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0x264)%Z)) by lia.
  pose proof (OUTP2 stdout_init OUT0) as OUT2.
  assert (XE2 : XENV m2).
  { apply (XENV_loc m m2 XE0). intros a Ha. apply PRES2; [right; left; exact (proj1 (XENV_img _ Ha))|].
    exact (proj1 (proj2 (proj2 (XENV_img _ Ha)))). }
  pose proof (failed_walk2 usp gp s1 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 v t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                F' fc' m2 MI2) as W.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms3 <-.
  apply (KONT s); [exact HS|].
  exists (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x290)%Z)), (Z_to_bv 64 (usp - 80)), gp, t0', t1', t2', (Z_to_bv 64 2), s1, a1', a2', a3', a4', a5', a6', a7'.
  exists p1, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3', t4', t5', t6', F', fc', m2, lo.
  split; [reflexivity|]. split; [lia|]. split; [left; exact HS|]. rewrite HS.
  split; [exact OUT2|]. split; [exact ERR2|]. split; [exact XE2|]. split; [exact ART2|]. split; [exact MI2|].
  split; [unfold call_ok; rewrite EU; split; [exact ST2| ul]|].
  eapply (io_ssp_pres_fp IO_FP _ _ _ m m2); [| exact SSP0| exact (AF_DRV _ _ ART2)| exact PRES2].
  intros x Hx. apply outside_of_not_in_ranges'. intros Hin. apply (proj1 (proj2 (IO_img x Hin))). unfold drv_cell. right; left; exact Hx.
Qed.

End MainJ1.
