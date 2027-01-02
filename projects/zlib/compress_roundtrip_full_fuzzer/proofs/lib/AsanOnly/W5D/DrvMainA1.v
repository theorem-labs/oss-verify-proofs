(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.DrvMainA1 — DRAFT r0 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)

    The ASan main walk (rmain_stmtA's driver part), part 1: main's entry and exit states and the usage path.
    - [STARTM]: main's entry at the ASan image, the machine part of W5A's START (D_defs): A's runtime with no block,
      stdout untouched, argv in memory, the stack window.  A5 gives it from at_mainA (       's handoff).
    - [EXITM]: the call of exit(code) at e_exit after main returns to __libc_start_main, with exactly the premises
      exit_implA (DrvContractsA r4) reads; rmain_stmtA's at_exitA is EXITM (A5).
    - [main_usageA]: argc <> 2: fprintf(stderr, usage, argv[0]) by FPR, then main returns 2 into exit.  The walks are
      the carried W5D/A/D_usage's (usage_walk, usage_ret_walk); the composition is usage_cpsE's, in implM. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_usage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Section MainA1.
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
Hypothesis FPR : @fprintf_diag_implA RT OUT_rep ERR_rep IO_FP PState.
Hypothesis VARGV : valid_argv argvb.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.

(** main's entry (the machine part of W5A's START) *)
Definition STARTM (Σ : rts RT) (usp ap : Z) (ms : machine_state) : Prop :=
  exists (gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem),
    ms = entry_st (Z_to_bv 64 MAIN_RA) (Z_to_bv 64 usp) gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1
           (Z_to_bv 64 (Z.of_nat (length argvb))) (Z_to_bv 64 ap) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc a_main m
    /\ ART RT Σ m /\ mem_inv asegs m /\ CLX OUT_rep ERR_rep XENV LIB stdout_init m /\ argv_rep argvb m ap
    /\ stk asegs m (rt_sp0 RT Σ - ASTK) usp /\ sigma0_ok RT Σ usp
    /\ usp mod 16 = 0 /\ usp < ap /\ rt_sp0 RT Σ - ASTK + 0x100000 <= usp.

(** exit(code) at e_exit with exit_implA's premises *)
Definition EXITM (code : Z) (s : PState) (ms : machine_state) : Prop :=
  exists (Σ : rts RT) (ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (lo : Z),
    ms = entry_st ra sp gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1 (Z_to_bv 64 code) a1 a2 a3 a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_exit m
    /\ 0 <= code < 256
    /\ (ps_so s = stdout_init \/ exists k, (k < 500)%nat /\ ps_so s = so_lines k)
    /\ OUT_rep (ps_so s) m /\ ERR_rep m /\ XENV m /\ ART RT Σ m /\ mem_inv asegs m /\ call_ok RT Σ m sp lo /\ io_ssp m.

Lemma usage_diag : forall argv0,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.s_diag (St := PState)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DUsage argv0) = stderr_fprintf
  (pieces_usage argv0).
Proof. reflexivity. Qed.

(** argc <> 2: the usage message, then main returns 2 into exit *)
Lemma main_usageA : forall (Σ : rts RT) (usp ap : Z) (ms : machine_state) (s : PState),
  STARTM Σ usp ap ms -> Z.of_nat (length argvb) <> 2 -> ps_so s = stdout_init ->
  ubsan_halts.Spec.Monad.implM asegs (ubsan_halts.Spec.Monad.mbind
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.s_diag
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DUsage (nth 0 (argv_Z argvb) [])))
    (fun _ => ubsan_halts.Spec.Monad.mret 2)) s
    (fun code s' ms' => EXITM code s' ms') ms.
Proof using AF AF_DRV FPR VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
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
  eapply ubsan_halts.Spec.Monad.implM_evt; [exact W1|]. clear W1.
  intros ms1 (m1 & -> & MU1 & WM1 & MI1 & FR1 & ST1).
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 80) HART); [unfold STACK_WIN; lia| |exact WM1].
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
  eapply ubsan_halts.Spec.Monad.implM_bind.
  { apply (FPR Σ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DUsage (map
    bv_unsigned arg0)) (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x1b4)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64
    TP_A)
             t0 t1 t2 (Z_to_bv 64 2) s1 (Z_to_bv 64 STDERR_FILE) (Z_to_bv 64 FMT_usage) p0 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 s lo eq_refl).
    - split; [reflexivity|]. exists arg0, slack0. split; [reflexivity|]. split; [exact B1|]. split; [exact NZ0|].
      split; [lia|]. split; [split|].
      + intros _. split.
        * apply (af_acc_stack RT AF Σ m1 _ _ ART1); rewrite ?(rt_ceil_nil RT Σ HV); unfold STACK_WIN, USTACK_TOP; lia.
        * right. right. left. unfold STACK_WIN, USTACK_TOP. lia.
      + right. rewrite EU1. lia.
      + split; [rewrite EU1; lia|]. split; [| split; assumption].
        apply (bytes_at_agree asegs m m1 _ _ SLK0). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. apply AG1. right. lia.
    - exact ERR1.
    - io_ssp_tac AF_DRV.
    - exact ART1.
    - rewrite EU1, (rt_ceil_nil RT Σ HV). unfold USTACK_TOP. lia.
    - exact MI1.
    - unfold call_ok. rewrite EU1. split; [exact ST1|]. unfold RT_STACK, STACK_WIN, USTACK_TOP. lia. }
  intros u s' ms2 (v & m2 & RS & (ART2 & MI2 & WM2 & ST2) & PRES2 & ERR2 & OUTP2 & SEQ). subst s'.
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
  apply ubsan_halts.Spec.Monad.implM_ret. eapply evt_mono; [exact W2|]. intros ms3 (-> & ST3).
  exists Σ, (Z_to_bv 64 (symaddr Symbols.Asan.s___copy_tls)), (Z_to_bv 64 usp), gp, t0', t1', t2', s0, s1, a1', a2', a3', a4', a5', a6', a7'.
  exists s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3', t4', t5', t6', F', fc', m2, lo.
  split; [reflexivity|]. split; [lia|]. split; [left; exact HSO|]. rewrite HSO.
  split; [exact OUT2|]. split; [exact ERR2|]. split; [exact XE2|]. split; [exact ART2|]. split; [exact MI2|].
  split; [unfold call_ok; rewrite unsigned_lit by lia; split; [exact ST3|]; unfold RT_STACK, STACK_WIN, USTACK_TOP; lia|].
  eapply (io_ssp_pres_fp IO_FP _ _ _ m1 m2); [| io_ssp_tac AF_DRV| exact (AF_DRV _ _ ART2)| exact PRES2].
  intros x Hx. apply outside_of_not_in_ranges'. intros Hin. apply (proj1 (proj2 (IO_img x Hin))). unfold drv_cell. right; left; exact Hx.
Qed.

End MainA1.
