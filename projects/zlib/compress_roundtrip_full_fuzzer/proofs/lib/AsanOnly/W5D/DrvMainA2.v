(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.DrvMainA2 — DRAFT r0 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)

    The ASan main walk, part 2: the error tail and the read loop.
    - [diag_exitA]: the driver's error tail at        : fprintf(stderr, fmt, arg) by FPR, then exit(2) from main's
      frame (W5D/A/D_open's failed_walk2): the open failure, the read error and the too-big input all end here.
    - the read loop's machine states (the carried D_loopdefs' RL / RMEM / RDONE, at a symbolic fd, without the CPS
      fd table): [at_rdentry] (read's entry), [at_copied] (memcpy's return), [at_closing] (close's entry), with the
      loop invariant [LOOPINV] (DCTX, LOOPS, the buffer's bytes). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.MonadX.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_usage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_open.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_loopdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_cost.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvMainA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvMainWalkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.DiagIoIfaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, g_read_stage in *; lia.

Section MainA2.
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
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.

Notation EXITMA := (EXITM RT OUT_rep ERR_rep XENV).

(** the driver's error tail: fprintf(stderr, fmt, arg) at        , then exit(2) from main's frame *)
Lemma diag_exitA : forall {X : Type} (Σ : rts RT) (d :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.diag_msg) (usp lo : Z)
    (gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (s : PState) (K : ubsan_halts.Spec.Monad.M PState X) (Q : X -> PState ->
      machine_state -> Prop),
  diag_argsA RT Σ d m (Z_to_bv 64 (usp - 80)) lo a1 a2 ->
  ART RT Σ m -> mem_inv asegs m -> CLXN OUT_rep ERR_rep LIB XENV stdout_init m ->
  stk asegs m lo (usp - 80) -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo + RT_STACK <= usp - 80 -> SEGTOP_A <= lo ->
  usp mod 16 = 0 -> usp <= USTACK_TOP -> rt_vsh RT Σ = [] ->
  ps_so s = stdout_init ->
  (forall (s' : PState) (ms' : machine_state), ps_so s' = stdout_init -> EXITMA 2 s' ms' -> ubsan_halts.Spec.Monad.implM
    asegs K s' Q ms') ->
  ubsan_halts.Spec.Monad.implM asegs (ubsan_halts.Spec.Monad.mbind
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.s_diag d) (fun _ => K)) s Q
    (entry_st (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x264)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
       (Z_to_bv 64 STDERR_FILE) a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fprintf m).
Proof using AF AF_DRV FPR OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros X Σ d usp lo gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s K Q
    DA ART0 MI0 CLX0 ST0 LO1 LO2 LOS U16 UT VS HS KONT.
  pose proof CLX0 as (OUT0 & ERR0 & XE0 & _ & (g0 & SG0) & _). pose proof (drv_ssp m g0 (AF_DRV Σ m ART0) SG0) as SSP0.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  eapply ubsan_halts.Spec.Monad.implM_bind.
  { apply (FPR Σ d (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x264)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
             (Z_to_bv 64 STDERR_FILE) a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s lo
             eq_refl DA ERR0 SSP0 ART0 ltac:(rewrite EU, (rt_ceil_nil RT Σ VS); ul) MI0
             ltac:(unfold call_ok; rewrite EU; split; [exact ST0| ul])). }
  intros u s' ms2 (v & m2 & RS & (ART2 & MI2 & WM2 & ST2) & PRES2 & ERR2 & OUTP2 & SEQ). subst s'.
  destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
  rewrite EU in ST2, PRES2.
  rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0x264)%Z)) by lia.
  pose proof (OUTP2 stdout_init OUT0) as OUT2.
  assert (XE2 : XENV m2).
  { apply (XENV_loc m m2 XE0). intros a Ha. apply PRES2; [right; left; exact (proj1 (XENV_img _ Ha))|].
    exact (proj1 (proj2 (proj2 (XENV_img _ Ha)))). }
  pose proof (failed_walk2 usp gp s1 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 v t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                F' fc' m2 MI2) as W.
  eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms3 <-.
  apply (KONT s); [exact HS|].
  exists Σ, (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x290)%Z)), (Z_to_bv 64 (usp - 80)), gp, t0', t1', t2', (Z_to_bv 64 2), s1, a1', a2', a3', a4', a5', a6', a7'.
  exists p1, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3', t4', t5', t6', F', fc', m2, lo.
  split; [reflexivity|]. split; [lia|]. split; [left; exact HS|]. rewrite HS.
  split; [exact OUT2|]. split; [exact ERR2|]. split; [exact XE2|]. split; [exact ART2|]. split; [exact MI2|].
  split; [unfold call_ok; rewrite EU; split; [exact ST2| ul]|].
  eapply (io_ssp_pres_fp IO_FP _ _ _ m m2); [| exact SSP0| exact (AF_DRV _ _ ART2)| exact PRES2].
  intros x Hx. apply outside_of_not_in_ranges'. intros Hin. apply (proj1 (proj2 (IO_img x Hin))). unfold drv_cell. right; left; exact Hx.
Qed.

End MainA2.
