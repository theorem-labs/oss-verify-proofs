(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/DrvTRunA2.v from W5D/DrvTRunA2.v, stage md5                                  *)
(** * W5E.DrvTRunA2 — DRAFT r0 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             

    target_run's implM walk, part 2: the pieces of the loop that need no harness call (           "       is not
    blocked: the prologue, the tail and the first call's envX need neither gap").
    - [tr_emitA]: from the fuzz call's return (RET_FUZZ, a0 = 0, the driver statics SUSPENDED: IN_CB = 1) through the
      emit of "0\n" (W5A's tr_fuzz_ret_walk, VPR = DrvContractsA.vprintf_emit0_implA, tr_emit_ret_walk) to the loop
      head with k - 1 calls left, or to the free of the copy when k = 1; the model's stdout moves to emit0_next so
      (DrvVprLeafA.vpr_leaf at VPR's leaves).  The model step is plain's out_stdout of "0\n".
    - [tr_tailA]: from the free's entry through free(copy) (FREE = free_implA) or free(NULL) (FRN = free_null_evtA)
      and target_run's return (tr_free_ret_walk) to DrvTRunA r1's post, at the model's [lib_free_opt o ;; ret 0].
    - the states: [at_fret] (after the harness), [at_loopS] (the loop head, any stdout, any s3), [at_free].
    The harness crossing (DrvFuzzA's fuzz_call_drv into [at_fret]) and the loop come after r11 (G2 / G5). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Lib.ITreeLeaf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.A.D_trpro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.A.D_trwalk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.A.D_trdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.DrvContractsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.DrvTRunA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.DrvTRunA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.DrvVprLeafA.
(* r1 (R1 option 2): the judgment at J, its kit, the J-form contracts and target_run's J statement *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.DrvContractsJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.DrvTRunJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, LOFIT, RT_STACK, g_read_stage, TR_EMPTY in *; lia.

Lemma In_live_remove' : forall q n p (l : list (Z * Z)), In (q, n) l -> q <> p -> In (q, n) (live_remove p l).
Proof.
  intros q n p l H NE. induction l as [|e l IH]; [destruct H|].
  destruct (Z.eq_dec (fst e) p) as [E|E].
  - destruct H as [H|H]; [subst e; cbn in E; congruence|].
    unfold live_remove in *. cbn. rewrite (proj2 (Z.eqb_eq _ _) E). cbn.
    destruct (stdpp.base.decide False) as [N|_]; [destruct N|]. exact (IH H).
  - unfold live_remove in *. cbn. rewrite (proj2 (Z.eqb_neq _ _) E). cbn.
    destruct (stdpp.base.decide True) as [_|N]; [| exfalso; apply N; exact I].
    destruct H as [H|H]; [left; exact H| right; exact (IH H)].
Qed.

Lemma wkeep_of_agree : forall P m m', agree_on P m m' -> wkeep P m m'.
Proof. intros P m m' AG a Ha Hw. rewrite (wview_agree asegs m m' a (AG a Ha)). exact Hw. Qed.

Section Tr2A.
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

(** the callees: VPR, and road (A)'s driver free (FREE) / free(NULL) (FRN) *)
Variable ptrD : Type.
Variable rfree : ptrD -> ubsan_halts.Spec.Monad.M PState unit.
Variable paddr : ptrD -> Z.
Hypothesis VPR : vprintf_emit0_implA RT OUT_rep ERR_rep IO_FP ps_so set_so_ps.
Hypothesis FREE : free_implA RT ps_so rfree paddr.
Hypothesis FRN : free_null_evtA RT.

(** ** 1. CLXN's transfers *)
Lemma IO_outside_hi' : forall x, SEGTOP_A <= x -> outside IO_FP x.
Proof using IO_img.
  intros x Hx. apply outside_of_not_in_ranges'. intros Hin. pose proof (client_static_range _ (proj1 (IO_img _ Hin))). lia.
Qed.

Lemma IO_outside_static' : forall x, ~ (0x10000 <= x < SEGTOP_A) -> outside IO_FP x.
Proof using IO_img.
  intros x Hx. apply outside_of_not_in_ranges'. intros Hin. exact (Hx (client_static_range _ (proj1 (IO_img x Hin)))).
Qed.

Lemma CLXN_FP_static : forall x, CLXN_FP IO_FP x -> client_static x.
Proof using IO_img.
  intros x [Hx|[Hx|[Hx|[Hx|Hx]]]].
  - exact (proj1 (IO_img _ Hx)).
  - exact (proj1 (LIB_img _ Hx)).
  - apply drv_cell_static. right; left. exact Hx.
  - apply drv_cell_static. right; right; left. exact Hx.
  - apply drv_cell_static. right; right; right. exact Hx.
Qed.

(** CLXN at new stdio bytes: the bytes outside IO_FP kept, OUT / ERR given at the new memory *)
Lemma CLXN_keep_io : forall (XE XE' : mem -> Prop) so so' m m',
  CLXN OUT_rep ERR_rep LIB XE so m ->
  agree_on (fun x => CLXN_FP IO_FP x /\ outside IO_FP x) m m' ->
  OUT_rep so' m' -> ERR_rep m' -> XE' m' -> CLXN OUT_rep ERR_rep LIB XE' so' m'.
Proof using LIB_loc IO_img.
  intros XE XE' so so' m m' (H1 & H2 & H3 & H4 & (g & SG) & RS & (l & LT)) AG O' E' X'.
  assert (DO : forall x, drv_cell x -> outside IO_FP x).
  { intros x Hx. apply outside_of_not_in_ranges'. intros Hin. exact (proj1 (proj2 (IO_img _ Hin)) Hx). }
  split; [exact O'|]. split; [exact E'|]. split; [exact X'|].
  split; [apply (LIB_loc m m' H4); intros a Ha; apply AG; split; [right; left; exact Ha|];
          apply outside_of_not_in_ranges'; intros Hin; exact (not_in_ranges_of_outside _ _ (proj2 (proj2 (IO_img _ Hin))) Ha)|].
  split; [exists g; apply (ro_cells_agree asegs m m' _ _ SG); intros a Ha; apply AG; cbn [cells_size csize] in Ha;
          split; [right; right; left; lia| apply DO; unfold drv_cell; right; left; lia]|].
  split; [apply (stk_agree_nw asegs m m' _ _ RS); intros a Ha; apply AG;
          split; [right; right; right; left; exact Ha| apply DO; unfold drv_cell; right; right; left; exact Ha]|].
  exists l. apply (rw_cells_agree_nw asegs m m' _ _ LT). intros a Ha. apply AG. cbn [cells_size csize] in Ha.
  split; [right; right; right; right; lia| apply DO; unfold drv_cell; right; right; right; lia].
Qed.

(** the resume after the harness: IN_CB back to 0 restores XENV from the suspended XSUSP *)
Lemma CLXN_resume : forall so m m', CLXN OUT_rep ERR_rep LIB (XSUSP XENV XENV_FP) so m -> agree_ximg m m' ->
  rw_cells asegs m' IN_CB [C1 (Z_to_bv 8 0)] -> CLXN OUT_rep ERR_rep LIB XENV so m'.
Proof using OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR.
  intros so m m' H AG IC. pose proof XTR as (_ & _ & _ & INFP).
  assert (AGF : agree_on (CLXN_FP IO_FP) m m').
  { intros a Ha. apply AG. split; [exact (client_static_range _ (CLXN_FP_static _ Ha))|].
    intros E. rewrite E in Ha. destruct Ha as [Hx|[Hx|[Hx|[Hx|Hx]]]].
    - exact (not_in_ranges_of_outside _ _ (proj1 (proj2 (proj2 (XENV_img _ INFP)))) Hx).
    - exact (not_in_ranges_of_outside _ _ (proj2 (proj2 (proj2 (XENV_img _ INFP)))) Hx).
    - apply (proj1 (proj2 (XENV_img _ INFP))). right; left. exact Hx.
    - apply (proj1 (proj2 (XENV_img _ INFP))). right; right; left. exact Hx.
    - apply (proj1 (proj2 (XENV_img _ INFP))). right; right; right. exact Hx. }
  apply (CLXN_keep OUT_rep ERR_rep IO_FP LIB OUT_loc ERR_loc LIB_loc _ XENV so m m' H AGF (wkeep_of_agree _ _ _ AGF)).
  apply (XENV_of_XSUSP XENV XENV_FP XTR m m' (proj1 (proj2 (proj2 H)))); [| exact IC].
  intros a (Ha & Hn). apply AG. split; [exact (client_static_range _ (proj1 (XENV_img _ Ha)))| exact Hn].
Qed.

(** a callee that keeps every client byte (free, free(NULL)) keeps CLXN *)
Lemma CLXN_pres_nw : forall so m m' live frames sp, CLXN OUT_rep ERR_rep LIB XENV so m -> rt_pres live frames sp m m' ->
  CLXN OUT_rep ERR_rep LIB XENV so m'.
Proof using OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros so m m' live frames sp H PR.
  assert (AGF : agree_on (CLXN_FP IO_FP) m m').
  { apply (agree_of_pres _ _ _ _ _ _ PR). intros x Hx. right; left. exact (CLXN_FP_static _ Hx). }
  apply (CLXN_keep OUT_rep ERR_rep IO_FP LIB OUT_loc ERR_loc LIB_loc XENV XENV so m m' H AGF (wkeep_of_agree _ _ _ AGF)).
  apply (XENV_loc m m' (proj1 (proj2 (proj2 H)))). intros a Ha. apply PR. right; left. exact (proj1 (XENV_img _ Ha)).
Qed.

(** TCTXL moves to a memory that agrees above target_run's sp - 80 and on the payload, at the same runtime state *)
Lemma TCTXL_agree_nw : forall (XE XE' : mem -> Prop) (Σ : rts RT) so so' usp buf cap plen d owned lo payload
    c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m',
  TCTXL RT OUT_rep ERR_rep LIB XE Σ so usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  ART RT Σ m' -> mem_inv asegs m' -> CLXN OUT_rep ERR_rep LIB XE' so' m' -> stk asegs m' lo (usp - 160) ->
  agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m' -> agree_on (fun x => d <= x < d + plen) m m' ->
  TCTXL RT OUT_rep ERR_rep LIB XE' Σ so' usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m'.
Proof.
  intros XE XE' Σ so so' usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m'
    (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & R1 & R2 & R3 & R4 & B16 & UT & INC & ND & FRS & VS & PL & PB & BP & P0 & P1 & CAP)
    ART1 MI1 CLX1 ST1 AG AGD.
  split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
  split; [apply (main_frame_agree_nw m m' usp _ _ _ _ _ _ _ _ FR0); eapply agree_sub; [exact AG|]; intros x Hx; cbv beta in *; lia|].
  split; [apply (tr_frame_agree_nw m m' _ _ _ _ _ _ _ _ _ _ TF0); eapply agree_sub; [exact AG|]; intros x Hx; cbv beta in *; lia|].
  split; [exact ST1|]. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
  split; [exact B16|]. split; [exact UT|]. split; [exact INC|]. split; [exact ND|]. split; [exact FRS|]. split; [exact VS|].
  split; [exact PL|]. split; [exact PB|].
  split; [apply (bytes_at_agree asegs m m' _ _ BP); eapply agree_sub; [exact AGD|]; intros x Hx; cbv beta in *; lia|].
  split; [exact P0|]. split; [exact P1| exact CAP].
Qed.

(** ** 2. The states *)
(** after the harness call: back at RET_FUZZ with a0 = 0, the driver statics suspended (IN_CB = 1) *)
Definition at_fret (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned lo k : Z) (payload : list byte) (gp : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) : Prop :=
  TCTXL RT OUT_rep ERR_rep LIB (XSUSP XENV XENV_FP) Σ so usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7
    x0 x1 x2 x3 x4 x5 x6 x7 m
  /\ exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0),
     ms = MS (mkR (Z_to_bv 64 RET_FUZZ) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d)
                  (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k)
                  (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 RET_FUZZ) fc None m (seg_rom asegs).

(** the loop head, at any stdout and any s3 (DrvTRunA3's [at_loop] is the first one: stdout_init, s3 = cp) *)
Definition at_loopS (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned lo k : Z) (payload : list byte) (gp : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) : Prop :=
  TCTXL RT OUT_rep ERR_rep LIB XENV Σ so usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m
  /\ exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0),
     ms = MS (mkR ra (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d)
                  a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH)
                  (Z_to_bv 64 k) (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 TR_LOOP) fc None m (seg_rom asegs).

(** the free of the copy (a0 = the copy, NULL when the payload is empty) *)
Definition at_free (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned lo : Z) (payload : list byte) (gp : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) : Prop :=
  TCTXL RT OUT_rep ERR_rep LIB XENV Σ so usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m
  /\ exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0),
     ms = entry_st (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d)
            (Z_to_bv 64 owned) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0) (Z_to_bv 64 0)
            (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m.

(** ** 3. The emit step: the fuzz call's return, "0\n", the loop's decrement *)
Lemma tr_emitA : forall (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned lo k : Z) (payload : list byte) (gp : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state)
    (s : PState) (K : ubsan_halts.Spec.Monad.M PState Z) (Q : Z -> PState -> machine_state -> Prop),
  at_fret Σ so usp buf cap plen d owned lo k payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms ->
  1 <= k <= 4 -> ps_so s = so -> (so = stdout_init \/ exists j, (j < 500)%nat /\ so = so_lines j) ->
  (forall (m' : mem) (s' : PState) (ms' : machine_state), ps_so s' = emit0_next so ->
     (1 < k /\ at_loopS Σ (emit0_next so) usp buf cap plen d owned lo (k - 1) payload gp c0 c1 c2 c3 c4 c5 c6 c7
                 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m' ms')
     \/ (k = 1 /\ at_free Σ (emit0_next so) usp buf cap plen d owned lo payload gp c0 c1 c2 c3 c4 c5 c6 c7
                   x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m' ms') ->
     ubsan_halts.Spec.Monad.implM asegs K s' Q ms') ->
  ubsan_halts.Spec.Monad.implM asegs (ubsan_halts.Spec.Monad.mbind (stdout_vprintf ps_so set_so_ps pieces_emit_0) (fun _
    => K)) s Q ms.
Proof using AF AF_DRV VPR OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR.
  intros Σ so usp buf cap plen d owned lo k payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms
    s K Q HF Hk HS Hso KONT.
  destruct HF as (HT & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s3 & t3 & t4 & t5 & t6 & F & fc & ->).
  pose proof HT as (ART1 & MI1 & CLX1 & FR1 & TF1 & ST1 & LO1 & LO8 & LOF & LOS & B16 & UT & INC & ND & FRS & VS
                    & PL & PB & BP & P0 & P1 & CAP).
  pose proof (af_sp0_range RT AF Σ m ART1) as SP0R.
  pose proof XTR as (_ & _ & _ & INFP).
  pose proof (proj1 (XENV_img IN_CB INFP)) as CSI. pose proof (client_static_range _ CSI) as RGI.
  assert (B16' : (usp - 160) mod 16 = 0).
  { apply Z.mod_divide; [lia|]. apply Z.mod_divide in B16; [| lia]. destruct B16 as (q & ->). exists (q - 10). lia. }
  destruct (XSUSP_incb XENV XENV_FP m (proj1 (proj2 (proj2 CLX1)))) as [vi IC1].
  pose proof (tr_fuzz_ret_walk (usp - 160) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d) a1 a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 owned) s3 (Z_to_bv 64 k) s8 s9 s10 s11 t3 t4 t5 t6 vi F fc m lo ST1 ltac:(ul) ltac:(ul) B16'
                ltac:(ul) IC1 MI1) as W1.
  eapply ubsan_halts.Spec.Monad.implM_evt; [exact W1|]. clear W1.
  intros ms2 (m2 & junk & -> & MU2 & WM2 & MI2 & EF1 & EF2 & EF3 & ST2 & IC2).
  assert (AGX2 : agree_ximg m m2).
  { apply (agree_ximg_of_munch _ _ _ MU2). intros x Hx Hn. cbn [outside]. split; [ul|]. split; [lia| exact I]. }
  assert (CLX2 : CLXN OUT_rep ERR_rep LIB XENV so m2) by exact (CLXN_resume so m m2 CLX1 AGX2 IC2).
  pose proof CLX2 as (OUT2 & ERR2 & X2 & _ & (g2 & SG2) & _).
  assert (ART2 : ART RT Σ m2).
  { apply (af_frame RT AF Σ m m2 (usp - 160 - 80) ART1); [ul| |exact WM2].
    intros a Ha. apply MU2. cbn [outside]. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
    intros Hin. apply Ha. right; left. replace (bv_unsigned a) with IN_CB by lia. exact CSI. }
  assert (EU2 : bv_unsigned (Z_to_bv 64 (usp - 160 - 80)) = usp - 160 - 80) by (apply unsigned_lit; ul).
  eapply ubsan_halts.Spec.Monad.implM_bind.
  { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Lib.ITreeLeaf.implM_reach.
    apply (VPR Σ (Z_to_bv 64 RET_VPRINTF) (Z_to_bv 64 (usp - 160 - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen)
             (Z_to_bv 64 d) (Z_to_bv 64 FMT_emit) (Z_to_bv 64 (usp - 160 - 80 + 24)) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned)
             (Z_to_bv 64 0) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k) (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6
             F fc m2 s (usp - 160 - 80 + 24) lo (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) eq_refl eq_refl EF2
             ltac:(rewrite EU2; reflexivity) ltac:(rewrite HS; exact OUT2) (drv_ssp m2 g2 (AF_DRV Σ m2 ART2) SG2) ART2
             ltac:(rewrite EU2, (rt_ceil_nil RT Σ VS); ul) MI2
             ltac:(unfold call_ok; rewrite EU2; split; [exact ST2| ul])). }
  intros u s' ms3 ((v & m3 & RS3 & (ART3 & MI3 & WM3 & ST3) & PRES3 & OUT3 & ERRP3) & LEAF).
  destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & fc3 & ->).
  rewrite EU2 in ST3, PRES3.
  rewrite (ret_pc_even RET_VPRINTF) by lia.
  assert (SO3 : ps_so s' = emit0_next so).
  { rewrite <- HS. apply (vpr_leaf s u s'); [rewrite HS; exact Hso| exact LEAF]. }
  assert (AGV : agree_on (fun x => CLXN_FP IO_FP x /\ outside IO_FP x) m2 m3).
  { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES3). intros x (Hx & Ho). split; [right; left; exact (CLXN_FP_static _ Hx)| exact Ho]. }
  assert (X3 : XENV m3).
  { apply (XENV_loc m2 m3 X2). intros a Ha. apply PRES3; [right; left; exact (proj1 (XENV_img _ Ha))|].
    exact (proj1 (proj2 (proj2 (XENV_img _ Ha)))). }
  assert (CLX3 : CLXN OUT_rep ERR_rep LIB XENV (emit0_next so) m3).
  { apply (CLXN_keep_io XENV XENV so (emit0_next so) m2 m3 CLX2 AGV); [rewrite <- SO3; exact OUT3| exact (ERRP3 ERR2)| exact X3]. }
  pose proof (agree_stack_pres_fp _ _ _ _ _ _ PRES3 ltac:(intros x Hx; apply IO_outside_hi'; ul)) as AG3.
  assert (EF1' : rw_cells asegs m3 (usp - 160 - 80) [C8 (Z_to_bv 64 (usp - 160 - 80 + 24)); C8 (Z_to_bv 64 RET_EMIT); CB 8 junk]).
  { apply (rw_cells_agree_nw asegs m2 m3 _ _ EF1). eapply agree_sub; [exact AG3|]. intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. cbv beta. ul. }
  assert (EF2' : rw_cells asegs m3 (usp - 160 - 80 + 24) [C8 (Z_to_bv 64 0)]).
  { apply (rw_cells_agree_nw asegs m2 m3 _ _ EF2). eapply agree_sub; [exact AG3|]. intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. cbv beta. ul. }
  assert (EF3' : rw_cells asegs m3 (usp - 160 - 80 + 32) [C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]).
  { apply (rw_cells_agree_nw asegs m2 m3 _ _ EF3). eapply agree_sub; [exact AG3|]. intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. cbv beta. ul. }
  pose proof (tr_emit_ret_walk (usp - 160) k gp (Z_to_bv 64 TP_A) u0 u1 u2 (Z_to_bv 64 plen) (Z_to_bv 64 d) v b1 b2 b3 b4 b5 b6 b7
                (Z_to_bv 64 owned) s8 s9 s10 s11 u3 u4 u5 u6 a2 a3 a4 a5 a6 a7 F3 fc3 m3 lo junk ST3 ltac:(ul) ltac:(ul) B16'
                ltac:(ul) Hk EF1' EF2' EF3' MI3) as W3.
  eapply ubsan_halts.Spec.Monad.implM_evt; [exact W3|]. clear W3.
  intros ms4 ((s3x & Hcase) & ST4).
  assert (AG13 : agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m3).
  { apply (agree_trans _ m m2 m3).
    - apply (agree_of_munch _ _ _ _ MU2). intros x Hx. cbn [outside]. split; [lia|]. split; [ul| exact I].
    - eapply agree_sub; [exact AG3|]. intros x Hx. cbv beta in *. lia. }
  assert (AGD : agree_on (fun x => d <= x < d + plen) m m3).
  { destruct (Z.eq_dec plen 0) as [Z0|NZ]; [intros a Ha; cbv beta in Ha; lia|].
    assert (IN : In (owned, plen) (rt_live RT Σ)).
    { apply INC. unfold tr_live. rewrite (proj2 (Z.eqb_neq plen 0) NZ). left. reflexivity. }
    pose proof (af_live_range RT AF Σ m owned plen ART1 IN) as (R1 & R2 & R3).
    rewrite (P1 ltac:(lia)).
    apply (agree_trans _ m m2 m3).
    - apply (agree_of_munch _ _ _ _ MU2). intros x Hx. cbn [outside]. split; [ul|]. split; [ul| exact I].
    - apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES3). intros x Hx.
      split; [right; right; left; exists owned, plen; split; [exact IN| lia]|].
      apply IO_outside_static'. lia. }
  assert (HT3 : TCTXL RT OUT_rep ERR_rep LIB XENV Σ (emit0_next so) usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7
                  x0 x1 x2 x3 x4 x5 x6 x7 m3)
    by exact (TCTXL_agree_nw _ _ Σ so (emit0_next so) usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7
                x0 x1 x2 x3 x4 x5 x6 x7 m m3 HT ART3 MI3 CLX3 ST4 AG13 AGD).
  apply (KONT m3 s' ms4 SO3).
  destruct Hcase as [(K1 & ->)|(K1 & ->)].
  - left. split; [exact K1|]. split; [exact HT3|].
    exists (Z_to_bv 64 RET_EMIT), u0, u1, u2, v, b1, b2, b3, b4, b5, b6, b7, s3x, u3, u4, u5, u6, F3, fc3. reflexivity.
  - right. split; [exact K1|]. split; [exact HT3|].
    exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, s3x, u3, u4, u5, u6, F3, fc3. reflexivity.
Qed.

(** ** 4. The tail: free the copy (or NULL), return to main *)
Lemma tr_tailA : forall (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned lo : Z) (payload : list byte) (gp : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state)
    (o : option ptrD) (s : PState),
  at_free Σ so usp buf cap plen d owned lo payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms ->
  ps_so s = so -> (exists j, (j < 500)%nat /\ so = so_lines j) ->
  (match o with None => plen = 0 /\ owned = 0 | Some q => paddr q = owned /\ 0 < plen end) ->
  ubsan_halts.Spec.Monad.implM asegs (ubsan_halts.Spec.Monad.mbind (Target.lib_free_opt (fun q => rfree q) o) (fun _ =>
    ubsan_halts.Spec.Monad.mret 0)) s
    (fun r s' ms' => rtarget_run_postA RT OUT_rep ERR_rep XENV LIB usp buf cap gp x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11
                       c0 c1 c2 c3 c4 c5 c6 c7 r s' ms') ms.
Proof using AF OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img FREE FRN.
  intros Σ so usp buf cap plen d owned lo payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms o s
    HF HS Hso HO.
  destruct HF as (HT & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s3 & t3 & t4 & t5 & t6 & F & fc & ->).
  pose proof HT as (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & LO1 & LO8 & LOF & LOS & B16 & UT & INC & ND & FRS & VS
                    & PL & PB & BP & P0 & P1 & CAP).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 160)) = usp - 160) by (apply unsigned_lit; ul).
  assert (B16' : (usp - 80) mod 16 = 0).
  { apply Z.mod_divide; [lia|]. apply Z.mod_divide in B16; [| lia]. destruct B16 as (q & ->). exists (q - 5). lia. }
  assert (INB : In (buf, cap) (rt_live RT Σ)) by (apply INC; unfold tr_live; apply in_or_app; right; left; reflexivity).
  assert (CO0 : call_ok RT Σ m (Z_to_bv 64 (usp - 160)) lo).
  { unfold call_ok. rewrite EU. split; [exact ST0|]. ul. }
  assert (UW0 : unwind_ok (Z_to_bv 64 RET_FREE) (Z_to_bv 64 plen) (Z_to_bv 64 (usp - 160))).
  { unfold unwind_ok. rewrite EU. rewrite (unsigned_lit plen) by lia. split.
    - rewrite unsigned_lit by (cbn; lia). cbn. tauto.
    - left. ul. }
  assert (TAIL : forall (Σ' : rts RT) (m' : mem) (s' : PState) (v t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' : word)
                   (F' : bvmap 5 word),
            ART RT Σ' m' -> mem_inv asegs m' -> stk asegs m' lo (usp - 160) -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
            In (buf, cap) (rt_live RT Σ') -> rt_frames RT Σ' = [] -> rt_vsh RT Σ' = [] ->
            CLXN OUT_rep ERR_rep LIB XENV so m' -> agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m' -> ps_so s' = so ->
            ubsan_halts.Spec.Monad.implM asegs (ubsan_halts.Spec.Monad.mret 0) s'
              (fun r s'' ms' => rtarget_run_postA RT OUT_rep ERR_rep XENV LIB usp buf cap gp x0 x1 x2 x3 x4 x5 x6 x7
                                  s8 s9 s10 s11 c0 c1 c2 c3 c4 c5 c6 c7 r s'' ms')
              (MS (mkR (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 plen)
                       (Z_to_bv 64 d) v b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0)
                       (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3' t4' t5' t6') F' (Z_to_bv 64 RET_FREE) fc None m'
                  (seg_rom asegs))).
  { intros Σ' m' s' v t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' F' ART1 MI1 ST1 SP1 INB1 FRS1 VS1 CLX1 AG1 HS1.
    assert (TF1 : tr_frame m' (usp - 80) (Z_to_bv 64 RET_TR) x0 x1 x2 x3 x4 x5 x6 x7).
    { apply (tr_frame_agree_nw m m' _ _ _ _ _ _ _ _ _ _ TF0). eapply agree_sub; [exact AG1|]. intros x Hx. cbv beta in *. ul. }
    pose proof (tr_free_ret_walk (usp - 80) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 plen) (Z_to_bv 64 d) v b1 b2 b3 b4 b5 b6 b7
                  (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0) s8 s9 s10 s11 t3' t4' t5' t6'
                  x0 x1 x2 x3 x4 x5 x6 x7 F' fc m' lo
                  ltac:(replace (usp - 80 - 80) with (usp - 160) by lia; exact ST1) ltac:(ul) ltac:(ul) B16' ltac:(ul) TF1 MI1) as W1.
    replace (usp - 80 - 80) with (usp - 160) in W1 by lia.
    apply ubsan_halts.Spec.Monad.implM_ret. eapply evt_mono; [exact W1|]. intros ms2 (-> & ST2).
    exists Σ', lo, t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', F', fc, m'.
    split; [reflexivity|]. split; [exact ART1|]. split; [exact MI1|]. split; [rewrite HS1; exact CLX1|].
    split; [rewrite HS1; destruct Hso as (j & Hj & ->); exists j; split; [exact Hj| reflexivity]|].
    split; [apply (main_frame_agree_nw m m' usp _ _ _ _ _ _ _ _ FR0); eapply agree_sub; [exact AG1|]; intros x Hx; cbv beta in *; ul|].
    split; [exact ST2|]. split; [rewrite SP1; exact LO1|].
    split; [exact LO8|]. split; [exact LOS|]. split; [exact LOF|]. split; [exact B16|]. split; [exact UT|].
    split; [exact INB1|]. split; [exact FRS1|]. split; [exact VS1| lia]. }
  destruct o as [q|].
  - (* the copy *)
    destruct HO as (HQ & PLP).
    assert (INO : In (owned, plen) (rt_live RT Σ)).
    { apply INC. unfold tr_live. rewrite (proj2 (Z.eqb_neq plen 0) ltac:(lia)). left. reflexivity. }
    assert (NE : (owned, plen) <> (buf, cap)).
    { unfold tr_live in ND. rewrite (proj2 (Z.eqb_neq plen 0) ltac:(lia)) in ND. cbn [app] in ND.
      apply NoDup_cons_iff in ND as [NI _]. intros E'. apply NI. left. symmetry. exact E'. }
    assert (NEQ : buf <> owned).
    { destruct (in_split _ _ INO) as (l1 & l2 & E).
      assert (IN2 : In (buf, cap) (l1 ++ l2)).
      { rewrite E in INB. apply in_app_or in INB as [H|[H|H]].
        - apply in_or_app. left. exact H.
        - exfalso. apply NE. exact H.
        - apply in_or_app. right. exact H. }
      destruct (af_live_disj RT AF Σ m owned plen buf cap l1 l2 ART0 E IN2) as [D|D]; lia. }
    cbn [Target.lib_free_opt].
    eapply ubsan_halts.Spec.Monad.implM_bind.
    { apply (FREE Σ (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d)
               (Z_to_bv 64 owned) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0) (Z_to_bv 64 0)
               (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc m s q plen lo
               ltac:(rewrite HQ; exact INO) ltac:(rewrite HQ; reflexivity) eq_refl ART0 MI0
               CO0
               UW0). }
    intros u s' ms' (Σ1 & v & m1 & RS1 & (ART1 & MI1 & ST1) & PRES1 & LV1 & FRS1 & SP1 & VS1 & CR1 & SO1).
    destruct RS1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & ->).
    rewrite EU in ST1, PRES1.
    rewrite (ret_pc_even RET_FREE) by lia.
    apply (TAIL Σ1 m1 s' v u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F1 ART1 MI1 ST1 SP1).
    + rewrite LV1, HQ. exact (In_live_remove' buf cap owned _ INB NEQ).
    + rewrite FRS1. exact FRS.
    + rewrite VS1. exact VS.
    + exact (CLXN_pres_nw so m m1 _ _ _ CLX0 PRES1).
    + exact (agree_stack_pres _ _ _ _ _ PRES1).
    + rewrite SO1. exact HS.
  - (* NULL *)
    destruct HO as (PL0 & OW0). subst owned.
    cbn [Target.lib_free_opt]. apply MonadX.implM_retb.
    pose proof (FRN Σ (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d)
                  (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0) (Z_to_bv 64 0)
                  (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo eq_refl eq_refl ART0 MI0
                  CO0
                  UW0) as W0.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W0|]. clear W0.
    intros ms1 (v & m1 & RS1 & (ART1 & MI1 & WM1 & ST1) & PRES1).
    destruct RS1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & ->).
    rewrite EU in ST1, PRES1.
    rewrite (ret_pc_even RET_FREE) by lia.
    apply (TAIL Σ m1 s v u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F1 ART1 MI1 ST1 eq_refl INB FRS VS).
    + exact (CLXN_pres_nw so m m1 _ _ _ CLX0 PRES1).
    + exact (agree_stack_pres _ _ _ _ _ PRES1).
    + exact HS.
Qed.

(** ** r1 (R1 option 2,             ): the same two steps at J.  The walk-level judgment JM (W5D/ImplJA) in place of
    implM, the runtime state the ghost; VPR / FREE their DrvContractsJ forms; the proofs are tr_emitA / tr_tailA's,
    with ImplJAProofs' kit (JM_evt, JM_bind, JM_reach, JM_ret, JM_retb) for Spec.Monad's / MonadX's lemmas. *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis VPRJ : vprintf_emit0_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP ps_so set_so_ps.
Hypothesis FREEJ : free_implJ step nexit silent MR RT ps_so rfree paddr.
Local Notation JMs := (JM step nexit silent MR RT (St := PState)).

Lemma tr_emitJ : forall (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned lo k : Z) (payload : list byte) (gp : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state)
    (s : PState) (K : ubsan_halts.Spec.Monad.M PState Z) (Q : Z -> PState -> rts RT -> machine_state -> Prop),
  at_fret Σ so usp buf cap plen d owned lo k payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms ->
  1 <= k <= 4 -> ps_so s = so -> (so = stdout_init \/ exists j, (j < 500)%nat /\ so = so_lines j) ->
  (forall (m' : mem) (s' : PState) (ms' : machine_state), ps_so s' = emit0_next so ->
     (1 < k /\ at_loopS Σ (emit0_next so) usp buf cap plen d owned lo (k - 1) payload gp c0 c1 c2 c3 c4 c5 c6 c7
                 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m' ms')
     \/ (k = 1 /\ at_free Σ (emit0_next so) usp buf cap plen d owned lo payload gp c0 c1 c2 c3 c4 c5 c6 c7
                   x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m' ms') ->
     JMs K s' Q Σ ms') ->
  JMs (ubsan_halts.Spec.Monad.mbind (stdout_vprintf ps_so set_so_ps pieces_emit_0) (fun _ => K)) s Q Σ ms.
Proof using AF AF_DRV VPRJ MR_mat OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR.
  intros Σ so usp buf cap plen d owned lo k payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms
    s K Q HF Hk HS Hso KONT.
  destruct HF as (HT & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s3 & t3 & t4 & t5 & t6 & F & fc & ->).
  pose proof HT as (ART1 & MI1 & CLX1 & FR1 & TF1 & ST1 & LO1 & LO8 & LOF & LOS & B16 & UT & INC & ND & FRS & VS
                    & PL & PB & BP & P0 & P1 & CAP).
  pose proof (af_sp0_range RT AF Σ m ART1) as SP0R.
  pose proof XTR as (_ & _ & _ & INFP).
  pose proof (proj1 (XENV_img IN_CB INFP)) as CSI. pose proof (client_static_range _ CSI) as RGI.
  assert (B16' : (usp - 160) mod 16 = 0).
  { apply Z.mod_divide; [lia|]. apply Z.mod_divide in B16; [| lia]. destruct B16 as (q & ->). exists (q - 10). lia. }
  destruct (XSUSP_incb XENV XENV_FP m (proj1 (proj2 (proj2 CLX1)))) as [vi IC1].
  pose proof (tr_fuzz_ret_walk (usp - 160) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d) a1 a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 owned) s3 (Z_to_bv 64 k) s8 s9 s10 s11 t3 t4 t5 t6 vi F fc m lo ST1 ltac:(ul) ltac:(ul) B16'
                ltac:(ul) IC1 MI1) as W1.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W1|]. clear W1.
  intros ms2 (m2 & junk & -> & MU2 & WM2 & MI2 & EF1 & EF2 & EF3 & ST2 & IC2).
  assert (AGX2 : agree_ximg m m2).
  { apply (agree_ximg_of_munch _ _ _ MU2). intros x Hx Hn. cbn [outside]. split; [ul|]. split; [lia| exact I]. }
  assert (CLX2 : CLXN OUT_rep ERR_rep LIB XENV so m2) by exact (CLXN_resume so m m2 CLX1 AGX2 IC2).
  pose proof CLX2 as (OUT2 & ERR2 & X2 & _ & (g2 & SG2) & _).
  assert (ART2 : ART RT Σ m2).
  { apply (af_frame RT AF Σ m m2 (usp - 160 - 80) ART1); [ul| |exact WM2].
    intros a Ha. apply MU2. cbn [outside]. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
    intros Hin. apply Ha. right; left. replace (bv_unsigned a) with IN_CB by lia. exact CSI. }
  assert (EU2 : bv_unsigned (Z_to_bv 64 (usp - 160 - 80)) = usp - 160 - 80) by (apply unsigned_lit; ul).
  eapply JM_bind.
  { apply JM_reach.
    apply (VPRJ Σ (Z_to_bv 64 RET_VPRINTF) (Z_to_bv 64 (usp - 160 - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen)
             (Z_to_bv 64 d) (Z_to_bv 64 FMT_emit) (Z_to_bv 64 (usp - 160 - 80 + 24)) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned)
             (Z_to_bv 64 0) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k) (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6
             F fc m2 s (usp - 160 - 80 + 24) lo (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) eq_refl eq_refl EF2
             ltac:(rewrite EU2; reflexivity) ltac:(rewrite HS; exact OUT2) (drv_ssp m2 g2 (AF_DRV Σ m2 ART2) SG2) ART2
             ltac:(rewrite EU2, (rt_ceil_nil RT Σ VS); ul) MI2
             ltac:(unfold call_ok; rewrite EU2; split; [exact ST2| ul])). }
  intros u s' Σ3 ms3 ((-> & v & m3 & RS3 & (ART3 & MI3 & WM3 & ST3) & PRES3 & OUT3 & ERRP3) & LEAF).
  destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & fc3 & ->).
  rewrite EU2 in ST3, PRES3.
  rewrite (ret_pc_even RET_VPRINTF) by lia.
  assert (SO3 : ps_so s' = emit0_next so).
  { rewrite <- HS. apply (vpr_leaf s u s'); [rewrite HS; exact Hso| exact LEAF]. }
  assert (AGV : agree_on (fun x => CLXN_FP IO_FP x /\ outside IO_FP x) m2 m3).
  { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES3). intros x (Hx & Ho). split; [right; left; exact (CLXN_FP_static _ Hx)| exact Ho]. }
  assert (X3 : XENV m3).
  { apply (XENV_loc m2 m3 X2). intros a Ha. apply PRES3; [right; left; exact (proj1 (XENV_img _ Ha))|].
    exact (proj1 (proj2 (proj2 (XENV_img _ Ha)))). }
  assert (CLX3 : CLXN OUT_rep ERR_rep LIB XENV (emit0_next so) m3).
  { apply (CLXN_keep_io XENV XENV so (emit0_next so) m2 m3 CLX2 AGV); [rewrite <- SO3; exact OUT3| exact (ERRP3 ERR2)| exact X3]. }
  pose proof (agree_stack_pres_fp _ _ _ _ _ _ PRES3 ltac:(intros x Hx; apply IO_outside_hi'; ul)) as AG3.
  assert (EF1' : rw_cells asegs m3 (usp - 160 - 80) [C8 (Z_to_bv 64 (usp - 160 - 80 + 24)); C8 (Z_to_bv 64 RET_EMIT); CB 8 junk]).
  { apply (rw_cells_agree_nw asegs m2 m3 _ _ EF1). eapply agree_sub; [exact AG3|]. intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. cbv beta. ul. }
  assert (EF2' : rw_cells asegs m3 (usp - 160 - 80 + 24) [C8 (Z_to_bv 64 0)]).
  { apply (rw_cells_agree_nw asegs m2 m3 _ _ EF2). eapply agree_sub; [exact AG3|]. intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. cbv beta. ul. }
  assert (EF3' : rw_cells asegs m3 (usp - 160 - 80 + 32) [C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]).
  { apply (rw_cells_agree_nw asegs m2 m3 _ _ EF3). eapply agree_sub; [exact AG3|]. intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. cbv beta. ul. }
  pose proof (tr_emit_ret_walk (usp - 160) k gp (Z_to_bv 64 TP_A) u0 u1 u2 (Z_to_bv 64 plen) (Z_to_bv 64 d) v b1 b2 b3 b4 b5 b6 b7
                (Z_to_bv 64 owned) s8 s9 s10 s11 u3 u4 u5 u6 a2 a3 a4 a5 a6 a7 F3 fc3 m3 lo junk ST3 ltac:(ul) ltac:(ul) B16'
                ltac:(ul) Hk EF1' EF2' EF3' MI3) as W3.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W3|]. clear W3.
  intros ms4 ((s3x & Hcase) & ST4).
  assert (AG13 : agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m3).
  { apply (agree_trans _ m m2 m3).
    - apply (agree_of_munch _ _ _ _ MU2). intros x Hx. cbn [outside]. split; [lia|]. split; [ul| exact I].
    - eapply agree_sub; [exact AG3|]. intros x Hx. cbv beta in *. lia. }
  assert (AGD : agree_on (fun x => d <= x < d + plen) m m3).
  { destruct (Z.eq_dec plen 0) as [Z0|NZ]; [intros a Ha; cbv beta in Ha; lia|].
    assert (IN : In (owned, plen) (rt_live RT Σ)).
    { apply INC. unfold tr_live. rewrite (proj2 (Z.eqb_neq plen 0) NZ). left. reflexivity. }
    pose proof (af_live_range RT AF Σ m owned plen ART1 IN) as (R1 & R2 & R3).
    rewrite (P1 ltac:(lia)).
    apply (agree_trans _ m m2 m3).
    - apply (agree_of_munch _ _ _ _ MU2). intros x Hx. cbn [outside]. split; [ul|]. split; [ul| exact I].
    - apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES3). intros x Hx.
      split; [right; right; left; exists owned, plen; split; [exact IN| lia]|].
      apply IO_outside_static'. lia. }
  assert (HT3 : TCTXL RT OUT_rep ERR_rep LIB XENV Σ (emit0_next so) usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7
                  x0 x1 x2 x3 x4 x5 x6 x7 m3)
    by exact (TCTXL_agree_nw _ _ Σ so (emit0_next so) usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7
                x0 x1 x2 x3 x4 x5 x6 x7 m m3 HT ART3 MI3 CLX3 ST4 AG13 AGD).
  apply (KONT m3 s' ms4 SO3).
  destruct Hcase as [(K1 & ->)|(K1 & ->)].
  - left. split; [exact K1|]. split; [exact HT3|].
    exists (Z_to_bv 64 RET_EMIT), u0, u1, u2, v, b1, b2, b3, b4, b5, b6, b7, s3x, u3, u4, u5, u6, F3, fc3. reflexivity.
  - right. split; [exact K1|]. split; [exact HT3|].
    exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, s3x, u3, u4, u5, u6, F3, fc3. reflexivity.
Qed.

Lemma tr_tailJ : forall (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned lo : Z) (payload : list byte) (gp : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state)
    (o : option ptrD) (s : PState),
  at_free Σ so usp buf cap plen d owned lo payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms ->
  ps_so s = so -> (exists j, (j < 500)%nat /\ so = so_lines j) ->
  (match o with None => plen = 0 /\ owned = 0 | Some q => paddr q = owned /\ 0 < plen end) ->
  JMs (ubsan_halts.Spec.Monad.mbind (Target.lib_free_opt (fun q => rfree q) o) (fun _ => ubsan_halts.Spec.Monad.mret 0))
    s
    (fun r s' Σ' ms' => rtarget_run_postJ RT OUT_rep ERR_rep XENV LIB usp buf cap gp x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11
                          c0 c1 c2 c3 c4 c5 c6 c7 r s' Σ' ms') Σ ms.
Proof using AF MR_mat OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img FREEJ FRN.
  intros Σ so usp buf cap plen d owned lo payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms o s
    HF HS Hso HO.
  destruct HF as (HT & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s3 & t3 & t4 & t5 & t6 & F & fc & ->).
  pose proof HT as (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & LO1 & LO8 & LOF & LOS & B16 & UT & INC & ND & FRS & VS
                    & PL & PB & BP & P0 & P1 & CAP).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 160)) = usp - 160) by (apply unsigned_lit; ul).
  assert (B16' : (usp - 80) mod 16 = 0).
  { apply Z.mod_divide; [lia|]. apply Z.mod_divide in B16; [| lia]. destruct B16 as (q & ->). exists (q - 5). lia. }
  assert (INB : In (buf, cap) (rt_live RT Σ)) by (apply INC; unfold tr_live; apply in_or_app; right; left; reflexivity).
  assert (CO0 : call_ok RT Σ m (Z_to_bv 64 (usp - 160)) lo).
  { unfold call_ok. rewrite EU. split; [exact ST0|]. ul. }
  assert (UW0 : unwind_ok (Z_to_bv 64 RET_FREE) (Z_to_bv 64 plen) (Z_to_bv 64 (usp - 160))).
  { unfold unwind_ok. rewrite EU. rewrite (unsigned_lit plen) by lia. split.
    - rewrite unsigned_lit by (cbn; lia). cbn. tauto.
    - left. ul. }
  assert (TAIL : forall (Σ' : rts RT) (m' : mem) (s' : PState) (v t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' : word)
                   (F' : bvmap 5 word),
            ART RT Σ' m' -> mem_inv asegs m' -> stk asegs m' lo (usp - 160) -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
            In (buf, cap) (rt_live RT Σ') -> rt_frames RT Σ' = [] -> rt_vsh RT Σ' = [] ->
            CLXN OUT_rep ERR_rep LIB XENV so m' -> agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m' -> ps_so s' = so ->
            JMs (ubsan_halts.Spec.Monad.mret 0) s'
              (fun r s'' Σ'' ms' => rtarget_run_postJ RT OUT_rep ERR_rep XENV LIB usp buf cap gp x0 x1 x2 x3 x4 x5 x6 x7
                                      s8 s9 s10 s11 c0 c1 c2 c3 c4 c5 c6 c7 r s'' Σ'' ms')
              Σ'
              (MS (mkR (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 plen)
                       (Z_to_bv 64 d) v b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0)
                       (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3' t4' t5' t6') F' (Z_to_bv 64 RET_FREE) fc None m'
                  (seg_rom asegs))).
  { intros Σ' m' s' v t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' F' ART1 MI1 ST1 SP1 INB1 FRS1 VS1 CLX1 AG1 HS1.
    assert (TF1 : tr_frame m' (usp - 80) (Z_to_bv 64 RET_TR) x0 x1 x2 x3 x4 x5 x6 x7).
    { apply (tr_frame_agree_nw m m' _ _ _ _ _ _ _ _ _ _ TF0). eapply agree_sub; [exact AG1|]. intros x Hx. cbv beta in *. ul. }
    pose proof (tr_free_ret_walk (usp - 80) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 plen) (Z_to_bv 64 d) v b1 b2 b3 b4 b5 b6 b7
                  (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0) s8 s9 s10 s11 t3' t4' t5' t6'
                  x0 x1 x2 x3 x4 x5 x6 x7 F' fc m' lo
                  ltac:(replace (usp - 80 - 80) with (usp - 160) by lia; exact ST1) ltac:(ul) ltac:(ul) B16' ltac:(ul) TF1 MI1) as W1.
    replace (usp - 80 - 80) with (usp - 160) in W1 by lia.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W1|]. intros ms2 (-> & ST2).
    apply JM_ret.
    exists lo, t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', F', fc, m'.
    split; [reflexivity|]. split; [exact ART1|]. split; [exact MI1|]. split; [rewrite HS1; exact CLX1|].
    split; [rewrite HS1; destruct Hso as (j & Hj & ->); exists j; split; [exact Hj| reflexivity]|].
    split; [apply (main_frame_agree_nw m m' usp _ _ _ _ _ _ _ _ FR0); eapply agree_sub; [exact AG1|]; intros x Hx; cbv beta in *; ul|].
    split; [exact ST2|]. split; [rewrite SP1; exact LO1|].
    split; [exact LO8|]. split; [exact LOS|]. split; [exact LOF|]. split; [exact B16|]. split; [exact UT|].
    split; [exact INB1|]. split; [exact FRS1|]. split; [exact VS1| lia]. }
  destruct o as [q|].
  - (* the copy *)
    destruct HO as (HQ & PLP).
    assert (INO : In (owned, plen) (rt_live RT Σ)).
    { apply INC. unfold tr_live. rewrite (proj2 (Z.eqb_neq plen 0) ltac:(lia)). left. reflexivity. }
    assert (NE : (owned, plen) <> (buf, cap)).
    { unfold tr_live in ND. rewrite (proj2 (Z.eqb_neq plen 0) ltac:(lia)) in ND. cbn [app] in ND.
      apply NoDup_cons_iff in ND as [NI _]. intros E'. apply NI. left. symmetry. exact E'. }
    assert (NEQ : buf <> owned).
    { destruct (in_split _ _ INO) as (l1 & l2 & E).
      assert (IN2 : In (buf, cap) (l1 ++ l2)).
      { rewrite E in INB. apply in_app_or in INB as [H|[H|H]].
        - apply in_or_app. left. exact H.
        - exfalso. apply NE. exact H.
        - apply in_or_app. right. exact H. }
      destruct (af_live_disj RT AF Σ m owned plen buf cap l1 l2 ART0 E IN2) as [D|D]; lia. }
    cbn [Target.lib_free_opt].
    eapply JM_bind.
    { apply (FREEJ Σ (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d)
               (Z_to_bv 64 owned) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0) (Z_to_bv 64 0)
               (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc m s q plen lo
               ltac:(rewrite HQ; exact INO) ltac:(rewrite HQ; reflexivity) eq_refl ART0 MI0
               CO0
               UW0). }
    intros u s' Σ1 ms' (v & m1 & RS1 & (ART1 & MI1 & ST1) & PRES1 & LV1 & FRS1 & SP1 & VS1 & CR1 & SO1).
    destruct RS1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & ->).
    rewrite EU in ST1, PRES1.
    rewrite (ret_pc_even RET_FREE) by lia.
    apply (TAIL Σ1 m1 s' v u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F1 ART1 MI1 ST1 SP1).
    + rewrite LV1, HQ. exact (In_live_remove' buf cap owned _ INB NEQ).
    + rewrite FRS1. exact FRS.
    + rewrite VS1. exact VS.
    + exact (CLXN_pres_nw so m m1 _ _ _ CLX0 PRES1).
    + exact (agree_stack_pres _ _ _ _ _ PRES1).
    + rewrite SO1. exact HS.
  - (* NULL *)
    destruct HO as (PL0 & OW0). subst owned.
    cbn [Target.lib_free_opt]. apply JM_retb.
    pose proof (FRN Σ (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d)
                  (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0) (Z_to_bv 64 0)
                  (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo eq_refl eq_refl ART0 MI0
                  CO0
                  UW0) as W0.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W0|]. clear W0.
    intros ms1 (v & m1 & RS1 & (ART1 & MI1 & WM1 & ST1) & PRES1).
    destruct RS1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & ->).
    rewrite EU in ST1, PRES1.
    rewrite (ret_pc_even RET_FREE) by lia.
    apply (TAIL Σ m1 s v u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F1 ART1 MI1 ST1 eq_refl INB FRS VS).
    + exact (CLXN_pres_nw so m m1 _ _ _ CLX0 PRES1).
    + exact (agree_stack_pres _ _ _ _ _ PRES1).
    + exact HS.
Qed.
End Tr2A.
