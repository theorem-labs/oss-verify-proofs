(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.DrvTRunA3 — DRAFT r1 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             
      r1: the floor is rt_sp0 - STACK_WIN rounded up to 8, PLUS 8, so the payload ends 8 below it (m3A_stmt's
      [D + SZ + 8 <= lo]); [LOOP] gets [d + plen + 8 <= lo].  r0 (73f55d70) is in aside-src.

    target_run's implM walk, part 3: the PROLOGUE, from target_run's entry (TPRE) to the loop head TR_LOOP with the
    lo-form invariant TCTXL, over road (A)'s driver allocator (malloc_implA, never NULL) and the copy (memcpy_evtA).
    The loop is a premise here ([LOOP]); part 2 proves it.  The walks are W5D/A's (trinit_contract from tr_xenv,
    tr_pro_empty / tr_pro_copy, tr_copy_walk / tr_copy_ret_walk), used inside implM through implM_evt. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_trpro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_trwalk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_trdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_cost.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_tpre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunA1.
(* r1 (R1 option 2): the judgment at J, its kit, the J-form contracts *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, LOFIT, g_read_stage, TR_EMPTY in *; lia.

Lemma tr_calls_rangeA : forall L c0, 1 <= tr_calls L c0 <= 4.
Proof.
  intros L c0. unfold tr_calls. destruct (L =? 0); [lia|].
  change 3 with (Z.ones 2). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (bv_unsigned c0) (2^2) ltac:(lia)). lia.
Qed.

(** the floor: rt_sp0 - STACK_WIN rounded up to 8 *)
Definition floor8 (x : Z) : Z := 8 * ((x + 7) / 8).
Lemma floor8_spec : forall x, x <= floor8 x <= x + 7 /\ floor8 x mod 8 = 0.
Proof.
  intros x. unfold floor8. split; [| rewrite Z.mul_comm; apply Z_mod_mult].
  pose proof (Z.div_mod (x + 7) 8 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (x + 7) 8 ltac:(lia)) as M. lia.
Qed.

Section Pro.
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

(** road (A)'s driver allocator (A1: RtMSpecA.raw_mallocA / raw_freeA), and the copy *)
Variable ptrD : Type.
Variable rmalloc : Z -> ubsan_halts.Spec.Monad.M PState (option ptrD).
Variable rfree : ptrD -> ubsan_halts.Spec.Monad.M PState unit.
Variable paddr : ptrD -> Z.
Hypothesis MALL : malloc_implA RT ps_so rmalloc paddr.
Hypothesis MCPY : memcpy_evtA RT.

(** the harness model *)
Variable fz : list Z -> ubsan_halts.Spec.Monad.M PState Z.

Definition lopsD : ZTarget.target_ops (ubsan_halts.Spec.Monad.M PState) ptrD := Target.ops rmalloc (fun q => rfree q)
  ps_so set_so_ps.

(** the program from the loop head on: the calls, then the free of the copy (if any), then the result *)
Definition loop_prog (d : list Z) (k : nat) (o : option ptrD) : ubsan_halts.Spec.Monad.M PState Z :=
  ubsan_halts.Spec.Monad.mbind
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.run_calls_g lopsD fz d k 0)
    (fun rc => ubsan_halts.Spec.Monad.mbind (Target.lib_free_opt (fun q => rfree q) o) (fun _ =>
      ubsan_halts.Spec.Monad.mret (if rc =? 0 then 0 else 1))).

Lemma calls_eq : forall L c0b, 0 <= L ->
  Z.land (if 0 <? L then bv_unsigned c0b else 0) 3 + 1 = tr_calls L c0b.
Proof.
  intros L c0b HL. unfold tr_calls. destruct (Z.ltb_spec 0 L) as [H|H].
  - rewrite (proj2 (Z.eqb_neq L 0)) by lia. reflexivity.
  - rewrite (proj2 (Z.eqb_eq L 0)) by lia. reflexivity.
Qed.

(** the loop head's state, as both arms leave it *)
Definition at_loop (Σ1 : rts RT) (usp buf cap plen d owned lo cp : Z) (k : Z) (payload : list byte) (gp : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (ms : machine_state) : Prop :=
  TCTXL RT OUT_rep ERR_rep LIB XENV Σ1 stdout_init usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7
    x0 x1 x2 x3 x4 x5 s6 s7 m1
  /\ exists (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F1 : bvmap 5 word) (fc1 : fcsr0),
     ms = MS (mkR ra' (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 plen) (Z_to_bv 64 d)
                  a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 owned) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH)
                  (Z_to_bv 64 k) (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3' t4' t5' t6')
             F1 (Z_to_bv 64 TR_LOOP) fc1 None m1 (seg_rom asegs).

Theorem tr_proA : forall (Σ : rts RT) (usp buf cap cp L pp plen : Z) (c0b : byte) (payload : list byte)
    (gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (s : PState) (Q : Z -> PState -> machine_state -> Prop),
  TPRE RT OUT_rep ERR_rep XENV LIB Σ usp buf cap cp L pp plen c0b payload c0 c1 c2 c3 c4 c5 c6 c7 m ->
  ps_so s = stdout_init ->
  (forall (Σ1 : rts RT) (d owned lo : Z) (o : option ptrD) (m1 : mem) (s1 : PState) (ms : machine_state),
     at_loop Σ1 usp buf cap plen d owned lo cp (tr_calls L c0b) payload gp c0 c1 c2 c3 c4 c5 c6 c7
       x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 m1 ms ->
     ps_so s1 = stdout_init ->
     (match o with None => plen = 0 /\ owned = 0 | Some q => paddr q = owned /\ 0 < plen end) ->
     d + plen + 8 <= lo ->
     ubsan_halts.Spec.Monad.implM asegs (loop_prog (map bv_unsigned payload) (Z.to_nat (tr_calls L c0b)) o) s1 Q ms) ->
  ubsan_halts.Spec.Monad.implM asegs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.target_run_g lopsD fz (map
    bv_unsigned payload) [if 0 <? L then bv_unsigned c0b else 0]) s Q
    (entry_st (Z_to_bv 64 RET_TR) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1
       (Z_to_bv 64 cp) (Z_to_bv 64 L) (Z_to_bv 64 pp) (Z_to_bv 64 plen) a4 a5 a6 a7 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc e_target_run m).
Proof using AF AF_DRV MALL MCPY OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR CF_DRV.
  intros Σ usp buf cap cp L pp plen c0b payload gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    c0 c1 c2 c3 c4 c5 c6 c7 F fc m s Q HP HS LOOP.
  destruct HP as (ART0 & MI0 & CLX0 & FR0 & ST0 & B16 & ULO & USP0 & SPW & LV & FRS & CR & CAPB & Hcp1 & Hcp2 & HC0 & HL
                  & Hpp1 & Hpp2 & BP & PL & PB & UT0 & VS0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  assert (INB : In (buf, cap) (rt_live RT Σ)) by (rewrite LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m buf cap ART0 INB) as (PR1 & PR2 & PR3).
  pose proof (AF_DRV Σ m ART0) as (_ & _ & GI & _).
  pose proof CLX0 as (_ & _ & X0 & _).
  pose proof (tr_calls_rangeA L c0b) as TCR.
  pose proof XTR as ((TRI & XATX) & XINCB & XRES & INFP).
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (LOE : lo = rt_sp0 RT Σ - ASTK) by reflexivity.
  pose proof (floor8_spec lo) as (FL1 & FL8).
  set (lo' := floor8 lo + 8) in *.
  assert (LOD : lo' = floor8 lo + 8) by reflexivity.
  assert (FL8' : lo' mod 8 = 0).
  { rewrite LOD. replace (floor8 lo + 8) with (floor8 lo + 1 * 8) by lia. rewrite Z_mod_plus_full. exact FL8. }
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  assert (B16' : (usp - 80) mod 16 = 0) by (apply Z.mod_divide; [lia|]; apply Z.mod_divide in B16; [| lia]; destruct B16 as (q & ->); exists (q - 5); lia).
  assert (CSEG : SEGTOP_A <= cp \/ cp + 1 <= 0x10000) by (destruct PR3; [right| left]; lia).
  assert (PLNN : 0 <= plen) by lia.
  assert (CALLS : Z.land (if 0 <? L then bv_unsigned c0b else 0) 3 + 1 = tr_calls L c0b) by (apply calls_eq; lia).
  pose proof (TRI (usp - 80) lo cp L pp plen (Z_to_bv 64 RET_TR) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1 a4 a5 a6 a7 x2 x3 x4 x5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6 F fc m ST0 ltac:(ul) ltac:(ul) B16' ltac:(ul) ltac:(ul) HL ltac:(ul) ltac:(lia) X0 GI MI0) as W0.
  eapply ubsan_halts.Spec.Monad.implM_evt; [exact W0|].
  intros ms0 (ra' & a0' & a1' & a2' & a3' & m1 & -> & MU1 & WM1 & MI1 & TF1 & ST1 & X1 & AT1).
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 80 - 128) ART0); [ul| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [intros Hin; apply Ha; left; ul|].
    apply outside_of_not_in_ranges'. intros Hin. apply Ha. right; left. exact (proj1 (XENV_img _ Hin)). }
  assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1)
    by exact (CLX_xcall OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc LIB_loc IO_img XENV_img stdout_init m m1 _ _ CLX0 MU1 WM1 ltac:(ul) X1).
  assert (AGM1 : agree_on (fun x => usp - 80 <= x < USTACK_TOP) m m1).
  { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. split; [lia|].
    apply outside_of_not_in_ranges'. intros Hin. pose proof (client_static_range _ (proj1 (XENV_img _ Hin))). ul. }
  assert (FR1 : main_frame m1 usp c0 c1 c2 c3 c4 c5 c6 c7).
  { apply (main_frame_agree m m1 usp _ _ _ _ _ _ _ _ FR0); [| exact WM1]. eapply agree_sub; [exact AGM1|]. intros x Hx; cbv beta in *; ul. }
  assert (AGC : forall x, buf <= x < buf + cap -> outside ((usp - 80 - 128, usp - 80) :: XENV_FP) x).
  { intros x Hx. cbn [outside]. split; [ul|]. apply outside_of_not_in_ranges'. intros Hin.
    pose proof (client_static_range _ (proj1 (XENV_img _ Hin))). destruct PR3; ul. }
  assert (HC1 : 0 < L -> bytes_at asegs m1 cp [c0b]).
  { intros HLp. apply (bytes_at_agree asegs m m1 _ _ (HC0 HLp)). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. apply AGC. cbn [length] in Hx. lia. }
  assert (BP1 : bytes_at asegs m1 pp payload).
  { apply (bytes_at_agree asegs m m1 _ _ BP). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. apply AGC. rewrite <- PL in Hx. lia. }
  replace (usp - 80 - 80) with (usp - 160) in ST1 |- * by lia.
  assert (ST1' : stk asegs m1 lo' (usp - 160)) by (apply (stk_split asegs m1 lo lo' (usp - 160) ST1); ul).
  destruct (Z.eq_dec plen 0) as [Z0|NZ].
  - (* the empty payload: no malloc, the static TR_EMPTY *)
    destruct payload as [|b payload]; [| cbn in PL; lia]. cbn [length Z.of_nat] in PL. subst plen.
    pose proof (tr_pro_empty (usp - 160) cp L pp c0b ra' gp (Z_to_bv 64 TP_A) t0 t1 t2 a0' a1' a2' a3' a4 a5 a6 a7 x5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 F fc m1 ltac:(ul) HL CSEG HC1 MI1) as W1.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W1|].
    intros ms1 (a0x & ->).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.target_run_g, lopsD,
      Target.ops. cbn [map zlength length Z.of_nat Z.eqb ZTarget.bind ZTarget.ret].
    apply MonadX.implM_retb. cbv beta iota.
    rewrite CALLS.
    apply (LOOP Σ TR_EMPTY 0 lo' None m1 s); [| exact HS| split; reflexivity| ul].
    split.
    + split; [exact ART1|]. split; [exact MI1|]. split; [exact (CLXN_of_CLX _ _ _ _ _ _ CLX1)|].
      split; [exact FR1|]. split; [exact TF1|]. split; [exact ST1'|].
      split; [ul|]. split; [exact FL8'|]. split; [ul|]. split; [ul|]. split; [exact B16|]. split; [exact UT0|].
      split; [rewrite LV; unfold tr_live; cbn; intros x [Hx|[]]; left; exact Hx|].
      split; [unfold tr_live; cbn; constructor; [intros []| constructor]|].
      split; [exact FRS|]. split; [exact VS0|].
      split; [reflexivity|]. split; [lia|]. split; [apply bytes_at_nil; ul|].
      split; [intros _; split; reflexivity|]. split; [intros Hp; lia| lia].
    + exists ra', t0, t1, t2, a0x, a1', a2', a3', a4, a5, a6, a7, t3, t4, t5, t6, F, fc. reflexivity.
  - (* the payload copy: malloc (road (A)'s allocator, never NULL), then memcpy *)
    pose proof (tr_pro_copy (usp - 160) cp L pp plen c0b ra' gp (Z_to_bv 64 TP_A) t0 t1 t2 a0' a1' a2' a3' a4 a5 a6 a7 x5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 F fc m1 ltac:(ul) HL ltac:(lia) CSEG HC1 MI1) as W1.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W1|].
    intros ms1 ->.
    assert (EU2 : bv_unsigned (Z_to_bv 64 (usp - 160)) = usp - 160) by (apply unsigned_lit; ul).
    assert (ZL : zlength (map bv_unsigned payload) = plen) by (unfold zlength; rewrite length_map; lia).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.target_run_g, lopsD,
      Target.ops. cbn [ZTarget.bind ZTarget.ret ZTarget.lib_malloc ZTarget.lib_free].
    rewrite ZL, (proj2 (Z.eqb_neq plen 0) NZ), CALLS.
    apply MonadX.implM_bind_assoc.
    eapply ubsan_halts.Spec.Monad.implM_bind.
    { apply (MALL Σ (Z_to_bv 64 RET_MALLOC) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen)
               (Z_to_bv 64 pp) (Z_to_bv 64 plen) a1' a2' a3' a4 a5 a6 a7 (Z_to_bv 64 L) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH)
               (Z_to_bv 64 (tr_calls L c0b)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 s plen lo'); try reflexivity.
      - lia.
      - rewrite LV. cbn. unfold LIVE_MAX. lia.
      - destruct (drv_credit_calls CF_DRV cap (rt_credit RT Σ) plen (tr_calls L c0b)) as (G & _ & _); [lia|lia|lia|lia|exact G].
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EU2. split; [exact ST1'|]. unfold RT_STACK. ul.
      - unfold unwind_ok. rewrite EU2, !unsigned_lit by ul. split; [cbn; tauto|]. left. ul. }
    intros r s' ms' (Σ1 & q & m2 & -> & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WR2 & ACC2 & LV1 & FRS1 & SP1 & VS1 & CR1
                     & Pow & Pal & Ptop & SO2).
    apply MonadX.implM_retb. cbv beta iota.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU2 in ST2, PRES2.
    rewrite (ret_pc_even RET_MALLOC) by lia.
    set (owned := paddr q) in *.
    assert (INO : In (owned, plen) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
    assert (INB1 : In (buf, cap) (rt_live RT Σ1)) by (rewrite LV1, LV; right; left; reflexivity).
    assert (DISJ : owned + plen <= buf \/ buf + cap <= owned).
    { apply (af_live_disj RT AF Σ1 m2 owned plen buf cap [] [(buf, cap)] ART2); [rewrite LV1, LV; reflexivity| left; reflexivity]. }
    pose proof (af_live_range RT AF Σ1 m2 owned plen ART2 INO) as (OR1 & OR2 & OR3).
    assert (CLX2 : CLX OUT_rep ERR_rep XENV LIB stdout_init m2)
      by exact (CLX_pres OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img _ m1 m2 _ _ _ CLX1 PRES2 WM2).
    pose proof (agree_stack_pres _ _ _ _ _ PRES2) as AG2.
    assert (BP2 : bytes_at asegs m2 pp payload).
    { apply (bytes_at_agree asegs m1 m2 _ _ BP1). apply (agree_of_pres _ _ _ _ _ _ PRES2). intros x Hx.
      rewrite <- PL in Hx. right; right; left. exists buf, cap. split; [exact INB| lia]. }
    pose proof (tr_copy_walk (usp - 160) owned gp (Z_to_bv 64 TP_A) u0 u1 u2 (Z_to_bv 64 plen) (Z_to_bv 64 pp) b1 b2 b3 b4 b5 b6 b7
                  (Z_to_bv 64 L) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 (tr_calls L c0b)) s6 s7 s8 s9 s10 s11
                  u3 u4 u5 u6 F2 fc m2 ltac:(ul) MI2) as W2.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W2|].
    intros ms3 <-.
    pose proof (MCPY Σ1 (Z_to_bv 64 RET_MEMCPY) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) u0 u1 u2 (Z_to_bv 64 plen)
                  (Z_to_bv 64 pp) (Z_to_bv 64 owned) (Z_to_bv 64 pp) (Z_to_bv 64 plen) b3 b4 b5 b6 b7 (Z_to_bv 64 owned)
                  (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 (tr_calls L c0b)) s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc m2
                  owned pp payload lo' eq_refl eq_refl ltac:(rewrite <- PL; reflexivity) ltac:(ul) ltac:(ul) ltac:(lia) BP2
                  ltac:(rewrite <- PL; exact (checked_src_live RT AF Σ1 m2 _ lo' buf cap pp plen ART2 INB1 ltac:(lia) ltac:(lia)
                                                 ltac:(rewrite SP1; ul)))
                  ltac:(rewrite <- PL; exact (checked_dst_live RT AF Σ1 m2 _ owned plen owned plen ART2 INO ltac:(lia) ltac:(lia) ltac:(lia)))
                  ltac:(rewrite <- PL; lia) ART2 MI2
                  ltac:(unfold call_ok; rewrite EU2, SP1; split; [exact ST2|]; unfold RT_STACK; ul)) as W3.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W3|].
    intros ms4 (m3 & RS3 & (ART3 & MI3 & WM3 & ST3) & PRES3 & BS3).
    destruct RS3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & ->).
    rewrite EU2 in ST3, PRES3. rewrite <- PL in PRES3.
    rewrite (ret_pc_even RET_MEMCPY) by lia.
    assert (CLX3 : CLX OUT_rep ERR_rep XENV LIB stdout_init m3)
      by exact (CLX_pres_ex OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ m2 m3 _ _ _ _ _ CLX2 PRES3 WM3 ltac:(intros x Hx; unfold SEGTOP_A in *; lia)).
    pose proof (agree_stack_pres_ex _ _ _ _ _ _ _ PRES3 ltac:(ul)) as AG3.
    pose proof (tr_copy_ret_walk (usp - 160) owned gp (Z_to_bv 64 TP_A) w0 w1 w2 (Z_to_bv 64 plen) (Z_to_bv 64 pp) (Z_to_bv 64 owned)
                  d1 d2 d3 d4 d5 d6 d7 (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 (tr_calls L c0b)) s6 s7 s8 s9 s10 s11
                  w3 w4 w5 w6 F3 fc m3 MI3) as W4.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W4|].
    intros ms5 <-.
    pose proof (wmono_trans asegs m1 m2 m3 WM2 WM3) as WM13.
    assert (AG13 : agree_on (fun x => usp - 160 <= x < USTACK_TOP) m1 m3).
    { apply (agree_trans _ m1 m2 m3); [eapply agree_sub; [exact AG2|]; intros x Hx; cbv beta in *; lia|].
      eapply agree_sub; [exact AG3|]. intros x Hx; cbv beta in *; lia. }
    apply (LOOP Σ1 owned owned lo' (Some q) m3 s'); [| rewrite SO2; exact HS| split; [reflexivity| lia]| rewrite SP1 in OR2; ul].
    split.
    + split; [exact ART3|]. split; [exact MI3|]. split; [exact (CLXN_of_CLX _ _ _ _ _ _ CLX3)|].
      split; [apply (main_frame_agree m1 m3 usp _ _ _ _ _ _ _ _ FR1); [eapply agree_sub; [exact AG13|]; intros x Hx; cbv beta in *; ul| exact WM13]|].
      split; [apply (tr_frame_agree m1 m3 _ _ _ _ _ _ _ _ _ _ TF1); [eapply agree_sub; [exact AG13|]; intros x Hx; cbv beta in *; lia| exact WM13]|].
      split; [exact ST3|].
      split; [rewrite SP1; ul|]. split; [exact FL8'|]. split; [ul|]. split; [ul|]. split; [exact B16|]. split; [exact UT0|].
      split; [rewrite LV1, LV; unfold tr_live; rewrite (proj2 (Z.eqb_neq plen 0) NZ); cbn; intros x Hx; exact Hx|].
      split; [unfold tr_live; rewrite (proj2 (Z.eqb_neq plen 0) NZ); cbn; constructor; [intros [E|[]]; injection E as E1 E2; lia| constructor; [intros []| constructor]]|].
      split; [rewrite FRS1; exact FRS|]. split; [rewrite VS1; exact VS0|].
      split; [exact PL|]. split; [lia|]. split; [exact BS3|].
      split; [intros Hp; lia|]. split; [intros _; reflexivity| lia].
    + exists (Z_to_bv 64 RET_MEMCPY), w0, w1, w2, (Z_to_bv 64 owned), d1, d2, d3, d4, d5, d6, d7, w3, w4, w5, w6, F3, fc. reflexivity.
Qed.

(** ** r1 (R1 option 2,             ): the prologue at J.  tr_proA's proof with ImplJAProofs' kit; MALLOC its
    DrvContractsJ form (the post's runtime state is the ghost) *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MALLJ : malloc_implJ step nexit silent MR RT ps_so rmalloc paddr.
Local Notation JMs := (JM step nexit silent MR RT (St := PState)).

Theorem tr_proJ : forall (Σ : rts RT) (usp buf cap cp L pp plen : Z) (c0b : byte) (payload : list byte)
    (gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (s : PState) (Q : Z -> PState -> rts RT -> machine_state -> Prop),
  TPRE RT OUT_rep ERR_rep XENV LIB Σ usp buf cap cp L pp plen c0b payload c0 c1 c2 c3 c4 c5 c6 c7 m ->
  ps_so s = stdout_init ->
  (forall (Σ1 : rts RT) (d owned lo : Z) (o : option ptrD) (m1 : mem) (s1 : PState) (ms : machine_state),
     at_loop Σ1 usp buf cap plen d owned lo cp (tr_calls L c0b) payload gp c0 c1 c2 c3 c4 c5 c6 c7
       x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 m1 ms ->
     ps_so s1 = stdout_init ->
     (match o with None => plen = 0 /\ owned = 0 | Some q => paddr q = owned /\ 0 < plen end) ->
     d + plen + 8 <= lo ->
     (* r2 (                 , kfix-f1-r2, F3): TLOOP's credit and live room at the loop head (W5D/A/D_trdefs
        l.208-209), from TPRE's credit and live list, the copy's malloc and CF_DRV (D_cost.drv_credit_calls) *)
     tr_calls L c0b * FUZZ_COST <= rt_credit RT Σ1 ->
     Z.of_nat (length (rt_live RT Σ1)) + FUZZ_LEAK * tr_calls L c0b <= 10 ->
     JMs (loop_prog (map bv_unsigned payload) (Z.to_nat (tr_calls L c0b)) o) s1 Q Σ1 ms) ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.target_run_g lopsD fz (map
    bv_unsigned payload) [if 0 <? L then bv_unsigned c0b else 0]) s Q Σ
    (entry_st (Z_to_bv 64 RET_TR) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1
       (Z_to_bv 64 cp) (Z_to_bv 64 L) (Z_to_bv 64 pp) (Z_to_bv 64 plen) a4 a5 a6 a7 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc e_target_run m).
Proof using AF AF_DRV MALLJ MR_mat MCPY OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR CF_DRV.
  intros Σ usp buf cap cp L pp plen c0b payload gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    c0 c1 c2 c3 c4 c5 c6 c7 F fc m s Q HP HS LOOP.
  destruct HP as (ART0 & MI0 & CLX0 & FR0 & ST0 & B16 & ULO & USP0 & SPW & LV & FRS & CR & CAPB & Hcp1 & Hcp2 & HC0 & HL
                  & Hpp1 & Hpp2 & BP & PL & PB & UT0 & VS0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  assert (INB : In (buf, cap) (rt_live RT Σ)) by (rewrite LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m buf cap ART0 INB) as (PR1 & PR2 & PR3).
  pose proof (AF_DRV Σ m ART0) as (_ & _ & GI & _).
  pose proof CLX0 as (_ & _ & X0 & _).
  pose proof (tr_calls_rangeA L c0b) as TCR.
  pose proof XTR as ((TRI & XATX) & XINCB & XRES & INFP).
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (LOE : lo = rt_sp0 RT Σ - ASTK) by reflexivity.
  pose proof (floor8_spec lo) as (FL1 & FL8).
  set (lo' := floor8 lo + 8) in *.
  assert (LOD : lo' = floor8 lo + 8) by reflexivity.
  assert (FL8' : lo' mod 8 = 0).
  { rewrite LOD. replace (floor8 lo + 8) with (floor8 lo + 1 * 8) by lia. rewrite Z_mod_plus_full. exact FL8. }
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  assert (B16' : (usp - 80) mod 16 = 0) by (apply Z.mod_divide; [lia|]; apply Z.mod_divide in B16; [| lia]; destruct B16 as (q & ->); exists (q - 5); lia).
  assert (CSEG : SEGTOP_A <= cp \/ cp + 1 <= 0x10000) by (destruct PR3; [right| left]; lia).
  assert (PLNN : 0 <= plen) by lia.
  assert (CALLS : Z.land (if 0 <? L then bv_unsigned c0b else 0) 3 + 1 = tr_calls L c0b) by (apply calls_eq; lia).
  pose proof (TRI (usp - 80) lo cp L pp plen (Z_to_bv 64 RET_TR) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1 a4 a5 a6 a7 x2 x3 x4 x5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6 F fc m ST0 ltac:(ul) ltac:(ul) B16' ltac:(ul) ltac:(ul) HL ltac:(ul) ltac:(lia) X0 GI MI0) as W0.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W0|].
  intros ms0 (ra' & a0' & a1' & a2' & a3' & m1 & -> & MU1 & WM1 & MI1 & TF1 & ST1 & X1 & AT1).
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 80 - 128) ART0); [ul| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [intros Hin; apply Ha; left; ul|].
    apply outside_of_not_in_ranges'. intros Hin. apply Ha. right; left. exact (proj1 (XENV_img _ Hin)). }
  assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1)
    by exact (CLX_xcall OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc LIB_loc IO_img XENV_img stdout_init m m1 _ _ CLX0 MU1 WM1 ltac:(ul) X1).
  assert (AGM1 : agree_on (fun x => usp - 80 <= x < USTACK_TOP) m m1).
  { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. split; [lia|].
    apply outside_of_not_in_ranges'. intros Hin. pose proof (client_static_range _ (proj1 (XENV_img _ Hin))). ul. }
  assert (FR1 : main_frame m1 usp c0 c1 c2 c3 c4 c5 c6 c7).
  { apply (main_frame_agree m m1 usp _ _ _ _ _ _ _ _ FR0); [| exact WM1]. eapply agree_sub; [exact AGM1|]. intros x Hx; cbv beta in *; ul. }
  assert (AGC : forall x, buf <= x < buf + cap -> outside ((usp - 80 - 128, usp - 80) :: XENV_FP) x).
  { intros x Hx. cbn [outside]. split; [ul|]. apply outside_of_not_in_ranges'. intros Hin.
    pose proof (client_static_range _ (proj1 (XENV_img _ Hin))). destruct PR3; ul. }
  assert (HC1 : 0 < L -> bytes_at asegs m1 cp [c0b]).
  { intros HLp. apply (bytes_at_agree asegs m m1 _ _ (HC0 HLp)). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. apply AGC. cbn [length] in Hx. lia. }
  assert (BP1 : bytes_at asegs m1 pp payload).
  { apply (bytes_at_agree asegs m m1 _ _ BP). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. apply AGC. rewrite <- PL in Hx. lia. }
  replace (usp - 80 - 80) with (usp - 160) in ST1 |- * by lia.
  assert (ST1' : stk asegs m1 lo' (usp - 160)) by (apply (stk_split asegs m1 lo lo' (usp - 160) ST1); ul).
  destruct (Z.eq_dec plen 0) as [Z0|NZ].
  - (* the empty payload: no malloc, the static TR_EMPTY *)
    destruct payload as [|b payload]; [| cbn in PL; lia]. cbn [length Z.of_nat] in PL. subst plen.
    pose proof (tr_pro_empty (usp - 160) cp L pp c0b ra' gp (Z_to_bv 64 TP_A) t0 t1 t2 a0' a1' a2' a3' a4 a5 a6 a7 x5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 F fc m1 ltac:(ul) HL CSEG HC1 MI1) as W1.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W1|].
    intros ms1 (a0x & ->).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.target_run_g, lopsD,
      Target.ops. cbn [map zlength length Z.of_nat Z.eqb ZTarget.bind ZTarget.ret].
    apply JM_retb. cbv beta iota.
    rewrite CALLS.
    apply (LOOP Σ TR_EMPTY 0 lo' None m1 s); [| exact HS| split; reflexivity| ul| |].
    2: { destruct (drv_credit_calls CF_DRV cap (rt_credit RT Σ) 0 (tr_calls L c0b)) as (_ & _ & G3);
         [lia| exact CR| lia| lia| exact G3]. }
    2: { rewrite LV. cbn [length Z.of_nat]. unfold FUZZ_LEAK. lia. }
    split.
    + split; [exact ART1|]. split; [exact MI1|]. split; [exact (CLXN_of_CLX _ _ _ _ _ _ CLX1)|].
      split; [exact FR1|]. split; [exact TF1|]. split; [exact ST1'|].
      split; [ul|]. split; [exact FL8'|]. split; [ul|]. split; [ul|]. split; [exact B16|]. split; [exact UT0|].
      split; [rewrite LV; unfold tr_live; cbn; intros x [Hx|[]]; left; exact Hx|].
      split; [unfold tr_live; cbn; constructor; [intros []| constructor]|].
      split; [exact FRS|]. split; [exact VS0|].
      split; [reflexivity|]. split; [lia|]. split; [apply bytes_at_nil; ul|].
      split; [intros _; split; reflexivity|]. split; [intros Hp; lia| lia].
    + exists ra', t0, t1, t2, a0x, a1', a2', a3', a4, a5, a6, a7, t3, t4, t5, t6, F, fc. reflexivity.
  - (* the payload copy: malloc (road (A)'s allocator, never NULL), then memcpy *)
    pose proof (tr_pro_copy (usp - 160) cp L pp plen c0b ra' gp (Z_to_bv 64 TP_A) t0 t1 t2 a0' a1' a2' a3' a4 a5 a6 a7 x5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 F fc m1 ltac:(ul) HL ltac:(lia) CSEG HC1 MI1) as W1.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W1|].
    intros ms1 ->.
    assert (EU2 : bv_unsigned (Z_to_bv 64 (usp - 160)) = usp - 160) by (apply unsigned_lit; ul).
    assert (ZL : zlength (map bv_unsigned payload) = plen) by (unfold zlength; rewrite length_map; lia).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.target_run_g, lopsD,
      Target.ops. cbn [ZTarget.bind ZTarget.ret ZTarget.lib_malloc ZTarget.lib_free].
    rewrite ZL, (proj2 (Z.eqb_neq plen 0) NZ), CALLS.
    apply JM_bind_assoc.
    eapply JM_bind.
    { apply (MALLJ Σ (Z_to_bv 64 RET_MALLOC) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen)
               (Z_to_bv 64 pp) (Z_to_bv 64 plen) a1' a2' a3' a4 a5 a6 a7 (Z_to_bv 64 L) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH)
               (Z_to_bv 64 (tr_calls L c0b)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 s plen lo'); try reflexivity.
      - lia.
      - rewrite LV. cbn. unfold LIVE_MAX. lia.
      - destruct (drv_credit_calls CF_DRV cap (rt_credit RT Σ) plen (tr_calls L c0b)) as (G & _ & _); [lia|lia|lia|lia|exact G].
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EU2. split; [exact ST1'|]. unfold RT_STACK. ul.
      - unfold unwind_ok. rewrite EU2, !unsigned_lit by ul. split; [cbn; tauto|]. left. ul. }
    intros r s' Σ1 ms' (q & m2 & -> & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WR2 & ACC2 & LV1 & FRS1 & SP1 & VS1 & CR1
                     & Pow & Pal & Ptop & SO2).
    apply JM_retb. cbv beta iota.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU2 in ST2, PRES2.
    rewrite (ret_pc_even RET_MALLOC) by lia.
    set (owned := paddr q) in *.
    assert (INO : In (owned, plen) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
    assert (INB1 : In (buf, cap) (rt_live RT Σ1)) by (rewrite LV1, LV; right; left; reflexivity).
    assert (DISJ : owned + plen <= buf \/ buf + cap <= owned).
    { apply (af_live_disj RT AF Σ1 m2 owned plen buf cap [] [(buf, cap)] ART2); [rewrite LV1, LV; reflexivity| left; reflexivity]. }
    pose proof (af_live_range RT AF Σ1 m2 owned plen ART2 INO) as (OR1 & OR2 & OR3).
    assert (CLX2 : CLX OUT_rep ERR_rep XENV LIB stdout_init m2)
      by exact (CLX_pres OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img _ m1 m2 _ _ _ CLX1 PRES2 WM2).
    pose proof (agree_stack_pres _ _ _ _ _ PRES2) as AG2.
    assert (BP2 : bytes_at asegs m2 pp payload).
    { apply (bytes_at_agree asegs m1 m2 _ _ BP1). apply (agree_of_pres _ _ _ _ _ _ PRES2). intros x Hx.
      rewrite <- PL in Hx. right; right; left. exists buf, cap. split; [exact INB| lia]. }
    pose proof (tr_copy_walk (usp - 160) owned gp (Z_to_bv 64 TP_A) u0 u1 u2 (Z_to_bv 64 plen) (Z_to_bv 64 pp) b1 b2 b3 b4 b5 b6 b7
                  (Z_to_bv 64 L) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 (tr_calls L c0b)) s6 s7 s8 s9 s10 s11
                  u3 u4 u5 u6 F2 fc m2 ltac:(ul) MI2) as W2.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W2|].
    intros ms3 <-.
    pose proof (MCPY Σ1 (Z_to_bv 64 RET_MEMCPY) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) u0 u1 u2 (Z_to_bv 64 plen)
                  (Z_to_bv 64 pp) (Z_to_bv 64 owned) (Z_to_bv 64 pp) (Z_to_bv 64 plen) b3 b4 b5 b6 b7 (Z_to_bv 64 owned)
                  (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 (tr_calls L c0b)) s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc m2
                  owned pp payload lo' eq_refl eq_refl ltac:(rewrite <- PL; reflexivity) ltac:(ul) ltac:(ul) ltac:(lia) BP2
                  ltac:(rewrite <- PL; exact (checked_src_live RT AF Σ1 m2 _ lo' buf cap pp plen ART2 INB1 ltac:(lia) ltac:(lia)
                                                 ltac:(rewrite SP1; ul)))
                  ltac:(rewrite <- PL; exact (checked_dst_live RT AF Σ1 m2 _ owned plen owned plen ART2 INO ltac:(lia) ltac:(lia) ltac:(lia)))
                  ltac:(rewrite <- PL; lia) ART2 MI2
                  ltac:(unfold call_ok; rewrite EU2, SP1; split; [exact ST2|]; unfold RT_STACK; ul)) as W3.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W3|].
    intros ms4 (m3 & RS3 & (ART3 & MI3 & WM3 & ST3) & PRES3 & BS3).
    destruct RS3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & ->).
    rewrite EU2 in ST3, PRES3. rewrite <- PL in PRES3.
    rewrite (ret_pc_even RET_MEMCPY) by lia.
    assert (CLX3 : CLX OUT_rep ERR_rep XENV LIB stdout_init m3)
      by exact (CLX_pres_ex OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ m2 m3 _ _ _ _ _ CLX2 PRES3 WM3 ltac:(intros x Hx; unfold SEGTOP_A in *; lia)).
    pose proof (agree_stack_pres_ex _ _ _ _ _ _ _ PRES3 ltac:(ul)) as AG3.
    pose proof (tr_copy_ret_walk (usp - 160) owned gp (Z_to_bv 64 TP_A) w0 w1 w2 (Z_to_bv 64 plen) (Z_to_bv 64 pp) (Z_to_bv 64 owned)
                  d1 d2 d3 d4 d5 d6 d7 (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 (tr_calls L c0b)) s6 s7 s8 s9 s10 s11
                  w3 w4 w5 w6 F3 fc m3 MI3) as W4.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W4|].
    intros ms5 <-.
    pose proof (wmono_trans asegs m1 m2 m3 WM2 WM3) as WM13.
    assert (AG13 : agree_on (fun x => usp - 160 <= x < USTACK_TOP) m1 m3).
    { apply (agree_trans _ m1 m2 m3); [eapply agree_sub; [exact AG2|]; intros x Hx; cbv beta in *; lia|].
      eapply agree_sub; [exact AG3|]. intros x Hx; cbv beta in *; lia. }
    apply (LOOP Σ1 owned owned lo' (Some q) m3 s'); [| rewrite SO2; exact HS| split; [reflexivity| lia]| rewrite SP1 in OR2; ul| |].
    2: { rewrite CR1. destruct (drv_credit_calls CF_DRV cap (rt_credit RT Σ) plen (tr_calls L c0b)) as (_ & G2 & _);
         [lia| exact CR| lia| lia| exact G2]. }
    2: { rewrite LV1, LV. cbn [length Z.of_nat]. unfold FUZZ_LEAK. lia. }
    split.
    + split; [exact ART3|]. split; [exact MI3|]. split; [exact (CLXN_of_CLX _ _ _ _ _ _ CLX3)|].
      split; [apply (main_frame_agree m1 m3 usp _ _ _ _ _ _ _ _ FR1); [eapply agree_sub; [exact AG13|]; intros x Hx; cbv beta in *; ul| exact WM13]|].
      split; [apply (tr_frame_agree m1 m3 _ _ _ _ _ _ _ _ _ _ TF1); [eapply agree_sub; [exact AG13|]; intros x Hx; cbv beta in *; lia| exact WM13]|].
      split; [exact ST3|].
      split; [rewrite SP1; ul|]. split; [exact FL8'|]. split; [ul|]. split; [ul|]. split; [exact B16|]. split; [exact UT0|].
      split; [rewrite LV1, LV; unfold tr_live; rewrite (proj2 (Z.eqb_neq plen 0) NZ); cbn; intros x Hx; exact Hx|].
      split; [unfold tr_live; rewrite (proj2 (Z.eqb_neq plen 0) NZ); cbn; constructor; [intros [E|[]]; injection E as E1 E2; lia| constructor; [intros []| constructor]]|].
      split; [rewrite FRS1; exact FRS|]. split; [rewrite VS1; exact VS0|].
      split; [exact PL|]. split; [lia|]. split; [exact BS3|].
      split; [intros Hp; lia|]. split; [intros _; reflexivity| lia].
    + exists (Z_to_bv 64 RET_MEMCPY), w0, w1, w2, (Z_to_bv 64 owned), d1, d2, d3, d4, d5, d6, d7, w3, w4, w5, w6, F3, fc. reflexivity.
Qed.

End Pro.
