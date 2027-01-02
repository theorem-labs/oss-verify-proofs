(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_rt_plan_chainB3 — NEW (       ,           ; the RT-both harness chain merge,           s1): the
      inflate steps' loop head on the both image ([iinvB]), the last deflate round ([pcb_dlast]: the round, segment
      4i2, rt_u8 for the ni byte, segment 5) and the inflate loop round ([pcb_iloop]: the round at the inflate table,
      then segment 6x). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init
  Core.ZL2W.U_inflate_call Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan
  Core.ZL2W.U_rt_settings_decode Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16 AsanUbsan.ZL2W.UB_rt_cur
  AsanUbsan.ZL2W.UB_rt_alloc AsanUbsan.ZL2W.UB_rt_piece AsanUbsan.ZL2W.UB_rt_entry_plan
  AsanUbsan.ZL2W.UB_rt_plan_chainB0 AsanUbsan.ZL2W.UB_rt_plan_chainB1 AsanUbsan.ZL2W.UB_rt_plan_chainB2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac clear_disj3 := repeat match goal with H : _ \/ _ |- _ => clear H end.
Ltac ldj3 := ldj.

Lemma steps_of_0 : forall fl c, steps_of 0 fl c = ([], c).
Proof. reflexivity. Qed.

(** ** The inflate steps' loop head *)

(** at the call of step [J]'s first rt_piece: the registers as segments 5 / 6x leave them (v6: s4 = &i[J].flush; s2 / s10 carried), the
    cursor, the plan's settings / mode / nd / ni cells and its eight deflate steps from the input's prefix, inflate
    steps [0, J) written and equal to the first [J] of [steps_of 8 iflush_of c5], the rest unwritten, the take-out slot
    untouched; the writes since m0 inside WRB *)
Definition iinvB (gp tp s2 s10 : word) (Fr : bvmap 5 word) (fc : bv 32) (lo SP0 S1 FB FK SP D SZ : Z) (m0 : mem)
    (bs : list byte) (J : nat) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte)
         (st : rt_settings) (mb bd : Z) (c3 : list Z) (ds : list rt_step) (c4 : list Z) (bi : Z) (c5 : list Z)
         (done : list rt_step),
    ms = MS (mkR (wz lfb_ret_i1) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz 65536) a2 a3 a4 a5 a6 a7
                 s2 (wz (shad FB)) (wz (FB + 1328 + 24 * Z.of_nat J)) (wz (8 - Z.of_nat J)) (wz 205) (wz SHB) (wz lfb_itab) (wz (-1 - lfb_itab)) s10 (wz FB) t3 t4 t5 t6)
           Fr (wz rtb_piece_entry) fc None m (seg_rom psegs)
    /\ (J <= 7)%nat
    /\ curB m S1 P N rest /\ D <= P /\ P + N = D + SZ
    /\ pfx (map (fun b => bv_unsigned b) bs) st mb bd c3
    /\ steps_of RT_STEPS dflush_of c3 = (ds, c4)
    /\ rd8 c4 = (bi, c5)
    /\ steps_of RT_STEPS iflush_of c5
       = (done ++ fst (steps_of (8 - J) iflush_of (map (fun b => bv_unsigned b) rest)),
          snd (steps_of (8 - J) iflush_of (map (fun b => bv_unsigned b) rest)))
    /\ length done = J
    /\ rw_cells psegs m (FB + 1072) (settings_cells st)
    /\ rw_cells psegs m (FB + 1100) [C4 (wz (lfb_fm mb)); C4 (wz (lfb_fl mb)); C4 (wz (lfb_n8 bd)); C4 (wz (lfb_n8 bi))]
    /\ (forall k, (0 <= k < 8)%nat -> rw_cells psegs m (FB + 1120 + 24 * Z.of_nat k) (step_cells (nth k ds dflt_step)))
    /\ (forall k, (0 <= k < J)%nat ->
          rw_cells psegs m (FB + 1312 + 24 * Z.of_nat k) (step_cells (nth k done dflt_step)))
    /\ (forall k, (J <= k < 8)%nat -> slot_junk m (FB + 1312 + 24 * Z.of_nat k))
    /\ rw_cells psegs m (S1 + 64) [C8 (wz (-1 - (FB + 1120))); C8 (wz (FB + 1120))]
    /\ (exists xo : word, rw_cells psegs m (S1 + 128) [C8 xo])
    /\ munch (WRB S1 FB SP) m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

(** ** The last deflate round: the round, segment 4i2 (d[7].flush), rt_u8 (the ni byte), segment 5 *)
Theorem pcb_dlast : forall (gp tp s2 s10 : word) (Fr : bvmap 5 word) (fc : bv 32) (lo SP0 S1 FB FK SP D SZ : Z)
    (m0 : mem) (bs : list byte) (ms : machine_state),
  keepB m0 lo SP0 S1 FB FK SP D SZ bs ->
  rw_cells psegs m0 (S1 + 88) [C8 (wz (FB + 1072))] ->
  dinvB gp tp s2 s10 Fr fc lo SP0 S1 FB FK SP D SZ m0 bs 7 ms ->
  evt psegs (iinvB gp tp s2 s10 Fr fc lo SP0 S1 FB FK SP D SZ m0 bs 0) ms.
Proof.
  intros until ms. intros KP L88 INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   done & -> & HK7 & CB & HDP & HPN & PF & STEPS & LD & SET & PL & DONE & JUNK & C64 & IT & MU & WM & MI).
  pose proof (fdjB m0 lo SP0 S1 FB FK SP D SZ bs KP) as FDJ.
  pose proof KP as (C0 & SH & L & AD & AI & AS & DAT0 & LENB & HD & HSZ & HDL & AC0 & FAP).
  pose proof (geoB m0 lo SP0 S1 FB FK SP C0 L) as G.
  destruct G as (GS1 & GS2 & GS3 & GS4 & GS5 & GS6 & GR & GF & GFM & GF0 & GSF & GSO & GDY & GFA & GLO & GSP).
  pose proof (geoB_fr m0 lo SP0 S1 FB FK SP C0 L) as (GR1 & GR2).
  assert (SHL : forall x k, 0 <= x -> 0 <= k -> x + 8 * k < SP0 -> shad x + k < lo).
  { intros x k X0 K0 XK. rewrite <- pca_shad_add8. apply SH. lia. }
  assert (SHC : forall P, 0 <= P -> P + 8 <= lo -> shad P + 2 <= lo).
  { intros P0 HP0 HP1. pose proof (SHL P0 1 ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
  assert (SHC136 : shad (S1 + 136) + 2 <= lo).
  { replace (S1 + 136) with (S1 + 128 + 8 * 1) by lia. rewrite pca_shad_add8. lia. }
  assert (CM8 : (S1 + 136) mod 8 = 0) by (clear_disj3; Z.div_mod_to_equations; lia).
  clear GR GF GFA FAP.
  hide FDJ. hide GR1. hide GR2.
  change (Z.of_nat 7) with 7 in *.
  (* step 7's slot *)
  destruct (sj_parts m (FB + 1120 + 24 * 7) (JUNK 7%nat ltac:(lia))) as (xin & xout & xfl & SIN & SOUT).
  change [C8 xout; C4 xfl] with ([C8 xout] ++ [C4 xfl]) in SOUT. apply rwc_app in SOUT.
  destruct SOUT as [SOUT SFL]. cbn [cells_size csize] in SFL.
  assert (SL : rw_cells psegs m (FB + 1136 + 24 * 7 + -16) [C8 xin; C8 xout]).
  { change [C8 xin; C8 xout] with ([C8 xin] ++ [C8 xout]).
    apply (rwc_join _ _ (FB + 1136 + 24 * 7 + -8));
      [eapply rwc_eq; [exact SIN| lia]| eapply rwc_eq; [exact SOUT| lia]| cbn [cells_size csize]; lia]. }
  eapply evt_cut.
  { apply (pcb_round lfb_ret_d1 lfb_ret_d2 lfb_ret_u3 lfb_dtab 1136 gp tp s2 s10 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc
             lo SP0 S1 FB FK SP D SZ m0 m bs 7 P N rest xin xout mid1_d mid2_d);
      first [ reflexivity | assumption | (unfold lfb_ret_d1, lfb_ret_d2, lfb_ret_u3; lia) | ldj3 ]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & b &
              -> & Eb & VS & CB1 & MU1 & WM1 & MI1).
  assert (MW1 : munch (WRB S1 FB SP) m0 m1).
  { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU1]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m0 m m1 WM WM1) as WW1.
  destruct (keep_now m0 m1 lo SP0 S1 FB FK SP D SZ bs KP MW1 WW1 MI1) as (CX1 & AD1 & _ & _ & _ & _).
  (* segment 4i2: d[7].flush, on to rt_u8 (the ni byte) *)
  assert (SFL1 : rw_cells psegs m1 (FB + 1136 + 24 * 7) [C4 xfl]).
  { eapply rw_cells_transport; [eapply rwc_eq; [exact SFL| lia]| exact MU1| exact WM1|].
    cbn [disjoint_from cells_size csize]; repeat split; ldj3. }
  pose proof lfb_s4i2_proof as S4i2. unfold lfb_s4i2_stmt in S4i2.
  change (8 - 7) with 1.
  eapply evt_cut.
  { apply (S4i2 (wz lfb_ret_u3) gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 s10 t3' t4' t5' t6' Fr fc m1
             lo SP0 S1 FB FK SP (FB + 1136 + 24 * 7) b xfl);
      first [ reflexivity | assumption
            | (eapply acc_sub; [exact AD1| pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)); lia
                               | pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)); unfold lfb_dtab; lia])
            | ldj3 ]. }
  intros ms2 (a1v & a2v & m2 & -> & FL2 & MU2 & WM2 & MI2).
  pose proof CB1 as (CUR1 & DAT1 & LEN1 & HP1 & HN1).
  set (P1 := P + Z.min N 3 + Z.min (N - Z.min N 3) 3 + Z.min (N - Z.min N 3 - Z.min (N - Z.min N 3) 3) 1) in *.
  set (N1 := N - Z.min N 3 - Z.min (N - Z.min N 3) 3 - Z.min (N - Z.min N 3 - Z.min (N - Z.min N 3) 3) 1) in *.
  assert (EP1 : P1 = P + Z.min N 3 + Z.min (N - Z.min N 3) 3 + Z.min (N - Z.min N 3 - Z.min (N - Z.min N 3) 3) 1)
    by reflexivity.
  assert (EN1 : N1 = N - Z.min N 3 - Z.min (N - Z.min N 3) 3 - Z.min (N - Z.min N 3 - Z.min (N - Z.min N 3) 3) 1)
    by reflexivity.
  set (r1 := skipn 1 (skipn 3 (skipn 3 rest))) in *.
  assert (MW2 : munch (WRB S1 FB SP) m0 m2).
  { eapply munch_trans; [exact MW1|]. eapply munch_weaken; [| exact MU2]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m0 m1 m2 WW1 WM2) as WW2.
  destruct (keep_now m0 m2 lo SP0 S1 FB FK SP D SZ bs KP MW2 WW2 MI2) as (CX2 & _ & _ & _ & _ & AC2).
  pose proof CX2 as (_ & _ & _ & _ & _ & _ & _ & ST2 & _ & _ & _ & _ & _ & SC2 & ZZ2 & _).
  assert (ZC2 : zshR psegs m2 (S1 + 136) 2).
  { replace (S1 + 136) with (S1 + 128 + 8) by lia. apply zshR_tail. exact ZZ2. }
  (* rt_u8: the ni byte *)
  assert (CUR2 : rw_cells psegs m2 (S1 + 136) [C8 (wz P1); C8 (wz N1)]).
  { eapply rw_cells_transport; [exact CUR1| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize].
    repeat split; ldj3. }
  assert (DAT2 : ro_cells psegs m2 P1 (map C1 r1)).
  { eapply ro_cells_transport; [exact DAT1| exact MU2|]. rewrite cs_c1, LEN1, Z2Nat.id by lia.
    cbn [disjoint_from]; repeat split; ldj3. }
  destruct (cur_cut m2 P1 N1 r1 1 DAT2 LEN1 HN1) as (DB2 & LB2 & DR2 & LR2).
  change (Z.of_nat 1) with 1 in LB2, DR2, LR2.
  assert (SHP2 : shad P1 + 2 <= lo) by (apply SHC; lia).
  eapply evt_cut.
  { apply (rtb_u8c_spec (wz lfb_ret_u4) gp tp t0' t1' t2' (wz SP0) (wz S1) a1v a2v a3' a4' a5' a6' a7'
             s2 (wz (shad FB)) (wz (FB + 1136 + 24 * 7 + 24)) (wz 0) (wz 205) (wz SHB) (wz lfb_dtab) (wz (-1 - lfb_dtab)) s10 (wz FB) t3' t4' t5' t6' Fr fc m2 SP lo (S1 + 136) P1 N1 (firstn 1 r1));
      first [ reflexivity | assumption | (eapply acc_sub; [exact AC2| ldj3| ldj3]) | ldj3 | (intros; ldj3) ]. }
  intros ms3 (a1u & a2u & a3u & a4u & a5u & a6u & a7u & m3 & -> & MU3 & WM3 & MI3 & ST3 & CUR3).
  rewrite ret_pc_even by (unfold lfb_ret_u4; first [lia| reflexivity]).
  destruct (u8_byte (firstn 1 r1)) as [b2 Eb2]. rewrite Eb2.
  assert (MW3 : munch (WRB S1 FB SP) m0 m3).
  { eapply munch_trans; [exact MW2|]. eapply munch_weaken; [| exact MU3]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m0 m2 m3 WW2 WM3) as WW3.
  destruct (keep_now m0 m3 lo SP0 S1 FB FK SP D SZ bs KP MW3 WW3 MI3) as (CX3 & _ & _ & _ & _ & _).
  (* segment 5: ni stored, the inflate loop starts *)
  assert (C88 : rw_cells psegs m3 (S1 + 88) [C8 (wz (FB + 1072))]).
  { eapply rw_cells_transport; [exact L88| exact MW3| exact WW3|]. unfold WRB.
    cbn [disjoint_from cells_size csize]; repeat split; ldj3. }
  destruct IT as ((xni & FNI) & ISL & (xo & XO)).
  set (Wd := [(SP - 64, SP); (S1 + 136, S1 + 152); (FB + 1136 + 24 * 7 + -16, FB + 1136 + 24 * 7 + 4)]).
  assert (MD3 : munch Wd m m3).
  { eapply munch_trans; [eapply munch_trans; [eapply munch_weaken; [| exact MU1]; unfold Wd; sfp|]|].
    - eapply munch_weaken; [| exact MU2]. unfold Wd; sfp.
    - eapply munch_weaken; [| exact MU3]. unfold Wd; sfp. }
  pose proof (wmono_trans psegs m m2 m3 (wmono_trans psegs m m1 m2 WM1 WM2) WM3) as WD3.
  assert (XD : forall A cs, rw_cells psegs m A cs -> disjoint_from Wd A (Z.of_nat (cells_size cs)) ->
                 rw_cells psegs m3 A cs)
    by (intros A cs H Dj; eapply rw_cells_transport; [exact H| exact MD3| exact WD3| exact Dj]).
  assert (FNI3 : rw_cells psegs m3 (FB + 1112) [C4 xni]).
  { apply XD; [exact FNI| unfold Wd; cbn [disjoint_from cells_size csize]; repeat split; ldj3]. }
  pose proof lfb_s5_proof as S5. unfold lfb_s5_stmt in S5.
  eapply evt_cut; [eapply S5; [exact CX3| exact C88| exact FNI3]|].
  intros ms4 (m4 & -> & FN4 & MU4 & WM4 & MI4).
  apply evt_done.
  assert (MW4 : munch (WRB S1 FB SP) m0 m4).
  { eapply munch_trans; [exact MW3|]. eapply munch_weaken; [| exact MU4]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m0 m3 m4 WW3 WM4) as WW4.
  set (We := Wd ++ [(FB + 1112, FB + 1116)]).
  assert (ME4 : munch We m m4).
  { eapply munch_trans; [eapply munch_weaken; [| exact MD3]; unfold We, Wd; cbn [app]; sfp|].
    eapply munch_weaken; [| exact MU4]. unfold We, Wd; cbn [app]; sfp. }
  pose proof (wmono_trans psegs m m3 m4 WD3 WM4) as WE4.
  assert (XE : forall A cs, rw_cells psegs m A cs -> disjoint_from We A (Z.of_nat (cells_size cs)) ->
                 rw_cells psegs m4 A cs)
    by (intros A cs H Dj; eapply rw_cells_transport; [exact H| exact ME4| exact WE4| exact Dj]).
  unfold iinvB.
  set (stp := mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                     (dflush_of (bv_unsigned b))).
  change (Z.of_nat 0) with 0. rewrite Z.mul_0_r, Z.add_0_r, Z.sub_0_r.
  exists t0', t1', t2', (wz (FB + 1072)), a3u, a4u, a5u, a6u, a7u, t3', t4', t5', t6', m4,
    (P1 + Z.min N1 1), (N1 - Z.min N1 1), (skipn 1 r1), st, mb, bd, c3, (done ++ [stp]),
    (map (fun b => bv_unsigned b) r1), (bv_unsigned b2), (map (fun b => bv_unsigned b) (skipn 1 r1)), [].
  split; [reflexivity|].
  split; [lia|].
  split.
  { split; [eapply rw_cells_transport; [exact CUR3| exact MU4| exact WM4|];
            cbn [disjoint_from cells_size csize]; repeat split; ldj3|].
    split; [eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR2| exact MU3|]| exact MU4|];
            rewrite cs_c1, LR2, Z2Nat.id by lia; cbn [disjoint_from]; repeat split; ldj3|].
    split; [exact LR2|]. split; lia. }
  split; [lia|]. split; [lia|].
  split; [exact PF|].
  split.
  { destruct (u8_rd8 (skipn 3 (skipn 3 rest))) as [RF RS].
    replace (8 - 7)%nat with 1%nat in STEPS by reflexivity.
    rewrite steps_step, <- RF, Eb, RS, steps_of_0 in STEPS. cbn [fst snd] in STEPS. rewrite STEPS.
    unfold stp. reflexivity. }
  split.
  { destruct (u8_rd8 r1) as [RF RS]. rewrite <- RS, <- Eb2, RF. apply surjective_pairing. }
  split; [cbn [app]; apply surjective_pairing|].
  split; [reflexivity|].
  split; [apply XE; [exact SET| unfold We, Wd; cbn [app disjoint_from settings_cells cells_size csize];
                     repeat split; ldj3]|].
  split.
  { change [C4 (wz (lfb_fm mb)); C4 (wz (lfb_fl mb)); C4 (wz (lfb_n8 bd)); C4 (wz (lfb_n8 (bv_unsigned b2)))]
      with ([C4 (wz (lfb_fm mb)); C4 (wz (lfb_fl mb)); C4 (wz (lfb_n8 bd))] ++ [C4 (wz (lfb_n8 (bv_unsigned b2)))]).
    apply (rwc_join _ _ (FB + 1112)); [| exact FN4| cbn [cells_size csize]; lia].
    apply XE; [exact PL| unfold We, Wd; cbn [app disjoint_from cells_size csize]; repeat split; ldj3]. }
  split.
  { intros k Hk. destruct (Nat.eq_dec k 7) as [->|NE].
    - rewrite (nth_snoc done _ dflt_step 7 LD). unfold step_cells, stp. cbn [st_in st_out st_flush].
      change (Z.of_nat 7) with 7.
      change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
              C4 (wz (dflush_of (bv_unsigned b)))]
        with ([C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536))] ++
              [C4 (wz (lfb_dfl (bv_unsigned b)))]).
      apply (rwc_join _ _ (FB + 1136 + 24 * 7)); [| | cbn [cells_size csize]; lia].
      + eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
          [eapply rwc_eq; [exact VS| lia]| exact MU2| exact WM2|]| exact MU3| exact WM3|]| exact MU4| exact WM4|];
          cbn [disjoint_from cells_size csize]; repeat split; ldj3.
      + eapply rw_cells_transport; [eapply rw_cells_transport; [exact FL2| exact MU3| exact WM3|]| exact MU4| exact WM4|];
          cbn [disjoint_from cells_size csize]; repeat split; ldj3.
    - rewrite app_nth1 by lia.
      apply XE; [apply DONE; lia| unfold We, Wd, step_cells; cbn [app disjoint_from cells_size csize];
                 repeat split; ldj3]. }
  split; [intros k Hk; lia|].
  split.
  { intros k Hk. destruct (ISL k ltac:(lia)) as (x & y & z & H). exists x, y, z.
    apply XE; [exact H| unfold We, Wd; cbn [app disjoint_from cells_size csize]; repeat split; ldj3]. }
  split; [apply XE; [exact C64| unfold We, Wd; cbn [app disjoint_from cells_size csize]; repeat split; ldj3]|].
  split; [exists xo; apply XE; [exact XO| unfold We, Wd; cbn [app disjoint_from cells_size csize]; repeat split; ldj3]|].
  split; [exact MW4|]. split; [exact WW4| exact MI4].
Qed.

(** ** Round the inflate steps' loop: the round at the inflate table, then segment 6x (i[J].flush) *)
Theorem pcb_iloop : forall (gp tp s2 s10 : word) (Fr : bvmap 5 word) (fc : bv 32) (lo SP0 S1 FB FK SP D SZ : Z)
    (m0 : mem) (bs : list byte) (J : nat) (ms : machine_state),
  keepB m0 lo SP0 S1 FB FK SP D SZ bs -> (J < 7)%nat ->
  iinvB gp tp s2 s10 Fr fc lo SP0 S1 FB FK SP D SZ m0 bs J ms ->
  evt psegs (iinvB gp tp s2 s10 Fr fc lo SP0 S1 FB FK SP D SZ m0 bs (S J)) ms.
Proof.
  intros until ms. intros KP HJ INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   ds & c4 & bi & c5 & done & -> & HJ7 & CB & HDP & HPN & PF & SD & R4 & STEPS & LD & SET & PL & DS &
                   DONE & JUNK & C64 & (xo & XO) & MU & WM & MI).
  pose proof (fdjB m0 lo SP0 S1 FB FK SP D SZ bs KP) as FDJ.
  pose proof KP as (C0 & SH & L & AD & AI & AS & DAT0 & LENB & HD & HSZ & HDL & AC0 & FAP).
  pose proof (geoB m0 lo SP0 S1 FB FK SP C0 L) as G.
  destruct G as (GS1 & GS2 & GS3 & GS4 & GS5 & GS6 & GR & GF & GFM & GF0 & GSF & GSO & GDY & GFA & GLO & GSP).
  pose proof (geoB_fr m0 lo SP0 S1 FB FK SP C0 L) as (GR1 & GR2).
  clear GR GF GFA FAP.
  hide FDJ. hide GR1. hide GR2.
  pose proof CB as (CUR & DAT & LEN & HP & HN).
  set (Jz := Z.of_nat J) in *. assert (EJz : Jz = Z.of_nat J) by reflexivity.
  assert (HJz : 0 <= Jz <= 6) by lia.
  (* step J's slot *)
  destruct (sj_parts m (FB + 1312 + 24 * Jz) (JUNK J ltac:(lia))) as (xin & xout & xfl & SIN & SOUT).
  change [C8 xout; C4 xfl] with ([C8 xout] ++ [C4 xfl]) in SOUT. apply rwc_app in SOUT.
  destruct SOUT as [SOUT SFL]. cbn [cells_size csize] in SFL.
  assert (SL : rw_cells psegs m (FB + 1328 + 24 * Jz + -16) [C8 xin; C8 xout]).
  { change [C8 xin; C8 xout] with ([C8 xin] ++ [C8 xout]).
    apply (rwc_join _ _ (FB + 1328 + 24 * Jz + -8));
      [eapply rwc_eq; [exact SIN| lia]| eapply rwc_eq; [exact SOUT| lia]| cbn [cells_size csize]; lia]. }
  eapply evt_cut.
  { apply (pcb_round lfb_ret_i1 lfb_ret_i2 lfb_ret_u5 lfb_itab 1328 gp tp s2 s10 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc
             lo SP0 S1 FB FK SP D SZ m0 m bs Jz P N rest xin xout mid1_i mid2_i);
      first [ reflexivity | assumption | (unfold lfb_ret_i1, lfb_ret_i2, lfb_ret_u5; lia) | ldj3 ]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & b &
              -> & Eb & VS & CB1 & MU1 & WM1 & MI1).
  assert (MW1 : munch (WRB S1 FB SP) m0 m1).
  { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU1]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m0 m m1 WM WM1) as WW1.
  destruct (keep_now m0 m1 lo SP0 S1 FB FK SP D SZ bs KP MW1 WW1 MI1) as (CX1 & _ & AI1 & _ & _ & _).
  (* segment 6x: i[J].flush, round the loop *)
  assert (SFL1 : rw_cells psegs m1 (FB + 1328 + 24 * Jz) [C4 xfl]).
  { eapply rw_cells_transport; [eapply rwc_eq; [exact SFL| lia]| exact MU1| exact WM1|].
    cbn [disjoint_from cells_size csize]; repeat split; ldj3. }
  pose proof lfb_s6x_proof as S6x. unfold lfb_s6x_stmt in S6x.
  eapply evt_cut.
  { apply (S6x (wz lfb_ret_u5) gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 s10 t3' t4' t5' t6' Fr fc m1
             lo SP0 S1 FB FK SP Jz (FB + 1328 + 24 * Jz) b xfl);
      first [ reflexivity | assumption
            | (eapply acc_sub; [exact AI1| pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)); lia
                               | pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)); unfold lfb_itab; lia])
            | ldj3 ]. }
  intros ms2 (a2v & m2 & -> & FL2 & MU2 & WM2 & MI2).
  apply evt_done.
  pose proof CB1 as (CUR1 & DAT1 & LEN1 & HP1 & HN1).
  set (Wr := [(SP - 64, SP); (S1 + 136, S1 + 152); (FB + 1328 + 24 * Jz + -16, FB + 1328 + 24 * Jz + 4)]).
  assert (MR2 : munch Wr m m2).
  { eapply munch_trans; [eapply munch_weaken; [| exact MU1]; unfold Wr; sfp|].
    eapply munch_weaken; [| exact MU2]. unfold Wr; sfp. }
  pose proof (wmono_trans psegs m m1 m2 WM1 WM2) as WR2.
  assert (XA : forall A cs, rw_cells psegs m A cs -> disjoint_from Wr A (Z.of_nat (cells_size cs)) ->
                 rw_cells psegs m2 A cs)
    by (intros A cs H Dj; eapply rw_cells_transport; [exact H| exact MR2| exact WR2| exact Dj]).
  unfold iinvB.
  set (stp := mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                     (iflush_of (bv_unsigned b))).
  exists t0', t1', t2', a2v, a3', a4', a5', a6', a7', t3', t4', t5', t6', m2,
    (P + Z.min N 3 + Z.min (N - Z.min N 3) 3 + Z.min (N - Z.min N 3 - Z.min (N - Z.min N 3) 3) 1),
    (N - Z.min N 3 - Z.min (N - Z.min N 3) 3 - Z.min (N - Z.min N 3 - Z.min (N - Z.min N 3) 3) 1),
    (skipn 1 (skipn 3 (skipn 3 rest))), st, mb, bd, c3, ds, c4, bi, c5, (done ++ [stp]).
  rewrite Nat2Z.inj_succ. unfold Z.succ. fold Jz.
  split; [replace (FB + 1328 + 24 * (Jz + 1)) with (FB + 1328 + 24 * Jz + 24) by lia; reflexivity|].
  split; [lia|].
  split.
  { split; [eapply rw_cells_transport; [exact CUR1| exact MU2| exact WM2|];
            cbn [disjoint_from cells_size csize]; repeat split; ldj3|].
    split; [eapply ro_cells_transport; [exact DAT1| exact MU2|]; rewrite cs_c1, LEN1, Z2Nat.id by lia;
            cbn [disjoint_from]; repeat split; ldj3|].
    split; [exact LEN1|]. split; lia. }
  split; [lia|]. split; [lia|].
  split; [exact PF|]. split; [exact SD|]. split; [exact R4|].
  split.
  { destruct (u8_rd8 (skipn 3 (skipn 3 rest))) as [RF RS].
    replace (8 - J)%nat with (S (7 - J)) in STEPS by lia. replace (8 - S J)%nat with (7 - J)%nat by lia.
    rewrite steps_step, <- RF, Eb, RS in STEPS. rewrite STEPS. cbn [fst snd]. rewrite <- app_assoc. reflexivity. }
  split; [rewrite length_app; cbn [length]; lia|].
  split; [apply XA; [exact SET| unfold Wr; cbn [disjoint_from settings_cells cells_size csize]; repeat split; ldj3]|].
  split; [apply XA; [exact PL| unfold Wr; cbn [disjoint_from cells_size csize]; repeat split; ldj3]|].
  split.
  { intros k Hk. apply XA; [apply DS; lia| unfold Wr, step_cells; cbn [disjoint_from cells_size csize];
                            repeat split; ldj3]. }
  split.
  { intros k Hk. destruct (Nat.eq_dec k J) as [->|NE].
    - rewrite (nth_snoc done _ dflt_step J LD). unfold step_cells, stp. cbn [st_in st_out st_flush].
      fold Jz.
      change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
              C4 (wz (iflush_of (bv_unsigned b)))]
        with ([C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536))] ++
              [C4 (wz (lfb_ifl (bv_unsigned b)))]).
      apply (rwc_join _ _ (FB + 1328 + 24 * Jz)); [| exact FL2| cbn [cells_size csize]; lia].
      eapply rw_cells_transport; [eapply rwc_eq; [exact VS| lia]| exact MU2| exact WM2|].
      cbn [disjoint_from cells_size csize]; repeat split; ldj3.
    - rewrite app_nth1 by lia.
      apply XA; [apply DONE; lia| unfold Wr, step_cells; cbn [disjoint_from cells_size csize]; repeat split; ldj3]. }
  split.
  { intros k Hk. destruct (JUNK k ltac:(lia)) as (x & y & z & H). exists x, y, z.
    apply XA; [exact H| unfold Wr; cbn [disjoint_from cells_size csize]; repeat split; ldj3]. }
  split; [apply XA; [exact C64| unfold Wr; cbn [disjoint_from cells_size csize]; repeat split; ldj3]|].
  split; [exists xo; apply XA; [exact XO| unfold Wr; cbn [disjoint_from cells_size csize]; repeat split; ldj3]|].
  split; [eapply munch_trans; [exact MW1|]; eapply munch_weaken; [| exact MU2]; unfold WRB; sfp|].
  split; [exact (wmono_trans psegs m0 m1 m2 WW1 WM2)| exact MI2].
Qed.
