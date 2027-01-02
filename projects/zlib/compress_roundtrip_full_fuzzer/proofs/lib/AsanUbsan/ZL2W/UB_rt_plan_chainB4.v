(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_rt_plan_chainB4 — NEW (       ,           ; the RT-both harness chain merge,           s1): the
      last inflate round on the both image ([pcb_ilast]: the round at the inflate table, segment 6xz, rt_take) to the
      mode dispatch ([dpostB] at lfb_ret_tk), with the plan's cells ([plan_cellsB], RtM2MemDefsA.plan_cellsA's
      body at the both image) holding RtLoop's plan_decode of the input. *)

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
  AsanUbsan.ZL2W.UB_rt_plan_chainB0 AsanUbsan.ZL2W.UB_rt_plan_chainB1 AsanUbsan.ZL2W.UB_rt_plan_chainB2
  AsanUbsan.ZL2W.UB_rt_plan_chainB3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac clear_disj4 := repeat match goal with H : _ \/ _ |- _ => clear H end.
Ltac ldj4 := ldj.

(** ** The plan as RtLoop decodes it (UU_rt_plan_chain's lemmas, image-free) *)

Lemma fm_oddB : forall a, lfb_fm a = Z.b2z (Z.odd a).
Proof.
  intros a. unfold lfb_fm. rewrite <- Z.bit0_odd, Z.bit0_mod. change 1 with (Z.ones 1).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma fl_oddB : forall a, lfb_fl a = Z.b2z (Z.odd (Z.shiftr a 1)).
Proof. intros a. exact (fm_oddB (Z.shiftr a 1)). Qed.

Lemma n8_natB : forall a, lfb_n8 a = Z.of_nat (S (Z.to_nat (a mod 8))).
Proof.
  intros a. unfold lfb_n8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound a 8 ltac:(lia)). change (2 ^ 3) with 8. lia.
Qed.

Lemma plan_ofB : forall c st mb bd c3 ds c4 bi c5 is c6,
  pfx c st mb bd c3 -> steps_of RT_STEPS dflush_of c3 = (ds, c4) -> rd8 c4 = (bi, c5) ->
  steps_of RT_STEPS iflush_of c5 = (is, c6) ->
  plan_decode c = (mkPlan st (Z.odd mb) (Z.odd (Z.shiftr mb 1)) (S (Z.to_nat (bd mod 8))) ds
                          (S (Z.to_nat (bi mod 8))) is, c6).
Proof.
  intros until c6. intros (c1 & c2 & E1 & E2 & E3) E4 E5 E6.
  unfold plan_decode. rewrite E1. cbv beta iota zeta. rewrite E2. cbv beta iota zeta. rewrite E3. cbv beta iota zeta.
  rewrite E4. cbv beta iota zeta. rewrite E5. cbv beta iota zeta. rewrite E6. cbv beta iota zeta. reflexivity.
Qed.

(** a plan's 432 bytes from [PL]: RtM2MemDefsA.plan_cellsA's body at the both image *)
Definition plan_cellsB (m : mem) (PL : Z) (pl : rt_plan) : Prop :=
  rw_cells psegs m PL (U_rt_settings_decode.settings_cells (p_set pl))
  /\ rw_cells psegs m (PL + 28) [C4 (wz (Z.b2z (p_file pl))); C4 (wz (Z.b2z (p_finlast pl)));
                                 C4 (wz (Z.of_nat (p_nd pl)))]
  /\ rw_cells psegs m (PL + 40) [C4 (wz (Z.of_nat (p_ni pl)))]
  /\ (forall k, (0 <= k < 8)%nat ->
        rw_cells psegs m (PL + 48 + 24 * Z.of_nat k)
          (U_rt_plan_chain.step_cells (nth k (p_d pl) U_rt_plan_chain.dflt_step)))
  /\ (forall k, (0 <= k < 8)%nat ->
        rw_cells psegs m (PL + 240 + 24 * Z.of_nat k)
          (U_rt_plan_chain.step_cells (nth k (p_i pl) U_rt_plan_chain.dflt_step))).

Lemma wz_m1B : wz (-1) = wz (2 ^ 64 - 1).
Proof. apply Z_to_bv_eqm. reflexivity. Qed.

(** the first k of k + j zero shadow granules *)
Lemma zshR_head : forall m A k j, zshR psegs m A (k + j) -> zshR psegs m A k.
Proof.
  intros m A k j H. unfold zshR in *. rewrite repeat_app in H. apply bytes_at_app in H. exact (proj1 H).
Qed.

(** ** At the mode dispatch (after rt_take(&cur, -1, &out) returned, at lfb_ret_tk): [a0] holds what is left
    at the cursor ([N] bytes from [P]; the out slot S1 + 128 holds [P], the cursor is at the end), the frame holds
    [plan_decode] of the input's plan *)
Definition dpostB (gp tp s2 s10 : word) (Fr : bvmap 5 word) (fc : bv 32) (lo SP0 S1 FB FK SP D SZ : Z) (m0 : mem)
    (bs : list byte) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte) (pl : rt_plan),
    ms = MS (mkR (wz lfb_ret_tk) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz N) a1 a2 a3 a4 a5 a6 a7
                 s2 (wz (shad FB)) (wz (FB + 1328 + 24 * 7 + 24)) (wz 0) (wz 205) (wz SHB) (wz lfb_itab) (wz (-1 - lfb_itab)) s10 (wz FB) t3 t4 t5 t6)
           Fr (wz lfb_ret_tk) fc None m (seg_rom psegs)
    /\ plan_decode (map (fun b => bv_unsigned b) bs) = (pl, map (fun b => bv_unsigned b) rest)
    /\ ro_cells psegs m P (map C1 rest) /\ length rest = Z.to_nat N /\ D <= P /\ P + N = D + SZ /\ 0 < P /\ 0 <= N
    /\ rw_cells psegs m (S1 + 128) [C8 (wz P)]
    /\ rw_cells psegs m (S1 + 136) [C8 (wz (P + N)); C8 (wz 0)]
    /\ plan_cellsB m (FB + 1072) pl
    /\ rw_cells psegs m (S1 + 64) [C8 (wz (-1 - (FB + 1120))); C8 (wz (FB + 1120))]
    /\ munch (WRB S1 FB SP) m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

(** ** The last inflate round, segment 6xz, rt_take *)
Theorem pcb_ilast : forall (gp tp s2 s10 : word) (Fr : bvmap 5 word) (fc : bv 32) (lo SP0 S1 FB FK SP D SZ : Z)
    (m0 : mem) (bs : list byte) (ms : machine_state),
  keepB m0 lo SP0 S1 FB FK SP D SZ bs ->
  iinvB gp tp s2 s10 Fr fc lo SP0 S1 FB FK SP D SZ m0 bs 7 ms ->
  evt psegs (dpostB gp tp s2 s10 Fr fc lo SP0 S1 FB FK SP D SZ m0 bs) ms.
Proof.
  intros until ms. intros KP INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   ds & c4 & bi & c5 & done & -> & HJ7 & CB & HDP & HPN & PF & SD & R4 & STEPS & LD & SET & PL & DS &
                   DONE & JUNK & C64 & (xo & XO) & MU & WM & MI).
  pose proof (fdjB m0 lo SP0 S1 FB FK SP D SZ bs KP) as FDJ.
  pose proof KP as (C0 & SH & L & AD & AI & AS & DAT0 & LENB & HD & HSZ & HDL & AC0 & FAP).
  pose proof (geoB m0 lo SP0 S1 FB FK SP C0 L) as G.
  destruct G as (GS1 & GS2 & GS3 & GS4 & GS5 & GS6 & GR & GF & GFM & GF0 & GSF & GSO & GDY & GFA & GLO & GSP).
  pose proof (geoB_fr m0 lo SP0 S1 FB FK SP C0 L) as (GR1 & GR2).
  assert (SHC136 : shad (S1 + 136) + 2 <= lo).
  { replace (S1 + 136) with (S1 + 128 + 8 * 1) by lia. rewrite pca_shad_add8. lia. }
  assert (CM8 : (S1 + 136) mod 8 = 0) by (clear_disj4; Z.div_mod_to_equations; lia).
  assert (CM8' : (S1 + 128) mod 8 = 0) by (clear_disj4; Z.div_mod_to_equations; lia).
  assert (USP : bv_unsigned (wz SP) = SP) by (apply unsigned_lit; lia).
  clear GR GF GFA FAP.
  hide FDJ. hide GR1. hide GR2.
  change (Z.of_nat 7) with 7 in *.
  (* step 7's slot *)
  destruct (sj_parts m (FB + 1312 + 24 * 7) (JUNK 7%nat ltac:(lia))) as (xin & xout & xfl & SIN & SOUT).
  change [C8 xout; C4 xfl] with ([C8 xout] ++ [C4 xfl]) in SOUT. apply rwc_app in SOUT.
  destruct SOUT as [SOUT SFL]. cbn [cells_size csize] in SFL.
  assert (SL : rw_cells psegs m (FB + 1328 + 24 * 7 + -16) [C8 xin; C8 xout]).
  { change [C8 xin; C8 xout] with ([C8 xin] ++ [C8 xout]).
    apply (rwc_join _ _ (FB + 1328 + 24 * 7 + -8));
      [eapply rwc_eq; [exact SIN| lia]| eapply rwc_eq; [exact SOUT| lia]| cbn [cells_size csize]; lia]. }
  eapply evt_cut.
  { apply (pcb_round lfb_ret_i1 lfb_ret_i2 lfb_ret_u5 lfb_itab 1328 gp tp s2 s10 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc
             lo SP0 S1 FB FK SP D SZ m0 m bs 7 P N rest xin xout mid1_i mid2_i);
      first [ reflexivity | assumption | (unfold lfb_ret_i1, lfb_ret_i2, lfb_ret_u5; lia) | ldj4 ]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & b &
              -> & Eb & VS & CB1 & MU1 & WM1 & MI1).
  assert (MW1 : munch (WRB S1 FB SP) m0 m1).
  { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU1]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m0 m m1 WM WM1) as WW1.
  destruct (keep_now m0 m1 lo SP0 S1 FB FK SP D SZ bs KP MW1 WW1 MI1) as (CX1 & _ & AI1 & _ & _ & _).
  (* segment 6xz: i[7].flush, on to rt_take(&cur, -1, &out) *)
  assert (SFL1 : rw_cells psegs m1 (FB + 1328 + 24 * 7) [C4 xfl]).
  { eapply rw_cells_transport; [eapply rwc_eq; [exact SFL| lia]| exact MU1| exact WM1|].
    cbn [disjoint_from cells_size csize]; repeat split; ldj4. }
  pose proof lfb_s6xz_proof as S6xz. unfold lfb_s6xz_stmt in S6xz.
  change (8 - 7) with 1.
  eapply evt_cut.
  { apply (S6xz (wz lfb_ret_u5) gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 s10 t3' t4' t5' t6' Fr fc m1
             lo SP0 S1 FB FK SP (FB + 1328 + 24 * 7) b xfl);
      first [ reflexivity | assumption
            | (eapply acc_sub; [exact AI1| pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)); lia
                               | pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)); unfold lfb_itab; lia])
            | ldj4 ]. }
  intros ms2 (m2 & -> & FL2 & MU2 & WM2 & MI2).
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
  destruct (keep_now m0 m2 lo SP0 S1 FB FK SP D SZ bs KP MW2 WW2 MI2) as (CX2 & _ & _ & _ & _ & _).
  pose proof CX2 as (_ & _ & _ & _ & _ & _ & _ & ST2 & _ & _ & _ & _ & _ & SC2 & ZZ2 & _).
  assert (ZC2 : zshR psegs m2 (S1 + 136) 2).
  { replace (S1 + 136) with (S1 + 128 + 8) by lia. apply zshR_tail. exact ZZ2. }
  assert (ZO2 : zshR psegs m2 (S1 + 128) 1) by (apply (zshR_head m2 (S1 + 128) 1 2); exact ZZ2).
  assert (CUR2 : rw_cells psegs m2 (S1 + 136) [C8 (wz P1); C8 (wz N1)]).
  { eapply rw_cells_transport; [exact CUR1| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize].
    repeat split; ldj4. }
  (* the take-out slot, untouched since m *)
  set (Wl := [(SP - 64, SP); (S1 + 136, S1 + 152); (FB + 1328 + 24 * 7 + -16, FB + 1328 + 24 * 7 + 4)]).
  assert (ML2 : munch Wl m m2).
  { eapply munch_trans; [eapply munch_weaken; [| exact MU1]; unfold Wl; sfp|].
    eapply munch_weaken; [| exact MU2]. unfold Wl; sfp. }
  pose proof (wmono_trans psegs m m1 m2 WM1 WM2) as WL2.
  assert (XL : forall A cs, rw_cells psegs m A cs -> disjoint_from Wl A (Z.of_nat (cells_size cs)) ->
                 rw_cells psegs m2 A cs)
    by (intros A cs H Dj; eapply rw_cells_transport; [exact H| exact ML2| exact WL2| exact Dj]).
  assert (XO2 : rw_cells psegs m2 (S1 + 128) [C8 xo]).
  { apply XL; [exact XO| unfold Wl; cbn [disjoint_from cells_size csize]; repeat split; ldj4]. }
  (* rt_take *)
  eapply evt_cut.
  { apply (rtb_take_proof (wz lfb_ret_tk) (wz SP) gp tp t0' t1' t2' (wz SP0) (wz S1) (wz (S1 + 136)) (wz (-1))
             (wz (S1 + 128)) a3' a4' a5' a6' a7' s2 (wz (shad FB)) (wz (FB + 1328 + 24 * 7 + 24)) (wz 0) (wz 205) (wz SHB) (wz lfb_itab) (wz (-1 - lfb_itab)) s10 (wz FB) t3' t4' t5' t6' Fr fc m2 lo
             (S1 + 136) P1 N1 (2 ^ 64 - 1) (S1 + 128) xo);
      rewrite ?USP;
      first [ reflexivity | assumption | exact wz_m1B | ldj4 ]. }
  intros ms3 (t0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & m3 & -> & MU3 & WM3 & MI3 & ST3 & CUR3 & OUT3).
  rewrite USP in MU3.
  rewrite ret_pc_even by (unfold lfb_ret_tk; first [lia| reflexivity]).
  rewrite (Z.min_r (2 ^ 64 - 1) N1) in * by lia.
  rewrite Z.sub_diag in CUR3.
  apply evt_done.
  assert (MW3 : munch (WRB S1 FB SP) m0 m3).
  { eapply munch_trans; [exact MW2|]. eapply munch_weaken; [| exact MU3]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m0 m2 m3 WW2 WM3) as WW3.
  set (Wt := [(SP - 64, SP); (S1 + 128, S1 + 152); (FB + 1328 + 24 * 7 + -16, FB + 1328 + 24 * 7 + 4)]).
  assert (MT3 : munch Wt m m3).
  { eapply munch_trans; [eapply munch_weaken; [| exact ML2]; unfold Wl, Wt; sfp|].
    eapply munch_weaken; [| exact MU3]. unfold Wt; sfp. }
  pose proof (wmono_trans psegs m m2 m3 WL2 WM3) as WT3.
  assert (XT : forall A cs, rw_cells psegs m A cs -> disjoint_from Wt A (Z.of_nat (cells_size cs)) ->
                 rw_cells psegs m3 A cs)
    by (intros A cs H Dj; eapply rw_cells_transport; [exact H| exact MT3| exact WT3| exact Dj]).
  set (stp := mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                     (iflush_of (bv_unsigned b))).
  assert (SI : steps_of RT_STEPS iflush_of c5 = (done ++ [stp], map (fun b => bv_unsigned b) r1)).
  { destruct (u8_rd8 (skipn 3 (skipn 3 rest))) as [RF RS].
    replace (8 - 7)%nat with 1%nat in STEPS by reflexivity.
    rewrite steps_step, <- RF, Eb, RS, steps_of_0 in STEPS. cbn [fst snd] in STEPS. rewrite STEPS.
    unfold stp. reflexivity. }
  pose proof (plan_ofB _ _ _ _ _ _ _ _ _ _ _ PF SD R4 SI) as PD.
  exists t0b, t1', t2', a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3', t4', t5', t6', m3, P1, N1, r1,
    (mkPlan st (Z.odd mb) (Z.odd (Z.shiftr mb 1)) (S (Z.to_nat (bd mod 8))) ds (S (Z.to_nat (bi mod 8)))
            (done ++ [stp])).
  split; [reflexivity|].
  split; [exact PD|].
  split; [eapply ro_cells_transport; [eapply ro_cells_transport; [exact DAT1| exact MU2|]| exact MU3|];
          rewrite cs_c1, LEN1, Z2Nat.id by lia; cbn [disjoint_from]; repeat split; ldj4|].
  split; [exact LEN1|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact OUT3|].
  split; [exact CUR3|].
  split.
  { unfold plan_cellsB. cbn [p_set p_file p_finlast p_nd p_ni p_d p_i].
    rewrite <- (fm_oddB mb), <- (fl_oddB mb), <- (n8_natB bd), <- (n8_natB bi).
    change [C4 (wz (lfb_fm mb)); C4 (wz (lfb_fl mb)); C4 (wz (lfb_n8 bd)); C4 (wz (lfb_n8 bi))]
      with ([C4 (wz (lfb_fm mb)); C4 (wz (lfb_fl mb)); C4 (wz (lfb_n8 bd))] ++ [C4 (wz (lfb_n8 bi))]) in PL.
    apply rwc_app in PL. destruct PL as [PL3 PL1]. cbn [cells_size csize] in PL1.
    split; [apply XT; [exact SET| unfold Wt; cbn [disjoint_from settings_cells cells_size csize]; repeat split; ldj4]|].
    split; [apply XT; [eapply rwc_eq; [exact PL3| lia]| unfold Wt; cbn [disjoint_from cells_size csize];
                       repeat split; ldj4]|].
    split; [apply XT; [eapply rwc_eq; [exact PL1| lia]| unfold Wt; cbn [disjoint_from cells_size csize];
                       repeat split; ldj4]|].
    split.
    - intros k Hk. eapply rwc_eq; [apply XT; [exact (DS k Hk)| unfold Wt, step_cells, U_rt_plan_chain.step_cells;
        cbn [disjoint_from cells_size csize]; repeat split; ldj4]| lia].
    - intros k Hk. destruct (Nat.eq_dec k 7) as [->|NE].
      + rewrite (nth_snoc done _ U_rt_plan_chain.dflt_step 7 LD). unfold U_rt_plan_chain.step_cells, stp.
        cbn [st_in st_out st_flush]. change (Z.of_nat 7) with 7.
        change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
                C4 (wz (iflush_of (bv_unsigned b)))]
          with ([C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536))] ++
                [C4 (wz (lfb_ifl (bv_unsigned b)))]).
        apply (rwc_join _ _ (FB + 1328 + 24 * 7)); [| | cbn [cells_size csize]; lia].
        * eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rwc_eq; [exact VS| lia]| exact MU2| exact WM2|]
            | exact MU3| exact WM3|]; cbn [disjoint_from cells_size csize]; repeat split; ldj4.
        * eapply rw_cells_transport; [eapply rwc_eq; [exact FL2| lia]| exact MU3| exact WM3|].
          cbn [disjoint_from cells_size csize]; repeat split; ldj4.
      + rewrite app_nth1 by lia.
        eapply rwc_eq; [apply XT; [exact (DONE k ltac:(lia))| unfold Wt, step_cells, U_rt_plan_chain.step_cells;
          cbn [disjoint_from cells_size csize]; repeat split; ldj4]| lia]. }
  split; [apply XT; [exact C64| unfold Wt; cbn [disjoint_from cells_size csize]; repeat split; ldj4]|].
  split; [exact MW3|]. split; [exact WW3| exact MI3].
Qed.
