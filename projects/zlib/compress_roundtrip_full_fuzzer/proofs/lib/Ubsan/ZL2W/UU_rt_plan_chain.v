(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UU_rt_plan_chain — the plan part of LLVMFuzzerTestOneInput on the UBSan 1.3.1 image, the UBSan twin of
                's U_rt_plan_chain (       ,           ): the last inflate step and rt_take, to the mode dispatch
      ([pc_ilastU]), and the chain from the entry ([pc_planU]).  The prefix and the two loops are in
      UU_rt_plan_chainA (split off so that this part builds on its own).
               (          ,              group A2): PORTED to the v6 harness frame (1008 bytes; UU_rt_plan_chainA's
      map): every frame offset moved, nothing else. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_piece Core.ZL2W.U_rt_settings_decode Core.ZL2W.U_rt_entry_plan Core.ZL2W.UU_rt_cur
  Core.ZL2W.UU_rt_piece Ubsan.ZL2W.UU_rt_settings_decode Ubsan.ZL2W.UU_rt_entry_plan Ubsan.ZL2W.UU_rt_plan_chainA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_cells_conv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** 9U. The plan as RtLoop decodes it, in the UBSan frame *)

Lemma fm_odd : forall a, lf_fm a = Z.b2z (Z.odd a).
Proof.
  intros a. unfold lf_fm. rewrite <- Z.bit0_odd, Z.bit0_mod. change 1 with (Z.ones 1).
  rewrite Z.land_ones by liaf. reflexivity.
Qed.

Lemma fl_odd : forall a, lf_fl a = Z.b2z (Z.odd (Z.shiftr a 1)).
Proof. intros a. exact (fm_odd (Z.shiftr a 1)). Qed.

Lemma n8_nat : forall a, lf_n8 a = Z.of_nat (S (Z.to_nat (a mod 8))).
Proof.
  intros a. unfold lf_n8. change 7 with (Z.ones 3). rewrite Z.land_ones by liaf.
  pose proof (Z.mod_pos_bound a 8 ltac:(liaf)). change (2 ^ 3) with 8. liaf.
Qed.

Lemma plan_of : forall c st mb bd c3 ds c4 bi c5 is c6,
  pfx c st mb bd c3 -> steps_of RT_STEPS dflush_of c3 = (ds, c4) -> rd8 c4 = (bi, c5) ->
  steps_of RT_STEPS iflush_of c5 = (is, c6) ->
  plan_decode c = (mkPlan st (Z.odd mb) (Z.odd (Z.shiftr mb 1)) (S (Z.to_nat (bd mod 8))) ds
                          (S (Z.to_nat (bi mod 8))) is, c6).
Proof.
  intros until c6. intros (c1 & c2 & E1 & E2 & E3) E4 E5 E6.
  unfold plan_decode. rewrite E1. cbv beta iota zeta. rewrite E2. cbv beta iota zeta. rewrite E3. cbv beta iota zeta.
  rewrite E4. cbv beta iota zeta. rewrite E5. cbv beta iota zeta. rewrite E6. cbv beta iota zeta. reflexivity.
Qed.

(** the plan's cells at the rt_plan's own address [PL] (the struct is the plain image's: settings 0, file_mode 28,
    finish_last 32, nd 36, ni 40, d[8] at 48, i[8] at 240; in the UBSan v6 frame PL = fp + 8) *)
Definition plan_cellsU (m : mem) (PL : Z) (pl : rt_plan) : Prop :=
  rw_cells psegs m PL (settings_cells (p_set pl))
  /\ rw_cells psegs m (PL + 28) [C4 (wz (Z.b2z (p_file pl))); C4 (wz (Z.b2z (p_finlast pl)));
                                 C4 (wz (Z.of_nat (p_nd pl)))]
  /\ rw_cells psegs m (PL + 40) [C4 (wz (Z.of_nat (p_ni pl)))]
  /\ (forall k, (0 <= k < 8)%nat ->
        rw_cells psegs m (PL + 48 + 24 * Z.of_nat k) (step_cells (nth k (p_d pl) dflt_step)))
  /\ (forall k, (0 <= k < 8)%nat ->
        rw_cells psegs m (PL + 240 + 24 * Z.of_nat k) (step_cells (nth k (p_i pl) dflt_step))).

(** At the mode dispatch (after rt_take(&cur, -1, &path) returned, at lfu_ret_take): [a0] holds what is left at the
    cursor ([N] bytes from [P]; rt_take's out cell at fp+0 holds [P], the cursor is at the end), the frame holds
    [plan_decode c]'s plan. *)
Definition plan_postU (gp tp s7 s8 s9 s10 s11 fp : word) (Fr : bvmap 5 word) (fc : bv 32) (lo : Z) (m0 : mem)
    (c : list Z) (sv : list cell) (CD CE : Z) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte) (pl : rt_plan),
    ms = MS (mkR (wz lfu_ret_take) fp gp tp t0 t1 t2 (wz 0) (wz (bv_unsigned fp + 456)) (wz N) a1 a2 a3 a4 a5 a6 a7
                 (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (- (bv_unsigned fp + 56) - 1))
                 (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
            Fr (wz lfu_ret_take) fc None m (seg_rom psegs)
    /\ plan_decode c = (pl, map (fun b => bv_unsigned b) rest)
    /\ 0 <= lo /\ lo + 48 <= bv_unsigned fp /\ bv_unsigned fp + 1008 <= 2 ^ 64 /\ bv_unsigned fp mod 8 = 0
    /\ rw_cells psegs m (bv_unsigned fp) [C8 (wz P)]
    /\ rw_cells psegs m (bv_unsigned fp + 440) [C8 (wz (P + N)); C8 (wz 0)]
    /\ ro_cells psegs m P (map C1 rest) /\ length rest = Z.to_nat N /\ 0 < P /\ 0 <= N /\ P + N + 8 <= lo
    /\ CD <= P /\ P + N = CE
    /\ plan_cellsU m (bv_unsigned fp + 8) pl
    /\ (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk])
    /\ rw_cells psegs m (bv_unsigned fp + 912) sv
    /\ stk psegs m lo (bv_unsigned fp)
    /\ munch [(bv_unsigned fp - 48, bv_unsigned fp + 1008)] m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

Lemma wz_m1 : wz (-1) = wz (2 ^ 64 - 1).
Proof. apply Z_to_bv_eqm. reflexivity. Qed.

(** ** 10U. The last inflate step (rt_piece, 5, rt_piece, 6xz, rt_u8, 6x) and rt_take: on to the mode dispatch *)

Theorem pc_ilastU : forall (gp tp s7 s8 s9 s10 s11 fp : word) Fr fc lo m0 c sv CD CE K ms,
  K = 7%nat ->
  iinvU gp tp s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE K ms ->
  evt psegs (plan_postU gp tp s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE) ms.
Proof.
  intros until ms. intros HK INV. subst K.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   ds & c4 & bi & c5 & done & -> & HK7 & L0 & L1 & L2 & AL & (CUR & DAT & LEN & HP & HN & HPN) & CDP & CEP & PF &
                   DS & RI & STEPS & LD & SET & PL & NI & DD & DONE & JUNK & IT & ST & MU & WM & MI).
  set (SP := bv_unsigned fp) in *.
  change (Z.of_nat 7) with 7 in *.
  set (Q := SP + 264 + 24 * 7) in *.
  assert (ESP : SP = bv_unsigned fp) by reflexivity.
  assert (EQ : Q = SP + 264 + 24 * 7) by reflexivity.
  pose proof rtu_piece_proof as RP. unfold rtu_piece_stmt in RP.
  pose proof rtu_u8_proof as U8. unfold rtu_u8_stmt in U8.
  destruct (sj_parts m (SP + 248 + 24 * 7) (JUNK 7%nat ltac:(liaf))) as (xin & xout & xfl & SIN & SOUT).
  change [C8 xout; C4 xfl] with ([C8 xout] ++ [C4 xfl]) in SOUT. apply rwc_app in SOUT.
  destruct SOUT as [SOUT SFL]. cbn [cells_size csize] in SFL.
  destruct IT as ((xo & ITO) & (jk & ITJ) & ITS).
  (* the first rt_piece *)
  destruct (cur_cut m P N rest 3 DAT LEN HN) as (D3 & L3 & DR1 & LR1).
  change (Z.of_nat 3) with 3 in L3, DR1, LR1.
  eapply evt_cut.
  { apply (RP (wz lfu_ret_i1) fp gp tp t0 t1 t2 (wz (8 - 7)) (wz Q) (wz (SP + 440)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz 205) (wz lf_itab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_itab - 1)) s7 s8 s9 s10 s11
             t3 t4 t5 t6 Fr fc m lo (SP + 440) P N 65536 (firstn 3 rest));
      first [reflexivity| assumption| liaf]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & MU1 & WM1 & MI1 & ST1 & CUR1).
  rewrite ret_pc_even by (unfold lfu_ret_i1; first [reflexivity| liaf]).
  pose proof (piece_rng (firstn 3 rest)) as PR1.
  (* segment 5 *)
  pose proof lfu_s5_proof as S5. unfold lfu_s5_stmt in S5.
  assert (SIN1 : rw_cells psegs m1 (Q - 16) [C8 xin]).
  { eapply rw_cells_transport; [eapply rwc_eq; [exact SIN| liaf]| exact MU1| exact WM1| djc]. }
  eapply evt_cut.
  { apply (S5 (wz lfu_ret_i1) fp gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s7 s8 s9 s10 s11 t3' t4' t5' t6' xin
             Fr fc m1 7 Q (piece_val (firstn 3 rest) 65536)); first [reflexivity| assumption| liaf]. }
  intros ms2 (m2 & -> & VIN2 & MU2 & WM2 & MI2).
  (* the second rt_piece *)
  set (P1 := P + Z.min N 3) in *. set (N1 := N - Z.min N 3) in *.
  assert (CUR2 : rw_cells psegs m2 (SP + 440) [C8 (wz P1); C8 (wz N1)]).
  { eapply rw_cells_transport; [exact CUR1| exact MU2| exact WM2| djc]. }
  assert (DR12 : ro_cells psegs m2 P1 (map C1 (skipn 3 rest))).
  { eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR1| exact MU1| rewrite cs_c1; dj]| exact MU2|].
    rewrite cs_c1. dj. }
  assert (ST2 : stk psegs m2 lo SP) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| dj]).
  destruct (cur_cut m2 P1 N1 (skipn 3 rest) 3 DR12 LR1 ltac:(liaf)) as (D3b & L3b & DR2 & LR2).
  change (Z.of_nat 3) with 3 in L3b, DR2, LR2.
  eapply evt_cut.
  { apply (RP (wz lfu_ret_i2) fp gp tp t0' t1' t2' (wz (8 - 7)) (wz Q) (wz (SP + 440)) (wz 65536)
             a2' a3' a4' a5' a6' a7' (wz 205) (wz lf_itab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_itab - 1))
             s7 s8 s9 s10 s11 t3' t4' t5' t6' Fr fc m2 lo (SP + 440) P1 N1 65536 (firstn 3 (skipn 3 rest)));
      first [reflexivity| assumption| liaf]. }
  intros ms3 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 &
              -> & MU3 & WM3 & MI3 & ST3 & CUR3).
  rewrite ret_pc_even by (unfold lfu_ret_i2; first [reflexivity| liaf]).
  pose proof (piece_rng (firstn 3 (skipn 3 rest))) as PR2.
  (* segment 6xz *)
  pose proof lfu_s6xz_proof as S6. unfold lfu_s6xz_stmt in S6.
  assert (SOUT3 : rw_cells psegs m3 (Q - 8) [C8 xout]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [eapply rwc_eq; [exact SOUT| cbn [cells_size csize]; liaf]| exact MU1| exact WM1| djc]| exact MU2| exact WM2| djc]
      | exact MU3| exact WM3| djc]. }
  eapply evt_cut.
  { apply (S6 (wz lfu_ret_i2) fp gp tp t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s7 s8 s9 s10 s11
             t3'' t4'' t5'' t6'' xout Fr fc m3 7 Q (piece_val (firstn 3 (skipn 3 rest)) 65536));
      first [reflexivity| assumption| liaf]. }
  intros ms4 (m4 & -> & VOUT4 & MU4 & WM4 & MI4).
  (* rt_u8: the last flush byte *)
  set (P2 := P1 + Z.min N1 3) in *. set (N2 := N1 - Z.min N1 3) in *.
  assert (CUR4 : rw_cells psegs m4 (SP + 440) [C8 (wz P2); C8 (wz N2)]).
  { eapply rw_cells_transport; [exact CUR3| exact MU4| exact WM4| djc]. }
  assert (DR24 : ro_cells psegs m4 P2 (map C1 (skipn 3 (skipn 3 rest)))).
  { eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR2| exact MU3| rewrite cs_c1; dj]| exact MU4|].
    rewrite cs_c1. dj. }
  destruct (cur_cut m4 P2 N2 (skipn 3 (skipn 3 rest)) 1 DR24 LR2 ltac:(liaf)) as (DB & LB & DR3 & LR3).
  change (Z.of_nat 1) with 1 in LB, DR3, LR3.
  eapply evt_cut.
  { apply (U8 (wz lfu_ret_if) fp gp tp t0'' t1'' t2'' (wz (8 - 7)) (wz Q) (wz (SP + 440)) a1'' a2'' a3'' a4'' a5''
             a6'' a7'' (wz 205) (wz lf_itab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_itab - 1))
             s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'' Fr fc m4 (SP + 440) P2 N2 (firstn 1 (skipn 3 (skipn 3 rest))));
      first [reflexivity| assumption| liaf| (intros; liaf)]. }
  intros ms5 (a1u & a2u & a3u & m5 & -> & MU5 & WM5 & MI5 & CUR5).
  rewrite ret_pc_even by (unfold lfu_ret_if; first [reflexivity| liaf]).
  destruct (u8_byte (firstn 1 (skipn 3 (skipn 3 rest)))) as [b Eb]. rewrite Eb.
  (* segment 6x: the last flush stored, on to rt_take *)
  pose proof lfu_s6x_proof as S6x. unfold lfu_s6x_stmt in S6x.
  assert (SFL5 : rw_cells psegs m5 Q [C4 xfl]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [eapply rw_cells_transport; [eapply rwc_eq; [exact SFL| liaf]| exact MU1| exact WM1| djc]| exact MU2| exact WM2| djc]
      | exact MU3| exact WM3| djc]| exact MU4| exact WM4| djc]| exact MU5| exact WM5| djc]. }
  eapply evt_cut.
  { apply (S6x (wz lfu_ret_if) fp gp tp t0'' t1'' t2'' a1u a2u a3u a4'' a5'' a6'' a7'' s7 s8 s9 s10 s11
             t3'' t4'' t5'' t6'' xfl b Fr fc m5 7 Q); first [reflexivity| assumption| liaf]. }
  intros ms6 (m6 & -> & FL6 & MU6 & WM6 & MI6).
  (* rt_take(&cur, -1, &path): the rest of the input *)
  set (P3 := P2 + Z.min N2 1) in *. set (N3 := N2 - Z.min N2 1) in *.
  set (X3 := skipn 1 (skipn 3 (skipn 3 rest))) in *.
  assert (MUA6 : munch [(SP - 48, SP); (SP + 440, SP + 440 + 16); (Q - 16, Q + 4)] m m6).
  { eapply munch_step; [eapply munch_step; [eapply munch_step; [eapply munch_step; [eapply munch_step;
      [eapply munch_step; [exact (munch_refl _ m)| exact MU1| sfp]| exact MU2| sfp]| exact MU3| sfp]| exact MU4| sfp]
      | exact MU5| sfp]| exact MU6| sfp]. }
  assert (WMA6 : wmono psegs m m6).
  { eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans;
      [exact WM1| exact WM2]| exact WM3]| exact WM4]| exact WM5]| exact WM6]. }
  assert (CUR6 : rw_cells psegs m6 (SP + 440) [C8 (wz P3); C8 (wz N3)]).
  { eapply rw_cells_transport; [exact CUR5| exact MU6| exact WM6| djc]. }
  assert (ITO6 : rw_cells psegs m6 SP [C8 xo]).
  { eapply rw_cells_transport; [exact ITO| exact MUA6| exact WMA6| djc]. }
  pose proof rtu_take_proof as TK. unfold rtu_take_stmt in TK.
  eapply evt_cut.
  { apply (TK (wz lfu_ret_take) fp gp tp t0'' t1'' t2'' (wz 0) (wz (Q + 24)) (wz (SP + 440)) (wz (-1)) (wz SP)
             a3u a4'' a5'' a6'' a7'' (wz 205) (wz lf_itab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_itab - 1))
             s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'' Fr fc m6 (SP + 440) P3 N3 (2 ^ 64 - 1) SP xo);
      first [reflexivity| exact wz_m1| assumption| liaf]. }
  intros ms7 (a1v & a2v & a3v & a4v & a5v & m7 & -> & MU7 & WM7 & MI7 & CUR7 & OUT7).
  rewrite ret_pc_even by (unfold lfu_ret_take; first [reflexivity| liaf]).
  replace (Z.min (2 ^ 64 - 1) N3) with N3 in * by liaf.
  assert (MUA : munch [(SP - 48, SP); (SP + 440, SP + 440 + 16); (Q - 16, Q + 4); (SP + 0, SP + 8)] m m7).
  { eapply munch_step; [eapply munch_step; [exact (munch_refl _ m)| exact MUA6| sfp]| exact MU7| sfp]. }
  assert (WMA : wmono psegs m m7) by (eapply wmono_trans; [exact WMA6| exact WM7]).
  assert (XA : forall A cs, rw_cells psegs m A cs ->
            disjoint_from [(SP - 48, SP); (SP + 440, SP + 440 + 16); (Q - 16, Q + 4); (SP + 0, SP + 8)] A
              (Z.of_nat (cells_size cs)) ->
            rw_cells psegs m7 A cs) by (intros A cs H D; eapply rw_cells_transport; [exact H| exact MUA| exact WMA| exact D]).
  apply evt_done. unfold plan_postU.
  destruct (u8_rd8 (skipn 3 (skipn 3 rest))) as [RF RS].
  set (is := done ++ [mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                             (iflush_of (bv_unsigned b))]).
  assert (STEPS' : steps_of RT_STEPS iflush_of c5 = (is, map (fun b => bv_unsigned b) X3)).
  { replace (8 - 7)%nat with 1%nat in STEPS by reflexivity.
    rewrite steps_step, <- RF, Eb, RS, steps_of_0 in STEPS. cbn [fst snd] in STEPS. rewrite STEPS. reflexivity. }
  exists t0'', t1'', t2'', a1v, a2v, a3v, a4v, a5v, a6'', a7'', t3'', t4'', t5'', t6'', m7, P3, N3, X3,
    (mkPlan st (Z.odd mb) (Z.odd (Z.shiftr mb 1)) (S (Z.to_nat (bd mod 8))) ds (S (Z.to_nat (bi mod 8))) is).
  rewrite <- ESP.
  split; [replace (Q + 24) with (SP + 456) by liaf; reflexivity|].
  split; [eapply plan_of; [exact PF| exact DS| exact RI| exact STEPS']|].
  split; [exact L0|]. split; [exact L1|]. split; [exact L2|]. split; [exact AL|].
  split; [exact OUT7|].
  split; [rewrite Z.sub_diag in CUR7; exact CUR7|].
  split; [eapply ro_cells_transport; [eapply ro_cells_transport; [eapply ro_cells_transport;
            [exact DR3| exact MU5| rewrite cs_c1; dj]| exact MU6| rewrite cs_c1; dj]| exact MU7| rewrite cs_c1; dj]|].
  split; [exact LR3|]. split; [liaf|]. split; [liaf|]. split; [liaf|].
  split; [lia_sets|]. split; [lia_sets|].
  split.
  { unfold plan_cellsU. cbn [p_set p_file p_finlast p_nd p_ni p_d p_i].
    rewrite fm_odd, fl_odd, n8_nat in PL. rewrite n8_nat in NI.
    split; [apply XA; [exact SET| djc]|].
    split; [eapply rwc_eq; [apply XA; [exact PL| djc]| liaf]|].
    split; [eapply rwc_eq; [apply XA; [exact NI| djc]| liaf]|].
    split.
    - intros k Hk. eapply rwc_eq; [apply XA; [apply DD; exact Hk| unfold step_cells; djc]| liaf].
    - intros k Hk. replace (SP + 8 + 240 + 24 * Z.of_nat k) with (SP + 248 + 24 * Z.of_nat k) by liaf.
      unfold is. destruct (Nat.eq_dec k 7) as [->|NE].
      + rewrite (nth_snoc done _ dflt_step 7 LD). unfold step_cells. cbn [st_in st_out st_flush].
        rewrite iflush_lf.
        change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
                C4 (wz (lf_ifl (bv_unsigned b)))]
          with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++ [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536))] ++
                [C4 (wz (lf_ifl (bv_unsigned b)))]).
        change (Z.of_nat 7) with 7.
        apply (rwc_join _ _ (Q - 8)).
        * eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
            [eapply rw_cells_transport; [eapply rwc_eq; [exact VIN2| liaf]| exact MU3| exact WM3| djc]
            | exact MU4| exact WM4| djc]| exact MU5| exact WM5| djc]| exact MU6| exact WM6| djc]| exact MU7| exact WM7| djc].
        * apply (rwc_join _ _ Q).
          -- eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
               [exact VOUT4| exact MU5| exact WM5| djc]| exact MU6| exact WM6| djc]| exact MU7| exact WM7| djc].
          -- eapply rw_cells_transport; [exact FL6| exact MU7| exact WM7| djc].
          -- cbn [cells_size csize]. liaf.
        * cbn [cells_size csize]. liaf.
      + rewrite app_nth1 by liaf.
        apply XA; [apply DONE; liaf| unfold step_cells; djc]. }
  split; [exists jk; apply XA; [exact ITJ| djc]|].
  split; [apply XA; [exact ITS| djc]|].
  split; [eapply stk_transport_disjoint; [eapply stk_transport_disjoint; [eapply stk_transport_disjoint;
          [eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| dj]| exact MU5| exact WM5| dj]
          | exact MU6| exact WM6| dj]| exact MU7| exact WM7| dj]|].
  split; [eapply munch_step; [exact MU| exact MUA| sfp]|].
  split; [eapply wmono_trans; [exact WM| exact WMA]| exact MI7].
Qed.

(** ** 11U. The chain: from the entry to the mode dispatch (rt_settings_decode's statement a named hypothesis) *)

Section PlanU.
Hypothesis SD : rtu_settings_decode_stmt.

Theorem pc_planU : forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (Fr : bvmap 5 word) (fc : bv 32) (m : mem) (lo D SZ : Z) (bs : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp - 1008 -> bv_unsigned sp mod 8 = 0 ->
    0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
    ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ ->
    mem_inv psegs m ->
    evt psegs (plan_postU gp tp s7 s8 s9 s10 s11 (wz (bv_unsigned sp - 1008)) Fr fc lo m
                 (map (fun b => bv_unsigned b) bs) (lfu_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) D (D + SZ))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Fr (wz rtu_entry_entry) fc None m (seg_rom psegs)).
Proof using SD.
  intros until bs. intros ST LO SPA HD HSZ HDL DAT LEN MI.
  set (fp := wz (bv_unsigned sp - 1008)).
  set (c := map (fun b => bv_unsigned b) bs).
  set (sv := lfu_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10).
  assert (DL : forall n ms, (n <= 7)%nat -> dinvU gp tp s7 s8 s9 s10 s11 fp Fr fc lo m c sv D (D + SZ) (7 - n) ms ->
                 evt psegs (dinvU gp tp s7 s8 s9 s10 s11 fp Fr fc lo m c sv D (D + SZ) 7) ms).
  { induction n as [|n IH]; intros ms Hn H.
    - apply evt_done. exact H.
    - eapply evt_cut; [apply pc_dloopU with (K := (7 - S n)%nat); [liaf| exact H]|]. intros ms' H'. apply IH; [liaf|].
      replace (7 - n)%nat with (S (7 - S n)) by liaf. exact H'. }
  assert (IL : forall n ms, (n <= 7)%nat -> iinvU gp tp s7 s8 s9 s10 s11 fp Fr fc lo m c sv D (D + SZ) (7 - n) ms ->
                 evt psegs (iinvU gp tp s7 s8 s9 s10 s11 fp Fr fc lo m c sv D (D + SZ) 7) ms).
  { induction n as [|n IH]; intros ms Hn H.
    - apply evt_done. exact H.
    - eapply evt_cut; [apply pc_iloopU with (K := (7 - S n)%nat); [liaf| exact H]|]. intros ms' H'. apply IH; [liaf|].
      replace (7 - n)%nat with (S (7 - S n)) by liaf. exact H'. }
  eapply evt_cut; [eapply pc_prefixU; eauto|]. intros ms0 H0.
  eapply evt_cut; [apply (DL 7%nat); [liaf| exact H0]|]. intros ms1 H1.
  eapply evt_cut; [eapply pc_dlastU; [reflexivity| exact H1]|]. intros ms2 H2.
  eapply evt_cut; [apply (IL 7%nat); [liaf| exact H2]|]. intros ms3 H3.
  eapply pc_ilastU; [reflexivity| exact H3].
Qed.

End PlanU.

