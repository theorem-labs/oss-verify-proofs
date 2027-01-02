(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_rt_plan_chainB2 — NEW (       ,           ; the RT-both harness chain merge,           s1): one round
      of either steps' loop on the both image (rt_piece, segment 4lz / 6l, rt_piece, segment 4iz / 6lz, rt_u8), as
      ONE lemma for both loops ([pcb_round], as UA_rt_plan_chainA.pca_two serves both of A's), and the deflate loop
      round ([pcb_dloop]: the round, then segment 4i1). *)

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
  AsanUbsan.ZL2W.UB_rt_plan_chainB0 AsanUbsan.ZL2W.UB_rt_plan_chainB1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(**           (speed, proof change only;         's cure in UU_rt_plan_chainA v6): the cursor-length facts carry
    Z.min / Z.to_nat and each one doubles lia's cases. [liaB] drops the length facts of lists the goal does not name
    first; this file's [sfp] (footprint inclusion, never about lengths) drops every Z.min / Z.to_nat fact first. Both
    fall back to the old tactic, and both close their goal, so no other goal sees the clear. *)
Local Ltac clr_lenB := repeat match goal with
  | Hc : context [Z.min] |- _ => clear Hc
  | Hc : context [Z.to_nat] |- _ => clear Hc
  end.
Local Ltac clr_lenxB := repeat match goal with
  | Hc : length ?l = _ |- _ => lazymatch goal with |- context [l] => fail | _ => clear Hc end
  end.
Local Ltac liaB := first [ (clr_lenxB; lia) | lia ].
Local Ltac sfp ::= let x := fresh "x" in let H := fresh "H" in
  intros x H; cbn [outside] in *; repeat split; try exact I; first [ (clr_lenB; lia) | lia ].

(** lia with every disjunction of the context cleared first (each one doubles lia's work); full lia if that
    fails *)
Ltac clear_disj := repeat match goal with H : _ \/ _ |- _ => clear H end.
Definition hid (P : Prop) : Prop := P.
Ltac hide H := let T := type of H in change (hid T) in H.
Ltac ldj := first [ (clr_lenxB; lia) | lia | (match goal with H : hid _ |- _ => unfold hid in H; lia end)
                  | (unfold hid in *; lia) ].

(** ** The model: one step read off the bytes at the cursor (UU_rt_plan_chainA's, image-free) *)

Lemma steps_of_S : forall n fl c, steps_of (S n) fl c =
  let '(i, c1) := piece_of c RT_PIECE_MAX in let '(o, c2) := piece_of c1 RT_PIECE_MAX in let '(f, c3) := rd8 c2 in
  let '(rest, c4) := steps_of n fl c3 in (mkStep i o (fl f) :: rest, c4).
Proof. reflexivity. Qed.

Lemma piece_eq : forall l : list byte,
  piece_of (map (fun b => bv_unsigned b) l) RT_PIECE_MAX = (piece_val (firstn 3 l) 65536, map (fun b => bv_unsigned b) (skipn 3 l)).
Proof.
  intros l. destruct (piece_cut l 65536) as [A B]. rewrite A, <- B. unfold RT_PIECE_MAX.
  destruct (piece_of _ _); reflexivity.
Qed.

Lemma steps_step : forall n fl (l : list byte),
  steps_of (S n) fl (map (fun b => bv_unsigned b) l) =
  (mkStep (piece_val (firstn 3 l) 65536) (piece_val (firstn 3 (skipn 3 l)) 65536)
          (fl (fst (rd8 (map (fun b => bv_unsigned b) (skipn 3 (skipn 3 l))))))
     :: fst (steps_of n fl (snd (rd8 (map (fun b => bv_unsigned b) (skipn 3 (skipn 3 l)))))),
   snd (steps_of n fl (snd (rd8 (map (fun b => bv_unsigned b) (skipn 3 (skipn 3 l))))))).
Proof.
  intros n fl l. rewrite steps_of_S, piece_eq. cbv beta iota zeta. rewrite piece_eq. cbv beta iota zeta.
  destruct (rd8 _) as [f c3]. cbn [fst snd]. destruct (steps_of n fl c3); reflexivity.
Qed.

Lemma nth_snoc : forall {X} (l : list X) x d n, length l = n -> nth n (l ++ [x]) d = x.
Proof. intros X l x d n <-. apply nth_middle. Qed.

(** ** The two middle segments of a round, for either loop (4lz / 4iz at the deflate table and base 1136; 6l / 6lz at
    the inflate table and base 1328): UB_rt_entry_plan's statements with the addresses as parameters *)

Definition mid1_stmt (ret1 ret2 tab base : Z) : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (K Q V : Z) (xin : word),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    0 <= K <= 7 ->
    Q = FB + base + 24 * K ->
    0 <= V < 2 ^ 64 ->
    rw_cells psegs m (Q + -16) [C8 xin] ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ret2) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz 65536) a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - K)) (wz 205) (wz SHB) (wz tab) (wz (-1 - tab)) s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -16) [C8 (wz V)]
                 /\ munch [(Q + -16, Q + -8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz V) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - K)) (wz 205) (wz SHB) (wz tab) (wz (-1 - tab)) s10 (wz FB) t3 t4 t5 t6)
          F (wz ret1) fc None m (seg_rom psegs)).

Definition mid2_stmt (ret2 ret3 tab base : Z) : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (K Q V2 : Z) (xout : word),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    0 <= K <= 7 ->
    Q = FB + base + 24 * K ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (Q + -8) [C8 xout] ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ret3) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - K)) (wz 205) (wz SHB) (wz tab) (wz (-1 - tab)) s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_u8_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2)]
                 /\ munch [(Q + -8, Q)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz V2) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - K)) (wz 205) (wz SHB) (wz tab) (wz (-1 - tab)) s10 (wz FB) t3 t4 t5 t6)
          F (wz ret2) fc None m (seg_rom psegs)).

Lemma mid1_d : mid1_stmt lfb_ret_d1 lfb_ret_d2 lfb_dtab 1136. Proof. exact lfb_s4lz_proof. Qed.
Lemma mid2_d : mid2_stmt lfb_ret_d2 lfb_ret_u3 lfb_dtab 1136. Proof. exact lfb_s4iz_proof. Qed.
Lemma mid1_i : mid1_stmt lfb_ret_i1 lfb_ret_i2 lfb_itab 1328. Proof. exact lfb_s6l_proof. Qed.
Lemma mid2_i : mid2_stmt lfb_ret_i2 lfb_ret_u5 lfb_itab 1328. Proof. exact lfb_s6lz_proof. Qed.

(** the input lies apart from the frame, on either arm *)
Lemma fdjB : forall m lo SP0 S1 FB FK SP D SZ bs, keepB m lo SP0 S1 FB FK SP D SZ bs ->
  D + SZ <= FB \/ FB + 1568 <= D.
Proof.
  intros m lo SP0 S1 FB FK SP D SZ bs KP.
  pose proof KP as (C0 & SH & L & _ & _ & _ & _ & _ & HD & HSZ & HDL & _ & FAP).
  pose proof (geoB m lo SP0 S1 FB FK SP C0 L) as G.
  destruct G as (GS1 & GS2 & GS3 & GS4 & GS5 & GS6 & GR & GF & GFM & GF0 & GSF & GSO & GDY & GFA & GLO & GSP).
  destruct (Z.eq_dec FK 0) as [E|E].
  - destruct (GR E) as (EFB & _ & _). left. lia.
  - destruct (GF E) as [EFB ESP]. destruct (GFA E) as [B|B]; [|left; lia].
    pose proof (proj1 (FAP E B) (D, SZ) ltac:(unfold protB; cbn [In]; right; right; right; right; left; reflexivity))
      as X.
    cbn [fst snd] in X. lia.
Qed.

(** ** One round: from a loop head (at rt_piece's call, step K's slot at Q - 16) to the return of the flush byte's
    rt_u8, with step K's in / out written *)
Theorem pcb_round : forall (ret1 ret2 ret3 tab base : Z) (gp tp s2 s10 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (lo SP0 S1 FB FK SP D SZ : Z) (m0 m : mem) (bs : list byte) (K P N : Z)
    (rest : list byte) (xin xout : word),
  mid1_stmt ret1 ret2 tab base -> mid2_stmt ret2 ret3 tab base ->
  0 <= ret1 < 2 ^ 64 -> ret1 mod 2 = 0 -> 0 <= ret2 < 2 ^ 64 -> ret2 mod 2 = 0 -> 0 <= ret3 < 2 ^ 64 ->
  ret3 mod 2 = 0 ->
  1136 <= base <= 1328 -> 0 <= K <= 7 ->
  keepB m0 lo SP0 S1 FB FK SP D SZ bs ->
  munch (WRB S1 FB SP) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
  curB m S1 P N rest -> D <= P -> P + N = D + SZ ->
  rw_cells psegs m (FB + base + 24 * K + -16) [C8 xin; C8 xout] ->
  evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (b : byte),
                ms' = MS (mkR (wz ret3) (wz SP) gp tp t0' t1' t2' (wz SP0) (wz S1) (wz (bv_unsigned b)) a1' a2' a3' a4'
                              a5' a6' a7' s2 (wz (shad FB)) (wz (FB + base + 24 * K)) (wz (8 - K)) (wz 205) (wz SHB) (wz tab) (wz (-1 - tab)) s10 (wz FB) t3' t4' t5' t6')
                         Fr (wz ret3) fc None m' (seg_rom psegs)
                /\ UU_rt_cur.u8_of (firstn 1 (skipn 3 (skipn 3 rest))) = bv_unsigned b
                /\ rw_cells psegs m' (FB + base + 24 * K + -16)
                     [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536))]
                /\ curB m' S1 (P + Z.min N 3 + Z.min (N - Z.min N 3) 3 + Z.min (N - Z.min N 3 - Z.min (N - Z.min N 3) 3) 1)
                     (N - Z.min N 3 - Z.min (N - Z.min N 3) 3 - Z.min (N - Z.min N 3 - Z.min (N - Z.min N 3) 3) 1)
                     (skipn 1 (skipn 3 (skipn 3 rest)))
                /\ munch [(SP - 64, SP); (S1 + 136, S1 + 152); (FB + base + 24 * K + -16, FB + base + 24 * K)] m m'
                /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR (wz ret1) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz 65536) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FB)) (wz (FB + base + 24 * K)) (wz (8 - K)) (wz 205) (wz SHB) (wz tab) (wz (-1 - tab)) s10 (wz FB) t3 t4 t5 t6)
        Fr (wz rtb_piece_entry) fc None m (seg_rom psegs)).
Proof.
  intros until xout. intros M1 M2 R1 R1e R2 R2e R3 R3e HB HK KP MU WM MI (CUR & DAT & LEN & HP & HN) HDP HPN SL.
  pose proof (fdjB m0 lo SP0 S1 FB FK SP D SZ bs KP) as FDJ.
  pose proof KP as (C0 & SH & L & AD & AI & AS & DAT0 & LENB & HD & HSZ & HDL & AC0 & FAP).
  pose proof (geoB m0 lo SP0 S1 FB FK SP C0 L) as G.
  destruct G as (GS1 & GS2 & GS3 & GS4 & GS5 & GS6 & GR & GF & GFM & GF0 & GSF & GSO & GDY & GFA & GLO & GSP).
  pose proof (geoB_fr m0 lo SP0 S1 FB FK SP C0 L) as (GR1 & GR2).
  assert (SHL : forall x k, 0 <= x -> 0 <= k -> x + 8 * k < SP0 -> shad x + k < lo).
  { intros x k X0 K0 XK. rewrite <- pca_shad_add8. apply SH. lia. }
  assert (SHC : forall P, 0 <= P -> P + 8 <= lo -> shad P + 2 <= lo).
  { intros P0 HP0 HP1. pose proof (SHL P0 1 ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
  assert (USP : bv_unsigned (wz SP) = SP) by (apply unsigned_lit; lia).
  assert (SHC136 : shad (S1 + 136) + 2 <= lo).
  { replace (S1 + 136) with (S1 + 128 + 8 * 1) by lia. rewrite pca_shad_add8. lia. }
  assert (CM8 : (S1 + 136) mod 8 = 0) by (clear_disj; Z.div_mod_to_equations; lia).
  clear GR GF GFA FAP.
  hide FDJ. hide GR1. hide GR2.
  set (Q := FB + base + 24 * K) in *. assert (EQ : Q = FB + base + 24 * K) by reflexivity.
  destruct (keep_now m0 m lo SP0 S1 FB FK SP D SZ bs KP MU WM MI) as (CX & _ & _ & _ & _ & AC).
  pose proof CX as (_ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & _ & SC & ZZ & _).
  assert (ZC : zshR psegs m (S1 + 136) 2).
  { replace (S1 + 136) with (S1 + 128 + 8) by lia. apply zshR_tail. exact ZZ. }
  change [C8 xin; C8 xout] with ([C8 xin] ++ [C8 xout]) in SL. apply rwc_app in SL. destruct SL as [SIN SOUT].
  cbn [cells_size csize] in SOUT.
  (* the first rt_piece: in *)
  destruct (cur_cut m P N rest 3 DAT LEN HN) as (D3 & L3 & DR1 & LR1).
  change (Z.of_nat 3) with 3 in L3, DR1, LR1.
  assert (SHP : shad P + 2 <= lo) by (apply SHC; lia).
  eapply evt_cut.
  { apply (rtb_piece_proof (wz ret1) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz 65536) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FB)) (wz Q) (wz (8 - K)) (wz 205) (wz SHB) (wz tab) (wz (-1 - tab)) s10 (wz FB)
             t3 t4 t5 t6 Fr fc m lo (S1 + 136) P N 65536 (firstn 3 rest));
      rewrite ?USP;
      first [ reflexivity | assumption | (eapply acc_sub; [exact AC| ldj| ldj]) | ldj ]. }
  intros ms1 (t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m1 &
              -> & MU1 & WM1 & MI1 & ST1 & CUR1).
  rewrite USP in MU1, ST1.
  rewrite ret_pc_even by assumption.
  pose proof (piece_rng (firstn 3 rest)) as PR1.
  assert (MW1 : munch (WRB S1 FB SP) m0 m1).
  { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU1]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m0 m m1 WM WM1) as WW1.
  destruct (keep_now m0 m1 lo SP0 S1 FB FK SP D SZ bs KP MW1 WW1 MI1) as (CX1 & _ & _ & _ & _ & AC1).
  assert (SIN1 : rw_cells psegs m1 (Q + -16) [C8 xin]).
  { eapply rw_cells_transport; [exact SIN| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize].
    repeat split; ldj. }
  eapply evt_cut.
  { apply (M1 (wz ret1) gp tp t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a s2 s10 t3a t4a t5a t6a Fr fc m1 lo SP0 S1 FB FK SP K Q
             (piece_val (firstn 3 rest) 65536) xin); first [reflexivity| assumption| ldj]. }
  intros ms2 (m2 & -> & VIN2 & MU2 & WM2 & MI2).
  (* the second rt_piece: out *)
  assert (CUR2 : rw_cells psegs m2 (S1 + 136) [C8 (wz (P + Z.min N 3)); C8 (wz (N - Z.min N 3))]).
  { eapply rw_cells_transport; [exact CUR1| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize].
    repeat split; ldj. }
  assert (DR12 : ro_cells psegs m2 (P + Z.min N 3) (map C1 (skipn 3 rest))).
  { eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR1| exact MU1|]| exact MU2|];
      rewrite cs_c1, LR1, Z2Nat.id by lia; cbn [disjoint_from]; repeat split; ldj. }
  destruct (cur_cut m2 (P + Z.min N 3) (N - Z.min N 3) (skipn 3 rest) 3 DR12 LR1 ltac:(lia)) as (D3b & L3b & DR2 & LR2).
  change (Z.of_nat 3) with 3 in L3b, DR2, LR2.
  assert (MW2 : munch (WRB S1 FB SP) m0 m2).
  { eapply munch_trans; [exact MW1|]. eapply munch_weaken; [| exact MU2]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m0 m1 m2 WW1 WM2) as WW2.
  destruct (keep_now m0 m2 lo SP0 S1 FB FK SP D SZ bs KP MW2 WW2 MI2) as (CX2 & _ & _ & _ & _ & AC2).
  pose proof CX2 as (_ & _ & _ & _ & _ & _ & _ & ST2 & _ & _ & _ & _ & _ & SC2 & ZZ2 & _).
  assert (ZC2 : zshR psegs m2 (S1 + 136) 2).
  { replace (S1 + 136) with (S1 + 128 + 8) by lia. apply zshR_tail. exact ZZ2. }
  assert (SHP2 : shad (P + Z.min N 3) + 2 <= lo) by (apply SHC; lia).
  eapply evt_cut.
  { apply (rtb_piece_proof (wz ret2) (wz SP) gp tp t0a t1a t2a (wz SP0) (wz S1) (wz (S1 + 136)) (wz 65536) a2a a3a
             a4a a5a a6a a7a s2 (wz (shad FB)) (wz Q) (wz (8 - K)) (wz 205) (wz SHB) (wz tab) (wz (-1 - tab)) s10 (wz FB) t3a t4a t5a t6a Fr fc m2 lo (S1 + 136) (P + Z.min N 3) (N - Z.min N 3) 65536
             (firstn 3 (skipn 3 rest)));
      rewrite ?USP;
      first [ reflexivity | assumption | (eapply acc_sub; [exact AC2| ldj| ldj]) | ldj ]. }
  intros ms3 (t0b & t1b & t2b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & m3 &
              -> & MU3 & WM3 & MI3 & ST3 & CUR3).
  rewrite USP in MU3, ST3.
  rewrite ret_pc_even by assumption.
  pose proof (piece_rng (firstn 3 (skipn 3 rest))) as PR2.
  assert (MW3 : munch (WRB S1 FB SP) m0 m3).
  { eapply munch_trans; [exact MW2|]. eapply munch_weaken; [| exact MU3]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m0 m2 m3 WW2 WM3) as WW3.
  destruct (keep_now m0 m3 lo SP0 S1 FB FK SP D SZ bs KP MW3 WW3 MI3) as (CX3 & _ & _ & _ & _ & AC3).
  assert (SOUT3 : rw_cells psegs m3 (Q + -8) [C8 xout]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [eapply rwc_eq; [exact SOUT| lia]| exact MU1| exact WM1|]| exact MU2| exact WM2|]| exact MU3| exact WM3|];
      cbn [disjoint_from cells_size csize]; repeat split; ldj. }
  eapply evt_cut.
  { apply (M2 (wz ret2) gp tp t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b s2 s10 t3b t4b t5b t6b Fr fc m3 lo SP0 S1 FB FK SP K Q
             (piece_val (firstn 3 (skipn 3 rest)) 65536) xout); first [reflexivity| assumption| ldj]. }
  intros ms4 (m4 & -> & VOUT4 & MU4 & WM4 & MI4).
  (* rt_u8: the flush byte *)
  assert (CUR4 : rw_cells psegs m4 (S1 + 136)
                   [C8 (wz (P + Z.min N 3 + Z.min (N - Z.min N 3) 3)); C8 (wz (N - Z.min N 3 - Z.min (N - Z.min N 3) 3))]).
  { eapply rw_cells_transport; [exact CUR3| exact MU4| exact WM4|]. cbn [disjoint_from cells_size csize].
    repeat split; ldj. }
  assert (DR24 : ro_cells psegs m4 (P + Z.min N 3 + Z.min (N - Z.min N 3) 3) (map C1 (skipn 3 (skipn 3 rest)))).
  { eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR2| exact MU3|]| exact MU4|];
      rewrite cs_c1, LR2, Z2Nat.id by lia; cbn [disjoint_from]; repeat split; ldj. }
  destruct (cur_cut m4 _ _ (skipn 3 (skipn 3 rest)) 1 DR24 LR2 ltac:(lia)) as (DB & LB & DR3 & LR3).
  change (Z.of_nat 1) with 1 in LB, DR3, LR3.
  assert (MW4 : munch (WRB S1 FB SP) m0 m4).
  { eapply munch_trans; [exact MW3|]. eapply munch_weaken; [| exact MU4]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m0 m3 m4 WW3 WM4) as WW4.
  destruct (keep_now m0 m4 lo SP0 S1 FB FK SP D SZ bs KP MW4 WW4 MI4) as (CX4 & _ & _ & _ & _ & AC4).
  pose proof CX4 as (_ & _ & _ & _ & _ & _ & _ & ST4 & _ & _ & _ & _ & _ & SC4 & ZZ4 & _).
  assert (ZC4 : zshR psegs m4 (S1 + 136) 2).
  { replace (S1 + 136) with (S1 + 128 + 8) by lia. apply zshR_tail. exact ZZ4. }
  assert (SHP4 : shad (P + Z.min N 3 + Z.min (N - Z.min N 3) 3) + 2 <= lo) by (apply SHC; lia).
  eapply evt_cut.
  { apply (rtb_u8c_spec (wz ret3) gp tp t0b t1b t2b (wz SP0) (wz S1) a1b a2b a3b a4b a5b a6b a7b s2 (wz (shad FB)) (wz Q) (wz (8 - K)) (wz 205) (wz SHB) (wz tab) (wz (-1 - tab)) s10 (wz FB) t3b t4b t5b t6b Fr fc m4 SP lo
             (S1 + 136) (P + Z.min N 3 + Z.min (N - Z.min N 3) 3) (N - Z.min N 3 - Z.min (N - Z.min N 3) 3)
             (firstn 1 (skipn 3 (skipn 3 rest))));
      first [ reflexivity | assumption | (eapply acc_sub; [exact AC4| ldj| ldj]) | ldj | (intros; ldj) ]. }
  intros ms5 (a1c & a2c & a3c & a4c & a5c & a6c & a7c & m5 & -> & MU5 & WM5 & MI5 & ST5 & CUR5).
  rewrite ret_pc_even by assumption.
  destruct (u8_byte (firstn 1 (skipn 3 (skipn 3 rest)))) as [b Eb]. rewrite Eb.
  apply evt_done.
  exists t0b, t1b, t2b, a1c, a2c, a3c, a4c, a5c, a6c, a7c, t3b, t4b, t5b, t6b, m5, b.
  split; [reflexivity|].
  split; [reflexivity|].
  split.
  { change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536))]
      with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++ [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536))]).
    apply (rwc_join _ _ (Q + -8)); [| | cbn [cells_size csize]; lia].
    - eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
        [exact VIN2| exact MU3| exact WM3|]| exact MU4| exact WM4|]| exact MU5| exact WM5|];
        cbn [disjoint_from cells_size csize]; repeat split; ldj.
    - eapply rw_cells_transport; [exact VOUT4| exact MU5| exact WM5|].
      cbn [disjoint_from cells_size csize]; repeat split; ldj. }
  split.
  { split; [exact CUR5|].
    split; [eapply ro_cells_transport; [exact DR3| exact MU5|]; rewrite cs_c1, LR3, Z2Nat.id by lia;
            cbn [disjoint_from]; repeat split; ldj|].
    split; [exact LR3|]. split; lia. }
  split.
  { eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [eapply munch_trans|]|]|].
    - eapply munch_weaken; [| exact MU1]. sfp.
    - eapply munch_weaken; [| exact MU2]. sfp.
    - eapply munch_weaken; [| exact MU3]. sfp.
    - eapply munch_weaken; [| exact MU4]. sfp.
    - eapply munch_weaken; [| exact MU5]. sfp. }
  split; [exact (wmono_trans psegs m m4 m5 (wmono_trans psegs m m3 m4 (wmono_trans psegs m m2 m3
                  (wmono_trans psegs m m1 m2 WM1 WM2) WM3) WM4) WM5)| exact MI5].
Qed.

(** ** Round the deflate steps' loop: the round at the deflate table, then segment 4i1 (d[K].flush) *)
Theorem pcb_dloop : forall (gp tp s2 s10 : word) (Fr : bvmap 5 word) (fc : bv 32) (lo SP0 S1 FB FK SP D SZ : Z)
    (m0 : mem) (bs : list byte) (K : nat) (ms : machine_state),
  keepB m0 lo SP0 S1 FB FK SP D SZ bs -> (K < 7)%nat ->
  dinvB gp tp s2 s10 Fr fc lo SP0 S1 FB FK SP D SZ m0 bs K ms ->
  evt psegs (dinvB gp tp s2 s10 Fr fc lo SP0 S1 FB FK SP D SZ m0 bs (S K)) ms.
Proof.
  intros until ms. intros KP HK INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   done & -> & HK7 & CB & HDP & HPN & PF & STEPS & LD & SET & PL & DONE & JUNK & C64 & IT & MU & WM & MI).
  pose proof (fdjB m0 lo SP0 S1 FB FK SP D SZ bs KP) as FDJ.
  pose proof KP as (C0 & SH & L & AD & AI & AS & DAT0 & LENB & HD & HSZ & HDL & AC0 & FAP).
  pose proof (geoB m0 lo SP0 S1 FB FK SP C0 L) as G.
  destruct G as (GS1 & GS2 & GS3 & GS4 & GS5 & GS6 & GR & GF & GFM & GF0 & GSF & GSO & GDY & GFA & GLO & GSP).
  pose proof (geoB_fr m0 lo SP0 S1 FB FK SP C0 L) as (GR1 & GR2).
  clear GR GF GFA FAP.
  hide FDJ. hide GR1. hide GR2.
  pose proof CB as (CUR & DAT & LEN & HP & HN).
  set (Kz := Z.of_nat K) in *. assert (EKz : Kz = Z.of_nat K) by reflexivity.
  assert (HKz : 0 <= Kz <= 6) by lia.
  (* step K's slot *)
  destruct (sj_parts m (FB + 1120 + 24 * Kz) (JUNK K ltac:(lia))) as (xin & xout & xfl & SIN & SOUT).
  change [C8 xout; C4 xfl] with ([C8 xout] ++ [C4 xfl]) in SOUT. apply rwc_app in SOUT.
  destruct SOUT as [SOUT SFL]. cbn [cells_size csize] in SFL.
  assert (SL : rw_cells psegs m (FB + 1136 + 24 * Kz + -16) [C8 xin; C8 xout]).
  { change [C8 xin; C8 xout] with ([C8 xin] ++ [C8 xout]).
    apply (rwc_join _ _ (FB + 1136 + 24 * Kz + -8));
      [eapply rwc_eq; [exact SIN| lia]| eapply rwc_eq; [exact SOUT| lia]| cbn [cells_size csize]; lia]. }
  eapply evt_cut.
  { apply (pcb_round lfb_ret_d1 lfb_ret_d2 lfb_ret_u3 lfb_dtab 1136 gp tp s2 s10 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc
             lo SP0 S1 FB FK SP D SZ m0 m bs Kz P N rest xin xout mid1_d mid2_d);
      first [ reflexivity | assumption | (unfold lfb_ret_d1, lfb_ret_d2, lfb_ret_u3; lia) | ldj ]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & b &
              -> & Eb & VS & CB1 & MU1 & WM1 & MI1).
  assert (MW1 : munch (WRB S1 FB SP) m0 m1).
  { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU1]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m0 m m1 WM WM1) as WW1.
  destruct (keep_now m0 m1 lo SP0 S1 FB FK SP D SZ bs KP MW1 WW1 MI1) as (CX1 & AD1 & _ & _ & _ & _).
  (* segment 4i1: d[K].flush, round the loop *)
  assert (SFL1 : rw_cells psegs m1 (FB + 1136 + 24 * Kz) [C4 xfl]).
  { eapply rw_cells_transport; [eapply rwc_eq; [exact SFL| lia]| exact MU1| exact WM1|].
    cbn [disjoint_from cells_size csize]; repeat split; ldj. }
  pose proof lfb_s4i1_proof as S4i1. unfold lfb_s4i1_stmt in S4i1.
  eapply evt_cut.
  { apply (S4i1 (wz lfb_ret_u3) gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 s10 t3' t4' t5' t6' Fr fc m1
             lo SP0 S1 FB FK SP Kz (FB + 1136 + 24 * Kz) b xfl);
      first [ reflexivity | assumption
            | (eapply acc_sub; [exact AD1| pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)); lia
                               | pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)); unfold lfb_dtab; lia])
            | ldj ]. }
  intros ms2 (a2v & m2 & -> & FL2 & MU2 & WM2 & MI2).
  apply evt_done.
  pose proof CB1 as (CUR1 & DAT1 & LEN1 & HP1 & HN1).
  (* the round and 4i1 wrote [(SP - 64, SP); (S1 + 136, S1 + 152); (Q - 16, Q + 4)] *)
  set (Wr := [(SP - 64, SP); (S1 + 136, S1 + 152); (FB + 1136 + 24 * Kz + -16, FB + 1136 + 24 * Kz + 4)]).
  assert (MR2 : munch Wr m m2).
  { eapply munch_trans; [eapply munch_weaken; [| exact MU1]; unfold Wr; sfp|].
    eapply munch_weaken; [| exact MU2]. unfold Wr; sfp. }
  pose proof (wmono_trans psegs m m1 m2 WM1 WM2) as WR2.
  assert (XA : forall A cs, rw_cells psegs m A cs -> disjoint_from Wr A (Z.of_nat (cells_size cs)) ->
                 rw_cells psegs m2 A cs)
    by (intros A cs H Dj; eapply rw_cells_transport; [exact H| exact MR2| exact WR2| exact Dj]).
  unfold dinvB.
  set (stp := mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                     (dflush_of (bv_unsigned b))).
  exists t0', t1', t2', a2v, a3', a4', a5', a6', a7', t3', t4', t5', t6', m2,
    (P + Z.min N 3 + Z.min (N - Z.min N 3) 3 + Z.min (N - Z.min N 3 - Z.min (N - Z.min N 3) 3) 1),
    (N - Z.min N 3 - Z.min (N - Z.min N 3) 3 - Z.min (N - Z.min N 3 - Z.min (N - Z.min N 3) 3) 1),
    (skipn 1 (skipn 3 (skipn 3 rest))), st, mb, bd, c3, (done ++ [stp]).
  rewrite Nat2Z.inj_succ. unfold Z.succ. fold Kz.
  split; [replace (FB + 1136 + 24 * (Kz + 1)) with (FB + 1136 + 24 * Kz + 24) by lia; reflexivity|].
  split; [lia|].
  split.
  { split; [eapply rw_cells_transport; [exact CUR1| exact MU2| exact WM2|];
            cbn [disjoint_from cells_size csize]; repeat split; ldj|].
    split; [eapply ro_cells_transport; [exact DAT1| exact MU2|]; rewrite cs_c1, LEN1, Z2Nat.id by lia;
            cbn [disjoint_from]; repeat split; ldj|].
    split; [exact LEN1|]. split; lia. }
  split; [lia|]. split; [lia|].
  split; [exact PF|].
  split.
  { destruct (u8_rd8 (skipn 3 (skipn 3 rest))) as [RF RS].
    replace (8 - K)%nat with (S (7 - K)) in STEPS by lia. replace (8 - S K)%nat with (7 - K)%nat by lia.
    rewrite steps_step, <- RF, Eb, RS in STEPS. rewrite STEPS. cbn [fst snd]. rewrite <- app_assoc. reflexivity. }
  split; [rewrite length_app; cbn [length]; lia|].
  split; [apply XA; [exact SET| unfold Wr; cbn [disjoint_from settings_cells cells_size csize]; repeat split; ldj]|].
  split; [apply XA; [exact PL| unfold Wr; cbn [disjoint_from cells_size csize]; repeat split; ldj]|].
  split.
  { intros k Hk. destruct (Nat.eq_dec k K) as [->|NE].
    - rewrite (nth_snoc done _ dflt_step K LD). unfold step_cells, stp. cbn [st_in st_out st_flush].
      fold Kz.
      change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
              C4 (wz (dflush_of (bv_unsigned b)))]
        with ([C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536))] ++
              [C4 (wz (lfb_dfl (bv_unsigned b)))]).
      apply (rwc_join _ _ (FB + 1136 + 24 * Kz)); [| exact FL2| cbn [cells_size csize]; lia].
      eapply rw_cells_transport; [eapply rwc_eq; [exact VS| lia]| exact MU2| exact WM2|].
      cbn [disjoint_from cells_size csize]; repeat split; ldj.
    - rewrite app_nth1 by lia.
      apply XA; [apply DONE; lia| unfold Wr, step_cells; cbn [disjoint_from cells_size csize]; repeat split; ldj]. }
  split.
  { intros k Hk. destruct (JUNK k ltac:(lia)) as (x & y & z & H). exists x, y, z.
    apply XA; [exact H| unfold Wr; cbn [disjoint_from cells_size csize]; repeat split; ldj]. }
  split; [apply XA; [exact C64| unfold Wr; cbn [disjoint_from cells_size csize]; repeat split; ldj]|].
  split.
  { apply (itailB_xport Wr m m2 S1 FB IT MR2 WR2).
    - unfold Wr; cbn [disjoint_from]; repeat split; ldj.
    - intros k Hk. unfold Wr; cbn [disjoint_from]; repeat split; ldj.
    - unfold Wr; cbn [disjoint_from]; repeat split; ldj. }
  split; [eapply munch_trans; [exact MW1|]; eapply munch_weaken; [| exact MU2]; unfold WRB; sfp|].
  split; [exact (wmono_trans psegs m0 m1 m2 WW1 WM2)| exact MI2].
Qed.
