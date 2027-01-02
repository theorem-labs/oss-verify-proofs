(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.U_rt_plan_chain — the plan part of LLVMFuzzerTestOneInput (plain 1.3.1 image), chained from the G-W
      segments of U_rt_entry_plan and the callee walks of rt_settings_decode and rt_piece: from the entry, round
      the deflate and inflate steps' loops, to the mode dispatch, with the frame holding RtLoop's [plan_decode] of
      the input ([pc_plan]); and the same under implM, where the model's plan decode is pure ([pc_plan_implM]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage
  Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_piece Core.ZL2W.U_rt_settings_decode Core.ZL2W.U_rt_settings_decode_pf
  Core.ZL2W.U_rt_entry_plan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_cells_conv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImage.rt_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** 1. Cells *)

Lemma rwc_app : forall m A cs1 cs2,
  rw_cells psegs m A (cs1 ++ cs2) <->
  rw_cells psegs m A cs1 /\ rw_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] WR].
    pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
    destruct WR as (HA & HN & HW).
    split; [split; [split; assumption|] | split; [split; assumption|]].
    + split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i)%Z with (A + (Z.of_nat (cells_size cs1) + i))%Z by lia. apply HW. lia.
  - intros [[[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)]].
    pose proof (cells_bytes_length cs1 W1) as L1.
    split; [split; [split; assumption|] |].
    + split; [exact B1|]. rewrite L1. exact B2.
    + split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
      * apply HW1. lia.
      * replace (A + i)%Z with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1)))%Z by lia. apply HW2. lia.
Qed.

Lemma roc_app : forall m A cs1 cs2,
  ro_cells psegs m A (cs1 ++ cs2) <->
  ro_cells psegs m A cs1 /\ ro_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold ro_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, bytes_at_app.
  split.
  - intros [[W1 W2] [B1 B2]]. rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros [[W1 B1] [W2 B2]]. rewrite (cells_bytes_length cs1 W1). tauto.
Qed.

Lemma rwc_eq : forall m A B cs, rw_cells psegs m A cs -> A = B -> rw_cells psegs m B cs.
Proof. intros; subst; assumption. Qed.

Lemma roc_eq : forall m A B cs, ro_cells psegs m A cs -> A = B -> ro_cells psegs m B cs.
Proof. intros; subst; assumption. Qed.

Lemma rwc_join : forall m A B cs1 cs2,
  rw_cells psegs m A cs1 -> rw_cells psegs m B cs2 -> B = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegs m A (cs1 ++ cs2).
Proof. intros; subst; apply rwc_app; tauto. Qed.

Lemma cs_c1 : forall l, cells_size (map C1 l) = length l.
Proof. induction l as [|b l IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

(** a run of input bytes: its first [k] bytes, and the rest after them *)
Lemma roc_split : forall m P (l : list byte) k,
  ro_cells psegs m P (map C1 l) ->
  ro_cells psegs m P (map C1 (firstn k l))
  /\ ro_cells psegs m (P + Z.of_nat (length (firstn k l))) (map C1 (skipn k l)).
Proof.
  intros m P l k H. rewrite <- (firstn_skipn k l) in H. rewrite map_app in H. apply roc_app in H.
  rewrite cs_c1 in H. exact H.
Qed.

Lemma rwc_cut : forall m A n bs k j, rw_cells psegs m A [CB n bs] -> (k + j <= n)%nat ->
  rw_cells psegs m (A + Z.of_nat k) [CB j (firstn j (skipn k bs))].
Proof.
  intros m A n bs k j H Hkj.
  assert (L : length bs = n) by (destruct H as [[Hwf _] _]; cbn in Hwf; tauto).
  assert (E : rw_cells psegs m A
                ([CB k (firstn k bs)] ++ [CB j (firstn j (skipn k bs))] ++ [CB (n - k - j) (skipn (k + j) bs)])).
  { destruct H as [[Hwf Hb] Hw]. split; [split|].
    - cbn. rewrite !length_firstn, !length_skipn, L. repeat split; lia.
    - cbn [app cells_bytes cbytes]. rewrite app_nil_r. rewrite CB3_bytes by lia.
      cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. exact Hb.
    - cbn [app cells_size csize]. replace (k + (j + (n - k - j + 0)))%nat with n by lia.
      cbn [cells_size csize] in Hw. rewrite Nat.add_0_r in Hw. exact Hw. }
  apply rwc_app in E. destruct E as [_ E]. apply rwc_app in E. destruct E as [E _].
  cbn [cells_size csize] in E. rewrite Nat.add_0_r in E. exact E.
Qed.

Lemma rwc_w8 : forall m A n bs k, rw_cells psegs m A [CB n bs] -> (k + 8 <= n)%nat ->
  exists w : word, rw_cells psegs m (A + Z.of_nat k) [C8 w].
Proof.
  intros m A n bs k H Hk. pose proof (rwc_cut m A n bs k 8 H Hk) as E.
  exists (le_bytes_to_word (firstn 8 (skipn k bs))). exact (U_cells_conv.cc_cb8 psegs m _ [] [] _ E).
Qed.

Lemma rwc_w4 : forall m A n bs k, rw_cells psegs m A [CB n bs] -> (k + 4 <= n)%nat ->
  exists w : word, rw_cells psegs m (A + Z.of_nat k) [C4 w].
Proof.
  intros m A n bs k H Hk. pose proof (rwc_cut m A n bs k 4 H Hk) as E.
  exists (le_bytes_to_word (firstn 4 (skipn k bs))). exact (U_cells_conv.cc_cb4 psegs m _ [] [] _ E).
Qed.

(** a step slot not yet written: in, out (8 bytes each) and flush (4) *)
Definition slot_junk (m : mem) (A : Z) : Prop := exists a b c : word, rw_cells psegs m A [C8 a; C8 b; C4 c].

Lemma sj_xport : forall W m m' A, slot_junk m A -> munch W m m' -> wmono psegs m m' -> disjoint_from W A 20 ->
  slot_junk m' A.
Proof. intros W m m' A (a & b & c & H) MU WM D. exists a, b, c. eapply rw_cells_transport; eauto. Qed.

Lemma slot_of_cb : forall m A n bs (k : nat), rw_cells psegs m A [CB n bs] -> (k + 20 <= n)%nat ->
  slot_junk m (A + Z.of_nat k).
Proof.
  intros m A n bs k H Hk.
  destruct (rwc_w8 m A n bs k H ltac:(lia)) as [a Ha].
  destruct (rwc_w8 m A n bs (k + 8) H ltac:(lia)) as [b Hb].
  destruct (rwc_w4 m A n bs (k + 16) H ltac:(lia)) as [c Hc].
  exists a, b, c. change [C8 a; C8 b; C4 c] with ([C8 a] ++ [C8 b] ++ [C4 c]).
  apply (rwc_join _ _ (A + Z.of_nat k + 8)); [exact Ha| |cbn [cells_size csize]; lia].
  apply (rwc_join _ _ (A + Z.of_nat k + 16)); [eapply rwc_eq; [exact Hb| lia]| |cbn [cells_size csize]; lia].
  eapply rwc_eq; [exact Hc| lia].
Qed.

(** the slot's two halves, as the segments ask for them *)
Lemma sj_parts : forall m A, slot_junk m A ->
  exists a b c : word, rw_cells psegs m A [C8 a] /\ rw_cells psegs m (A + 8) [C8 b; C4 c].
Proof.
  intros m A (a & b & c & H). exists a, b, c. change [C8 a; C8 b; C4 c] with ([C8 a] ++ [C8 b; C4 c]) in H.
  apply rwc_app in H. destruct H as [H1 H2]. split; [exact H1|]. eapply rwc_eq; [exact H2| cbn; lia].
Qed.

(** the frame the entry carves, cut into the plan's slots *)
Lemma frame_split : forall m SP jk1 p n jk2 sv,
  rw_cells psegs m SP ([CB 440 jk1; C8 p; C8 n; CB 456 jk2] ++ sv) ->
  (exists j0, rw_cells psegs m (SP + 8) [CB 28 j0])
  /\ (exists x0 x1 x2 : word, rw_cells psegs m (SP + 36) [C4 x0; C4 x1; C4 x2])
  /\ (exists xni : word, rw_cells psegs m (SP + 48) [C4 xni])
  /\ (forall k, (0 <= k < 8)%nat -> slot_junk m (SP + 56 + 24 * Z.of_nat k))
  /\ (forall k, (0 <= k < 8)%nat -> slot_junk m (SP + 248 + 24 * Z.of_nat k))
  /\ rw_cells psegs m (SP + 440) [C8 p; C8 n]
  /\ (exists jk : list byte, rw_cells psegs m (SP + 456) [CB 456 jk])
  /\ rw_cells psegs m (SP + 912) sv.
Proof.
  intros m SP jk1 p n jk2 sv H.
  change ([CB 440 jk1; C8 p; C8 n; CB 456 jk2] ++ sv) with ([CB 440 jk1] ++ [C8 p; C8 n] ++ [CB 456 jk2] ++ sv) in H.
  apply rwc_app in H. destruct H as [HB H]. apply rwc_app in H. destruct H as [HC H].
  apply rwc_app in H. destruct H as [HJ HS]. cbn [cells_size csize] in HC, HJ, HS.
  split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - exists (firstn 28 (skipn 8 jk1)). eapply rwc_eq; [exact (rwc_cut m SP 440 jk1 8 28 HB ltac:(lia))| lia].
  - destruct (rwc_w4 m SP 440 jk1 36 HB ltac:(lia)) as [x0 H0].
    destruct (rwc_w4 m SP 440 jk1 40 HB ltac:(lia)) as [x1 H1].
    destruct (rwc_w4 m SP 440 jk1 44 HB ltac:(lia)) as [x2 H2].
    exists x0, x1, x2. change [C4 x0; C4 x1; C4 x2] with ([C4 x0] ++ [C4 x1] ++ [C4 x2]).
    apply (rwc_join _ _ (SP + 40)); [eapply rwc_eq; [exact H0| lia]| |cbn [cells_size csize]; lia].
    apply (rwc_join _ _ (SP + 44)); [eapply rwc_eq; [exact H1| lia]| |cbn [cells_size csize]; lia].
    eapply rwc_eq; [exact H2| lia].
  - destruct (rwc_w4 m SP 440 jk1 48 HB ltac:(lia)) as [x H0]. exists x. eapply rwc_eq; [exact H0| lia].
  - intros k Hk. replace (SP + 56 + 24 * Z.of_nat k) with (SP + Z.of_nat (56 + 24 * k)) by lia.
    apply (slot_of_cb m SP 440 jk1). exact HB. lia.
  - intros k Hk. replace (SP + 248 + 24 * Z.of_nat k) with (SP + Z.of_nat (248 + 24 * k)) by lia.
    apply (slot_of_cb m SP 440 jk1). exact HB. lia.
  - eapply rwc_eq; [exact HC| lia].
  - exists jk2. eapply rwc_eq; [exact HJ| lia].
  - eapply rwc_eq; [exact HS| lia].
Qed.

Lemma munch_step : forall W0 W m0 m m', munch W0 m0 m -> munch W m m' -> sub_fp W W0 -> munch W0 m0 m'.
Proof. intros. eapply munch_trans; [eassumption| eapply munch_weaken; eassumption]. Qed.

Ltac dj := cbn [disjoint_from]; repeat split; lia.
Ltac sfp := let x := fresh "x" in let H := fresh "H" in
  intros x H; cbn [outside] in *; repeat split; try exact I; lia.

(** ** 2. The model: RtLoop's reads, on the bytes at the cursor *)

Lemma sd_cut : forall l : list byte,
  fst (settings_decode (map (fun b => bv_unsigned b) (firstn 6 l)))
    = fst (settings_decode (map (fun b => bv_unsigned b) l))
  /\ snd (settings_decode (map (fun b => bv_unsigned b) l)) = map (fun b => bv_unsigned b) (skipn 6 l).
Proof. intros l. do 6 (destruct l as [|? l]; [split; reflexivity|]). split; reflexivity. Qed.

Lemma piece_cut : forall (l : list byte) mx,
  piece_val (firstn 3 l) mx = fst (piece_of (map (fun b => bv_unsigned b) l) mx)
  /\ snd (piece_of (map (fun b => bv_unsigned b) l) mx) = map (fun b => bv_unsigned b) (skipn 3 l).
Proof.
  intros l mx. destruct l as [|b0 [|b1 [|b2 l]]];
    unfold piece_val, piece_of, rd16, rd8; cbn [firstn skipn tl map fst snd u16_of];
    rewrite ?Z.mul_0_r, ?Z.add_0_r; (split; [|reflexivity]); f_equal; f_equal; ring.
Qed.

Lemma rd8_map : forall l : list byte,
  rd8 (map (fun b => bv_unsigned b) l)
  = match l with [] => (0, []) | b :: r => (bv_unsigned b, map (fun b => bv_unsigned b) r) end.
Proof. intros [|b l]; reflexivity. Qed.

Lemma dflush_lf : forall b, dflush_of b = lf_dfl b.
Proof. reflexivity. Qed.

Lemma iflush_lf : forall b, iflush_of b = lf_ifl b.
Proof. reflexivity. Qed.

Lemma piece_rng : forall bs, 1 <= piece_val bs 65536 <= 65536.
Proof. intros bs. unfold piece_val. pose proof (Z.mod_pos_bound (Z.shiftr (u16_of (tl bs)) (match bs with b :: _ => bv_unsigned b | [] => 0 end mod 17)) 65536). lia. Qed.

(** the settings, the mode byte and the nd byte, read off the input [c], leave [c3] *)
Definition pfx (c : list Z) (st : rt_settings) (mb bd : Z) (c3 : list Z) : Prop :=
  exists c1 c2, settings_decode c = (st, c1) /\ rd8 c1 = (mb, c2) /\ rd8 c2 = (bd, c3).

Definition step_cells (st : rt_step) : list cell := [C8 (wz (st_in st)); C8 (wz (st_out st)); C4 (wz (st_flush st))].
Definition dflt_step : rt_step := mkStep 1 1 RZ_NO_FLUSH.

(** ** 3. The deflate steps' loop head *)

(** the cursor at [SP + 440] and the bytes it points at, below the stack floor *)
Definition cur_ok (m : mem) (SP lo P N : Z) (rest : list byte) : Prop :=
  rw_cells psegs m (SP + 440) [C8 (wz P); C8 (wz N)] /\ ro_cells psegs m P (map C1 rest)
  /\ length rest = Z.to_nat N /\ 0 <= P /\ 0 <= N /\ P + N + 8 <= lo.

(** the frame's slots the deflate loop does not touch *)
Definition itail (m : mem) (SP : Z) (sv : list cell) : Prop :=
  (exists xni : word, rw_cells psegs m (SP + 48) [C4 xni])
  /\ (forall k, (0 <= k < 8)%nat -> slot_junk m (SP + 248 + 24 * Z.of_nat k))
  /\ (exists jk : list byte, rw_cells psegs m (SP + 456) [CB 456 jk])
  /\ rw_cells psegs m (SP + 912) sv.

Lemma itail_xport : forall W m m' SP sv, itail m SP sv -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (SP + 48) 4 -> (forall k, (0 <= k < 8)%nat -> disjoint_from W (SP + 248 + 24 * Z.of_nat k) 20) ->
  disjoint_from W (SP + 456) (456 + Z.of_nat (cells_size sv)) ->
  itail m' SP sv.
Proof.
  intros W m m' SP sv ((xni & H1) & H2 & (jk & H3) & H4) MU WM D1 D2 D3.
  split; [|split; [|split]].
  - exists xni. eapply rw_cells_transport; eauto.
  - intros k Hk. eapply sj_xport; [apply H2; exact Hk| exact MU| exact WM| apply D2; exact Hk].
  - exists jk. eapply rw_cells_transport; eauto. cbn [cells_size csize]. clear -D3.
    induction W as [|[l h] W IH]; cbn in *; [exact I|]. destruct D3 as [D3a D3b]. split; [lia| exact (IH D3b)].
  - eapply rw_cells_transport; eauto. clear -D3.
    induction W as [|[l h] W IH]; cbn in *; [exact I|]. destruct D3 as [D3a D3b]. split; [lia| exact (IH D3b)].
Qed.

(** The loop head, before step [K]'s first rt_piece: the registers as the segments leave them, the cursor, the
    settings and the mode / nd cells from [c]'s prefix, steps [0, K) written and equal to the first [K] of
    [steps_of 8 dflush_of c3], the rest of them still to read from the cursor. *)
Definition dinv (gp tp s6 s7 s8 s9 s10 s11 fp : word) (Fr : bvmap 5 word) (fc : bv 32) (lo : Z) (m0 : mem)
    (c : list Z) (sv : list cell) (CD CE : Z) (K : nat) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte)
         (st : rt_settings) (mb bd : Z) (c3 : list Z) (done : list rt_step),
    ms = MS (mkR (wz lf_ret_d1) fp gp tp t0 t1 t2 (wz (Z.of_nat K)) (wz (7 - Z.of_nat K)) (wz (bv_unsigned fp + 440))
                 (wz 65536) a2 a3 a4 a5 a6 a7 (wz (bv_unsigned fp + 72 + 24 * Z.of_nat K)) (wz 205)
                 (wz (bv_unsigned fp + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            Fr (wz rt_piece_entry) fc None m (seg_rom psegs)
    /\ (K <= 7)%nat /\ 0 <= lo /\ lo + 32 <= bv_unsigned fp /\ bv_unsigned fp + 992 <= 2 ^ 64
    /\ cur_ok m (bv_unsigned fp) lo P N rest /\ CD <= P /\ P + N = CE
    /\ pfx c st mb bd c3
    /\ steps_of RT_STEPS dflush_of c3
       = (done ++ fst (steps_of (8 - K) dflush_of (map (fun b => bv_unsigned b) rest)),
          snd (steps_of (8 - K) dflush_of (map (fun b => bv_unsigned b) rest)))
    /\ length done = K
    /\ rw_cells psegs m (bv_unsigned fp + 8) (settings_cells st)
    /\ rw_cells psegs m (bv_unsigned fp + 36) [C4 (wz (lf_fm mb)); C4 (wz (lf_fl mb)); C4 (wz (lf_n8 bd))]
    /\ (forall k, (0 <= k < K)%nat ->
          rw_cells psegs m (bv_unsigned fp + 56 + 24 * Z.of_nat k) (step_cells (nth k done dflt_step)))
    /\ (forall k, (K <= k < 8)%nat -> slot_junk m (bv_unsigned fp + 56 + 24 * Z.of_nat k))
    /\ itail m (bv_unsigned fp) sv
    /\ stk psegs m lo (bv_unsigned fp)
    /\ munch [(bv_unsigned fp - 32, bv_unsigned fp + 992)] m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.


Lemma roc_nil : forall m A, 0 <= A <= 2 ^ 64 -> ro_cells psegs m A [].
Proof. intros m A H. split; [exact I|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. Qed.

(** the loop head at step 0, from what the three mode-byte segments leave *)
Lemma dinv0_intro : forall (gp tp s6 s7 s8 s9 s10 s11 fp : word) Fr fc lo m0 c sv CD CE
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m P N rest st mb bd c3,
  0 <= lo -> lo + 32 <= bv_unsigned fp -> bv_unsigned fp + 992 <= 2 ^ 64 ->
  cur_ok m (bv_unsigned fp) lo P N rest -> CD <= P -> P + N = CE ->
  pfx c st mb bd c3 -> c3 = map (fun b => bv_unsigned b) rest ->
  rw_cells psegs m (bv_unsigned fp + 8) (settings_cells st) ->
  rw_cells psegs m (bv_unsigned fp + 36) [C4 (wz (lf_fm mb)); C4 (wz (lf_fl mb)); C4 (wz (lf_n8 bd))] ->
  (forall k, (0 <= k < 8)%nat -> slot_junk m (bv_unsigned fp + 56 + 24 * Z.of_nat k)) ->
  itail m (bv_unsigned fp) sv -> stk psegs m lo (bv_unsigned fp) ->
  munch [(bv_unsigned fp - 32, bv_unsigned fp + 992)] m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
  dinv gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE 0
    (MS (mkR (wz lf_ret_d1) fp gp tp t0 t1 t2 (wz 0) (wz 7) (wz (bv_unsigned fp + 440)) (wz 65536)
             a2 a3 a4 a5 a6 a7 (wz (bv_unsigned fp + 72)) (wz 205) (wz (bv_unsigned fp + 56)) (wz lf_dtab)
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) Fr (wz rt_piece_entry) fc None m (seg_rom psegs)).
Proof.
  intros until c3. intros L0 L1 L2 CUR CDP CEP PF EC3 SET PL FD IT ST MU WM MI.
  unfold dinv. exists t0, t1, t2, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m, P, N, rest, st, mb, bd, c3, [].
  split; [cbn [Z.of_nat]; rewrite Z.mul_0_r, Z.add_0_r; reflexivity|].
  split; [lia|]. split; [exact L0|]. split; [exact L1|]. split; [exact L2|]. split; [exact CUR|]. split; [exact CDP|]. split; [exact CEP|]. split; [exact PF|].
  split; [subst c3; cbn [app Nat.sub]; unfold RT_STEPS; destruct (steps_of 8 dflush_of _); reflexivity|].
  split; [reflexivity|]. split; [exact SET|]. split; [exact PL|].
  split; [intros k Hk; lia|]. split; [intros k Hk; apply FD; lia|].
  split; [exact IT|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** ** 4. The prefix: entry, rt_settings_decode, the mode and nd bytes, to the deflate loop's head *)

Theorem pc_prefix : forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (Fr : bvmap 5 word) (fc : bv 32) (m : mem) (lo D SZ : Z) (bs : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp - 992 ->
    0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
    ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ ->
    mem_inv psegs m ->
    evt psegs (dinv gp tp s6 s7 s8 s9 s10 s11 (wz (bv_unsigned sp - 992)) Fr fc lo m
                 (map (fun b => bv_unsigned b) bs) (lf_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8) D (D + SZ) 0)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Fr (wz rt_entry_entry) fc None m (seg_rom psegs)).
Proof.
  intros until bs. intros ST LO HD HSZ HDL DAT LEN MI.
  pose proof ST as (LO0 & SPH & _).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  set (fp := wz (bv_unsigned sp - 992)).
  assert (HFP : bv_unsigned fp = bv_unsigned sp - 992) by (apply unsigned_lit; lia).
  pose proof lf_s1_proof as S1. unfold lf_s1_stmt in S1.
  eapply evt_cut; [eapply S1; [exact ST| lia| lia| lia| exact MI]|].
  intros ms1 (jk1 & jk2 & a2' & m1 & -> & FR & ST1 & MU1 & WM1 & MI1).
  unfold lf_p0, lf_n0 in FR. rewrite (proj2 (Z.eqb_neq D 0)) in FR by lia.
  change (if false then lf_empty else D) with D in FR. change (if false then 0 else SZ) with SZ in FR.
  apply frame_split in FR.
  destruct FR as ((j0 & FS) & (x0 & x1 & x2 & FM) & FNI & FD & FI & FC & FJ & FSV).
  set (SP := bv_unsigned sp - 992) in *.
  assert (ESP : SP = bv_unsigned sp - 992) by reflexivity.
  assert (DAT1 : ro_cells psegs m1 D (map C1 bs)).
  { eapply ro_cells_transport; [exact DAT| exact MU1|]. rewrite cs_c1. dj. }
  (* rt_settings_decode *)
  pose proof rt_settings_decode_proof_h as SD. unfold rt_settings_decode_stmt in SD.
  destruct (roc_split m1 D bs 6 DAT1) as [DAT6 DATR].
  assert (L6 : length (firstn 6 bs) = Z.to_nat (Z.min SZ 6)) by (rewrite length_firstn; lia).
  change (wz rt_settings_decode_entry) with (wz rt_settings_decode_entry0).
  eapply evt_cut.
  { apply (SD (wz lf_ret_sd) fp gp tp t0 t1 t2 s0 s1 (wz (SP + 440)) (wz (SP + 8)) a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m1 (SP + 440) (SP + 8) D SZ (firstn 6 bs) j0);
      first [reflexivity| assumption| lia]. }
  intros ms2 (t0' & t1' & t2' & a0' & a1' & a2'' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 &
              -> & MU2 & WM2 & MI2 & CUR2 & SET2).
  rewrite ret_pc_even by (unfold lf_ret_sd; first [lia| reflexivity]).
  destruct (sd_cut bs) as [SDF SDS]. rewrite SDF in SET2.
  assert (LB1 : length (skipn 6 bs) = Z.to_nat (SZ - Z.min SZ 6)) by (rewrite length_skipn; lia).
  assert (P1E : D + Z.of_nat (length (firstn 6 bs)) = D + Z.min SZ 6) by (rewrite length_firstn; lia).
  rewrite P1E in DATR.
  (* the frame's other slots, carried over rt_settings_decode *)
  assert (FM2 : rw_cells psegs m2 (SP + 36) [C4 x0; C4 x1; C4 x2])
    by (eapply rw_cells_transport; [exact FM| exact MU2| exact WM2| cbn [cells_size csize]; dj]).
  assert (DATR2 : ro_cells psegs m2 (D + Z.min SZ 6) (map C1 (skipn 6 bs)))
    by (eapply ro_cells_transport; [exact DATR| exact MU2| rewrite cs_c1; dj]).
  assert (IT2 : itail m2 SP (lf_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8)).
  { eapply itail_xport; [split; [exact FNI|split; [exact FI|split; [exact FJ| exact FSV]]]| exact MU2| exact WM2|..].
    - dj.
    - intros k Hk. dj.
    - cbn [lf_saved cells_size csize]. dj. }
  assert (FD2 : forall k, (0 <= k < 8)%nat -> slot_junk m2 (SP + 56 + 24 * Z.of_nat k)).
  { intros k Hk. eapply sj_xport; [apply FD; exact Hk| exact MU2| exact WM2| dj]. }
  assert (ST2 : stk psegs m2 lo SP) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| dj]).
  assert (MU12 : munch [(SP - 32, SP + 992)] m m2).
  { eapply munch_step; [eapply munch_step; [exact (munch_refl _ m)| exact MU1| sfp]| exact MU2| sfp]. }
  assert (WM12 : wmono psegs m m2) by (eapply wmono_trans; eauto).
  (* the mode and nd bytes: two or more left, one, or none *)
  set (N1 := SZ - Z.min SZ 6) in *.
  set (P1 := D + Z.min SZ 6) in *.
  assert (EN1 : N1 = SZ - Z.min SZ 6) by reflexivity.
  assert (EP1 : P1 = D + Z.min SZ 6) by reflexivity.
  assert (CASES : 2 <= N1 \/ N1 = 1 \/ N1 = 0) by lia.
  assert (PF0 : forall c1, snd (settings_decode (map (fun b => bv_unsigned b) bs)) = c1 ->
            settings_decode (map (fun b => bv_unsigned b) bs)
            = (fst (settings_decode (map (fun b => bv_unsigned b) bs)), c1)).
  { intros c1 <-. destruct (settings_decode _); reflexivity. }
  destruct CASES as [C2|[C1|C0]].
  - destruct (skipn 6 bs) as [|b0 [|b1 rest]] eqn:EB1; try rewrite EB1 in LB1; try rewrite EB1 in SDS;
      try rewrite EB1 in DATR2; cbn [length] in LB1; try lia.
    pose proof lf_s2b_proof as S2. unfold lf_s2b_stmt in S2.
    destruct (ro_c1_split m2 P1 b0 (b1 :: rest) DATR2) as [RB0 DR1].
    destruct (ro_c1_split m2 (P1 + 1) b1 rest DR1) as [RB1 DR2].
    assert (RB01 : ro_cells psegs m2 P1 [C1 b0; C1 b1]).
    { change [C1 b0; C1 b1] with ([C1 b0] ++ [C1 b1]). apply roc_app. split; [exact RB0|]. exact RB1. }
    eapply evt_cut.
    { apply (S2 (wz lf_ret_sd) fp gp tp t0' t1' t2' s0 s1 a0' a1' a2'' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3' t4' t5' t6' x0 x1 x2 b0 b1 Fr fc m2 P1 N1); rewrite ?HFP; first [assumption| lia]. }
    intros ms3 (a2s & a3s & a4s & m3 & -> & CUR3 & PL3 & MU3 & WM3 & MI3).
    apply evt_done. rewrite HFP in CUR3, PL3, MU3.
    apply dinv0_intro with (P := P1 + 2) (N := N1 - 2) (rest := rest) (mb := bv_unsigned b0) (bd := bv_unsigned b1)
                           (st := fst (settings_decode (map (fun b => bv_unsigned b) bs)))
                           (c3 := map (fun b => bv_unsigned b) rest); rewrite ?HFP.
    + exact LO0.
    + lia.
    + lia.
    + split; [exact CUR3|]. split; [eapply ro_cells_transport; [eapply roc_eq; [exact DR2| lia]| exact MU3|];
        rewrite cs_c1; dj|]. split; [lia|]. lia.
    + lia.
    + lia.
    + exists (snd (settings_decode (map (fun b => bv_unsigned b) bs))), (bv_unsigned b1 :: map (fun b => bv_unsigned b) rest).
      split; [apply PF0; reflexivity|]. rewrite SDS. split; reflexivity.
    + reflexivity.
    + eapply rw_cells_transport; [exact SET2| exact MU3| exact WM3| cbn [settings_cells cells_size csize]; dj].
    + exact PL3.
    + intros k Hk. eapply sj_xport; [apply FD2; exact Hk| exact MU3| exact WM3| dj].
    + eapply itail_xport; [exact IT2| exact MU3| exact WM3| dj| intros k Hk; dj| cbn [lf_saved cells_size csize]; dj].
    + eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| dj].
    + eapply munch_step; [exact MU12| exact MU3| sfp].
    + eapply wmono_trans; eauto.
    + exact MI3.
  - destruct (skipn 6 bs) as [|b0 [|b1 rest]] eqn:EB1; try rewrite EB1 in LB1; try rewrite EB1 in SDS;
      try rewrite EB1 in DATR2; cbn [length] in LB1; try lia.
    pose proof lf_s2a_proof as S2. unfold lf_s2a_stmt in S2.
    destruct (ro_c1_split m2 P1 b0 [] DATR2) as [RB0 DR1].
    rewrite C1 in CUR2.
    eapply evt_cut.
    { apply (S2 (wz lf_ret_sd) fp gp tp t0' t1' t2' s0 s1 a0' a1' a2'' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3' t4' t5' t6' x0 x1 x2 b0 Fr fc m2 P1); rewrite ?HFP; first [assumption| lia]. }
    intros ms3 (a2s & a3s & a4s & m3 & -> & CUR3 & PL3 & MU3 & WM3 & MI3).
    apply evt_done. rewrite HFP in CUR3, PL3, MU3.
    apply dinv0_intro with (P := P1 + 1) (N := 0) (rest := []) (mb := bv_unsigned b0) (bd := 0) (c3 := [])
                           (st := fst (settings_decode (map (fun b => bv_unsigned b) bs))); rewrite ?HFP.
    + exact LO0.
    + lia.
    + lia.
    + split; [exact CUR3|]. split; [apply roc_nil; lia|]. split; [reflexivity|]. lia.
    + lia.
    + lia.
    + exists (snd (settings_decode (map (fun b => bv_unsigned b) bs))), [].
      split; [apply PF0; reflexivity|]. rewrite SDS. split; reflexivity.
    + reflexivity.
    + eapply rw_cells_transport; [exact SET2| exact MU3| exact WM3| cbn [settings_cells cells_size csize]; dj].
    + exact PL3.
    + intros k Hk. eapply sj_xport; [apply FD2; exact Hk| exact MU3| exact WM3| dj].
    + eapply itail_xport; [exact IT2| exact MU3| exact WM3| dj| intros k Hk; dj| cbn [lf_saved cells_size csize]; dj].
    + eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| dj].
    + eapply munch_step; [exact MU12| exact MU3| sfp].
    + eapply wmono_trans; eauto.
    + exact MI3.
  - destruct (skipn 6 bs) as [|b0 rest] eqn:EB1; try rewrite EB1 in LB1; try rewrite EB1 in SDS;
      try rewrite EB1 in DATR2; cbn [length] in LB1; try lia.
    pose proof lf_s2z_proof as S2. unfold lf_s2z_stmt in S2.
    rewrite C0 in CUR2.
    eapply evt_cut.
    { apply (S2 (wz lf_ret_sd) fp gp tp t0' t1' t2' s0 s1 a0' a1' a2'' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3' t4' t5' t6' x0 x1 x2 Fr fc m2 P1); rewrite ?HFP; first [assumption| lia]. }
    intros ms3 (m3 & -> & CUR3 & PL3 & MU3 & WM3 & MI3).
    apply evt_done. rewrite HFP in CUR3, PL3, MU3.
    apply dinv0_intro with (P := P1) (N := 0) (rest := []) (mb := 0) (bd := 0) (c3 := [])
                           (st := fst (settings_decode (map (fun b => bv_unsigned b) bs))); rewrite ?HFP.
    + exact LO0.
    + lia.
    + lia.
    + split; [exact CUR3|]. split; [apply roc_nil; lia|]. split; [reflexivity|]. lia.
    + lia.
    + lia.
    + exists (snd (settings_decode (map (fun b => bv_unsigned b) bs))), [].
      split; [apply PF0; reflexivity|]. rewrite SDS. split; reflexivity.
    + reflexivity.
    + eapply rw_cells_transport; [exact SET2| exact MU3| exact WM3| cbn [settings_cells cells_size csize]; dj].
    + exact PL3.
    + intros k Hk. eapply sj_xport; [apply FD2; exact Hk| exact MU3| exact WM3| dj].
    + eapply itail_xport; [exact IT2| exact MU3| exact WM3| dj| intros k Hk; dj| cbn [lf_saved cells_size csize]; dj].
    + eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| dj].
    + eapply munch_step; [exact MU12| exact MU3| sfp].
    + eapply wmono_trans; eauto.
    + exact MI3.
Qed.

(** ** 5. Round the deflate steps' loop *)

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

(** one step read off the bytes at the cursor *)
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

(** the bytes left after rt_piece moved the cursor over (at most) three of them *)
Lemma cur_move3 : forall m P N (rest : list byte),
  ro_cells psegs m P (map C1 rest) -> length rest = Z.to_nat N -> 0 <= N ->
  ro_cells psegs m (P + Z.min N 3) (map C1 (skipn 3 rest))
  /\ length (skipn 3 rest) = Z.to_nat (N - Z.min N 3)
  /\ length (firstn 3 rest) = Z.to_nat (Z.min N 3).
Proof.
  intros m P N rest H L HN. destruct (roc_split m P rest 3 H) as [_ H2].
  rewrite length_firstn in H2. rewrite length_firstn, length_skipn.
  split; [eapply roc_eq; [exact H2| lia]|]. split; lia.
Qed.

Theorem pc_dloop : forall (gp tp s6 s7 s8 s9 s10 s11 fp : word) Fr fc lo m0 c sv CD CE K ms,
  (K < 7)%nat ->
  dinv gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE K ms ->
  evt psegs (dinv gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE (S K)) ms.
Proof.
  intros until ms. intros HK INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   done & -> & HK7 & L0 & L1 & L2 & (CUR & DAT & LEN & HP & HN & HPN) & CDP & CEP & PF & STEPS & LD & SET & PL &
                   DONE & JUNK & IT & ST & MU & WM & MI).
  set (SP := bv_unsigned fp) in *.
  assert (ESP : SP = bv_unsigned fp) by reflexivity.
  set (Kz := Z.of_nat K) in *.
  assert (EKz : Kz = Z.of_nat K) by reflexivity.
  assert (UA0 : bv_unsigned (wz (SP + 440)) = SP + 440) by (apply unsigned_lit; lia).
  pose proof rt_piece_proof as RP. unfold rt_piece_stmt in RP.
  (* step K's slot, in the halves the segments write *)
  destruct (sj_parts m (SP + 56 + 24 * Kz) (JUNK K ltac:(lia))) as (xin & xout & xfl & SIN & SOUT).
  (* first rt_piece: d[K].in *)
  destruct (roc_split m P rest 3 DAT) as [D3 _].
  destruct (cur_move3 m P N rest DAT LEN HN) as (DR1 & LR1 & LF1).
  eapply evt_cut.
  { apply (RP (wz lf_ret_d1) fp gp tp t0 t1 t2 (wz Kz) (wz (7 - Kz)) (wz (SP + 440)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz (SP + 72 + 24 * Kz)) (wz 205) (wz (SP + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             Fr fc m lo P N 65536 (firstn 3 rest)); rewrite ?UA0; first [reflexivity| assumption| lia]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & MU1 & WM1 & MI1 & ST1 & CUR1).
  rewrite UA0 in MU1, CUR1.
  rewrite ret_pc_even by (unfold lf_ret_d1; first [lia| reflexivity]).
  pose proof (piece_rng (firstn 3 rest)) as PR1.
  (* s3 *)
  pose proof lf_s3_proof as S3. unfold lf_s3_stmt in S3.
  assert (SIN1 : rw_cells psegs m1 (SP + 72 + 24 * Kz + -16) [C8 xin]).
  { eapply rw_cells_transport; [eapply rwc_eq; [exact SIN| lia]| exact MU1| exact WM1| cbn [cells_size csize]; dj]. }
  eapply evt_cut.
  { apply (S3 (wz lf_ret_d1) fp gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' xin
             Fr fc m1 Kz (SP + 72 + 24 * Kz) (piece_val (firstn 3 rest) 65536)); first [reflexivity| assumption| lia]. }
  intros ms2 (m2 & -> & VIN2 & MU2 & WM2 & MI2).
  (* second rt_piece: d[K].out *)
  set (P1 := P + Z.min N 3) in *.
  set (N1 := N - Z.min N 3) in *.
  assert (EP1 : P1 = P + Z.min N 3) by reflexivity.
  assert (EN1 : N1 = N - Z.min N 3) by reflexivity.
  assert (CUR2 : rw_cells psegs m2 (SP + 440) [C8 (wz P1); C8 (wz N1)]).
  { eapply rw_cells_transport; [exact CUR1| exact MU2| exact WM2| cbn [cells_size csize]; dj]. }
  assert (DR12 : ro_cells psegs m2 P1 (map C1 (skipn 3 rest))).
  { eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR1| exact MU1| rewrite cs_c1; dj]| exact MU2|].
    rewrite cs_c1. dj. }
  assert (ST2 : stk psegs m2 lo SP) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| dj]).
  destruct (roc_split m2 P1 (skipn 3 rest) 3 DR12) as [D3b _].
  destruct (cur_move3 m2 P1 N1 (skipn 3 rest) DR12 LR1 ltac:(lia)) as (DR2 & LR2 & LF2).
  eapply evt_cut.
  { apply (RP (wz lf_ret_d2) fp gp tp t0' t1' t2' (wz Kz) (wz (7 - Kz)) (wz (SP + 440)) (wz 65536) a2' a3' a4' a5' a6'
             a7' (wz (SP + 72 + 24 * Kz)) (wz 205) (wz (SP + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
             Fr fc m2 lo P1 N1 65536 (firstn 3 (skipn 3 rest))); rewrite ?UA0; first [reflexivity| assumption| lia]. }
  intros ms3 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 &
              -> & MU3 & WM3 & MI3 & ST3 & CUR3).
  rewrite UA0 in MU3, CUR3.
  rewrite ret_pc_even by (unfold lf_ret_d2; first [lia| reflexivity]).
  pose proof (piece_rng (firstn 3 (skipn 3 rest))) as PR2.
  set (P2 := P1 + Z.min N1 3) in *.
  set (N2 := N1 - Z.min N1 3) in *.
  assert (EP2 : P2 = P1 + Z.min N1 3) by reflexivity.
  assert (EN2 : N2 = N1 - Z.min N1 3) by reflexivity.
  assert (DR23 : ro_cells psegs m3 P2 (map C1 (skipn 3 (skipn 3 rest)))).
  { eapply ro_cells_transport; [exact DR2| exact MU3| rewrite cs_c1; dj]. }
  assert (SOUT3 : rw_cells psegs m3 (SP + 72 + 24 * Kz + -8) [C8 xout; C4 xfl]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [eapply rwc_eq; [exact SOUT| lia]| exact MU1| exact WM1| cbn [cells_size csize]; dj]| exact MU2| exact WM2|
      cbn [cells_size csize]; dj]| exact MU3| exact WM3| cbn [cells_size csize]; dj]. }
  assert (VIN3 : rw_cells psegs m3 (SP + 72 + 24 * Kz + -16) [C8 (wz (piece_val (firstn 3 rest) 65536))]).
  { eapply rw_cells_transport; [exact VIN2| exact MU3| exact WM3| cbn [cells_size csize]; dj]. }
  (* what stays, carried from m to m3 *)
  assert (X3 : forall A cs, rw_cells psegs m A cs ->
             disjoint_from [(SP - 32, SP); (SP + 440, SP + 440 + 16)] A (Z.of_nat (cells_size cs)) ->
             disjoint_from [(SP + 72 + 24 * Kz + -16, SP + 72 + 24 * Kz + -8)] A (Z.of_nat (cells_size cs)) ->
             rw_cells psegs m3 A cs).
  { intros A cs H D1 D2. eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [exact H| exact MU1| exact WM1| exact D1]| exact MU2| exact WM2| exact D2]| exact MU3| exact WM3| exact D1]. }
  assert (SJ3 : forall A, slot_junk m A -> disjoint_from [(SP - 32, SP); (SP + 440, SP + 440 + 16)] A 20 ->
             disjoint_from [(SP + 72 + 24 * Kz + -16, SP + 72 + 24 * Kz + -8)] A 20 -> slot_junk m3 A).
  { intros A (a & b & cc & H) D1 D2. exists a, b, cc. apply X3; [exact H| exact D1| exact D2]. }
  assert (MU03 : munch [(SP - 32, SP + 992)] m0 m3).
  { eapply munch_step; [eapply munch_step; [eapply munch_step; [exact MU| exact MU1| sfp]| exact MU2| sfp]| exact MU3|
      sfp]. }
  assert (WM03 : wmono psegs m0 m3) by (eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; eauto|]|]; eauto).
  (* the model's step K *)
  replace (8 - K)%nat with (S (7 - K)) in STEPS by lia.
  rewrite steps_step in STEPS.
  (* the flush byte: one left, or none *)
  assert (CASES : 1 <= N2 \/ N2 = 0) by lia.
  destruct CASES as [C1|C0].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; try rewrite ER2 in DR23; try rewrite ER2 in LR2;
      try rewrite ER2 in STEPS; cbn [length] in LR2; [lia|].
    pose proof lf_s4l_proof as S4. unfold lf_s4l_stmt in S4.
    destruct (ro_c1_split m3 P2 b rest3 DR23) as [RB DR3].
    eapply evt_cut.
    { apply (S4 (wz lf_ret_d2) fp gp tp t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s6 s7 s8 s9 s10 s11 t3'' t4''
               t5'' t6'' xout xfl b Fr fc m3 Kz (SP + 72 + 24 * Kz) (piece_val (firstn 3 (skipn 3 rest)) 65536) P2 N2);
        first [reflexivity| assumption| lia]. }
    intros ms4 (a2s & a3s & a4s & a5s & m4 & -> & CUR4 & FL4 & MU4 & WM4 & MI4).
    assert (X4 : forall A cs, rw_cells psegs m A cs ->
               disjoint_from [(SP - 32, SP); (SP + 440, SP + 440 + 16)] A (Z.of_nat (cells_size cs)) ->
               disjoint_from [(SP + 72 + 24 * Kz + -16, SP + 72 + 24 * Kz + 4)] A (Z.of_nat (cells_size cs)) ->
               rw_cells psegs m4 A cs).
    { intros A cs H D1 D2. eapply rw_cells_transport; [apply X3; [exact H| exact D1|]| exact MU4| exact WM4|].
      - clear -D2. cbn [disjoint_from] in *. repeat split; lia.
      - clear -D1 D2 ESP. cbn [disjoint_from] in *. repeat split; lia. }
    apply evt_done. unfold dinv.
    exists t0'', t1'', t2'', a2s, a3s, a4s, a5s, a6'', a7'', t3'', t4'', t5'', t6'', m4, (P2 + 1), (N2 - 1), rest3, st,
      mb, bd, c3, (done ++ [mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                                   (dflush_of (bv_unsigned b))]).
    rewrite <- ESP. rewrite Nat2Z.inj_succ. unfold Z.succ. fold Kz.
    split; [replace (SP + 72 + 24 * (Kz + 1)) with (SP + 72 + 24 * Kz + 24) by lia; reflexivity|].
    split; [lia|]. split; [exact L0|]. split; [lia|]. split; [lia|].
    split.
    { split; [exact CUR4|]. split.
      - eapply ro_cells_transport; [exact DR3| exact MU4|]. rewrite cs_c1. dj.
      - split; [lia|]. lia. }
    split; [lia|]. split; [lia|]. split; [exact PF|].
    split.
    { rewrite STEPS. cbn [rd8 map fst snd]. rewrite <- app_assoc. reflexivity. }
    split; [rewrite length_app; cbn [length]; lia|].
    split; [apply X4; [exact SET| cbn [settings_cells cells_size csize]; dj| cbn [settings_cells cells_size csize]; dj]|].
    split; [apply X4; [exact PL| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
    split.
    { intros k Hk. destruct (Nat.eq_dec k K) as [->|NE].
      - rewrite (nth_snoc done _ dflt_step K LD). unfold step_cells. cbn [st_in st_out st_flush].
        rewrite dflush_lf.
        change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
          C4 (wz (lf_dfl (bv_unsigned b)))] with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++
          [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536)); C4 (wz (lf_dfl (bv_unsigned b)))]).
        apply (rwc_join _ _ (SP + 72 + 24 * Kz + -8)).
        + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN3| lia]| exact MU4| exact WM4| cbn [cells_size csize]; dj].
        + exact FL4.
        + cbn [cells_size csize]. lia.
      - rewrite app_nth1 by lia.
        apply X4; [apply DONE; lia| unfold step_cells; cbn [cells_size csize]; dj|
                   unfold step_cells; cbn [cells_size csize]; dj]. }
    split.
    { intros k Hk. eapply sj_xport; [apply SJ3; [apply JUNK; lia| dj| dj]| exact MU4| exact WM4| dj]. }
    split.
    { eapply itail_xport; [eapply itail_xport; [eapply itail_xport; [eapply itail_xport; [exact IT| exact MU1| exact WM1|..]
        | exact MU2| exact WM2|..]| exact MU3| exact WM3|..]| exact MU4| exact WM4|..];
        first [dj| (intros k Hk; dj)]. }
    split; [eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| dj]|].
    split; [eapply munch_step; [exact MU03| exact MU4| sfp]|].
    split; [eapply wmono_trans; eauto| exact MI4].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; try rewrite ER2 in DR23; try rewrite ER2 in LR2;
      try rewrite ER2 in STEPS; cbn [length] in LR2; [|lia].
    pose proof lf_s4lz_proof as S4. unfold lf_s4lz_stmt in S4.
    rewrite C0 in CUR3.
    eapply evt_cut.
    { apply (S4 (wz lf_ret_d2) fp gp tp t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s6 s7 s8 s9 s10 s11 t3'' t4''
               t5'' t6'' xout xfl Fr fc m3 Kz (SP + 72 + 24 * Kz) (piece_val (firstn 3 (skipn 3 rest)) 65536) P2);
        first [reflexivity| assumption| lia]. }
    intros ms4 (m4 & -> & FL4 & MU4 & WM4 & MI4).
    assert (X4 : forall A cs, rw_cells psegs m A cs ->
               disjoint_from [(SP - 32, SP); (SP + 440, SP + 440 + 16)] A (Z.of_nat (cells_size cs)) ->
               disjoint_from [(SP + 72 + 24 * Kz + -16, SP + 72 + 24 * Kz + 4)] A (Z.of_nat (cells_size cs)) ->
               rw_cells psegs m4 A cs).
    { intros A cs H D1 D2. eapply rw_cells_transport; [apply X3; [exact H| exact D1|]| exact MU4| exact WM4|].
      - clear -D2. cbn [disjoint_from] in *. repeat split; lia.
      - clear -D2. cbn [disjoint_from] in *. repeat split; lia. }
    apply evt_done. unfold dinv.
    exists t0'', t1'', t2'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m4, P2, 0, [], st,
      mb, bd, c3, (done ++ [mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                                   (dflush_of 0)]).
    rewrite <- ESP. rewrite Nat2Z.inj_succ. unfold Z.succ. fold Kz.
    split; [replace (SP + 72 + 24 * (Kz + 1)) with (SP + 72 + 24 * Kz + 24) by lia; reflexivity|].
    split; [lia|]. split; [exact L0|]. split; [lia|]. split; [lia|].
    split.
    { split; [eapply rw_cells_transport; [exact CUR3| exact MU4| exact WM4| cbn [cells_size csize]; dj]|]. split.
      - apply roc_nil. lia.
      - split; [reflexivity|]. lia. }
    split; [lia|]. split; [lia|]. split; [exact PF|].
    split.
    { rewrite STEPS. cbn [rd8 map fst snd]. rewrite <- app_assoc. reflexivity. }
    split; [rewrite length_app; cbn [length]; lia|].
    split; [apply X4; [exact SET| cbn [settings_cells cells_size csize]; dj| cbn [settings_cells cells_size csize]; dj]|].
    split; [apply X4; [exact PL| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
    split.
    { intros k Hk. destruct (Nat.eq_dec k K) as [->|NE].
      - rewrite (nth_snoc done _ dflt_step K LD). unfold step_cells. cbn [st_in st_out st_flush].
        change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
          C4 (wz (dflush_of 0))] with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++
          [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536)); C4 (wz 0)]).
        apply (rwc_join _ _ (SP + 72 + 24 * Kz + -8)).
        + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN3| lia]| exact MU4| exact WM4| cbn [cells_size csize]; dj].
        + exact FL4.
        + cbn [cells_size csize]. lia.
      - rewrite app_nth1 by lia.
        apply X4; [apply DONE; lia| unfold step_cells; cbn [cells_size csize]; dj|
                   unfold step_cells; cbn [cells_size csize]; dj]. }
    split.
    { intros k Hk. eapply sj_xport; [apply SJ3; [apply JUNK; lia| dj| dj]| exact MU4| exact WM4| dj]. }
    split.
    { eapply itail_xport; [eapply itail_xport; [eapply itail_xport; [eapply itail_xport; [exact IT| exact MU1| exact WM1|..]
        | exact MU2| exact WM2|..]| exact MU3| exact WM3|..]| exact MU4| exact WM4|..];
        first [dj| (intros k Hk; dj)]. }
    split; [eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| dj]|].
    split; [eapply munch_step; [exact MU03| exact MU4| sfp]|].
    split; [eapply wmono_trans; eauto| exact MI4].
Qed.

(** ** 6. The inflate steps' loop head *)

(** Before inflate step [J]'s first rt_piece: the deflate steps all written ([ds], with [c4] left), ni read ([bi],
    with [c5] left), inflate steps [0, J) written and equal to the first [J] of [steps_of 8 iflush_of c5]. *)
Definition iinv (gp tp s6 s7 s8 s9 s10 s11 fp : word) (Fr : bvmap 5 word) (fc : bv 32) (lo : Z) (m0 : mem)
    (c : list Z) (sv : list cell) (CD CE : Z) (J : nat) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 s0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte)
         (st : rt_settings) (mb bd : Z) (c3 : list Z) (ds : list rt_step) (c4 : list Z) (bi : Z) (c5 : list Z)
         (done : list rt_step),
    ms = MS (mkR (wz lf_ret_i1) fp gp tp t0 t1 t2 s0 (wz (bv_unsigned fp + 264 + 24 * Z.of_nat J))
                 (wz (bv_unsigned fp + 440)) (wz 65536) a2 a3 a4 a5 a6 a7 (wz (bv_unsigned fp + 456)) (wz lf_itab)
                 (wz (bv_unsigned fp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            Fr (wz rt_piece_entry) fc None m (seg_rom psegs)
    /\ (J <= 7)%nat /\ 0 <= lo /\ lo + 32 <= bv_unsigned fp /\ bv_unsigned fp + 992 <= 2 ^ 64
    /\ cur_ok m (bv_unsigned fp) lo P N rest /\ CD <= P /\ P + N = CE
    /\ pfx c st mb bd c3
    /\ steps_of RT_STEPS dflush_of c3 = (ds, c4) /\ rd8 c4 = (bi, c5)
    /\ steps_of RT_STEPS iflush_of c5
       = (done ++ fst (steps_of (8 - J) iflush_of (map (fun b => bv_unsigned b) rest)),
          snd (steps_of (8 - J) iflush_of (map (fun b => bv_unsigned b) rest)))
    /\ length done = J
    /\ rw_cells psegs m (bv_unsigned fp + 8) (settings_cells st)
    /\ rw_cells psegs m (bv_unsigned fp + 36) [C4 (wz (lf_fm mb)); C4 (wz (lf_fl mb)); C4 (wz (lf_n8 bd))]
    /\ rw_cells psegs m (bv_unsigned fp + 48) [C4 (wz (lf_n8 bi))]
    /\ (forall k, (0 <= k < 8)%nat ->
          rw_cells psegs m (bv_unsigned fp + 56 + 24 * Z.of_nat k) (step_cells (nth k ds dflt_step)))
    /\ (forall k, (0 <= k < J)%nat ->
          rw_cells psegs m (bv_unsigned fp + 248 + 24 * Z.of_nat k) (step_cells (nth k done dflt_step)))
    /\ (forall k, (J <= k < 8)%nat -> slot_junk m (bv_unsigned fp + 248 + 24 * Z.of_nat k))
    /\ (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk])
    /\ rw_cells psegs m (bv_unsigned fp + 912) sv
    /\ stk psegs m lo (bv_unsigned fp)
    /\ munch [(bv_unsigned fp - 32, bv_unsigned fp + 992)] m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

Lemma iinv0_intro : forall (gp tp s6 s7 s8 s9 s10 s11 fp : word) Fr fc lo m0 c sv CD CE
    (t0 t1 t2 s0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m P N rest st mb bd c3 ds c4 bi c5,
  0 <= lo -> lo + 32 <= bv_unsigned fp -> bv_unsigned fp + 992 <= 2 ^ 64 ->
  cur_ok m (bv_unsigned fp) lo P N rest -> CD <= P -> P + N = CE ->
  pfx c st mb bd c3 -> steps_of RT_STEPS dflush_of c3 = (ds, c4) -> rd8 c4 = (bi, c5) ->
  c5 = map (fun b => bv_unsigned b) rest ->
  rw_cells psegs m (bv_unsigned fp + 8) (settings_cells st) ->
  rw_cells psegs m (bv_unsigned fp + 36) [C4 (wz (lf_fm mb)); C4 (wz (lf_fl mb)); C4 (wz (lf_n8 bd))] ->
  rw_cells psegs m (bv_unsigned fp + 48) [C4 (wz (lf_n8 bi))] ->
  (forall k, (0 <= k < 8)%nat ->
     rw_cells psegs m (bv_unsigned fp + 56 + 24 * Z.of_nat k) (step_cells (nth k ds dflt_step))) ->
  (forall k, (0 <= k < 8)%nat -> slot_junk m (bv_unsigned fp + 248 + 24 * Z.of_nat k)) ->
  (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk]) ->
  rw_cells psegs m (bv_unsigned fp + 912) sv ->
  stk psegs m lo (bv_unsigned fp) ->
  munch [(bv_unsigned fp - 32, bv_unsigned fp + 992)] m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
  iinv gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE 0
    (MS (mkR (wz lf_ret_i1) fp gp tp t0 t1 t2 s0 (wz (bv_unsigned fp + 264))
             (wz (bv_unsigned fp + 440)) (wz 65536) a2 a3 a4 a5 a6 a7 (wz (bv_unsigned fp + 456)) (wz lf_itab)
             (wz (bv_unsigned fp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz rt_piece_entry) fc None m (seg_rom psegs)).
Proof.
  intros until c5. intros L0 L1 L2 CUR CDP CEP PF DS RI EC5 SET PL NI DD IJ CJ SV ST MU WM MI.
  unfold iinv. exists t0, t1, t2, s0, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m, P, N, rest, st, mb, bd, c3, ds, c4,
    bi, c5, [].
  split; [cbn [Z.of_nat]; rewrite Z.mul_0_r, Z.add_0_r; reflexivity|].
  split; [lia|]. split; [exact L0|]. split; [exact L1|]. split; [exact L2|]. split; [exact CUR|]. split; [exact CDP|]. split; [exact CEP|]. split; [exact PF|].
  split; [exact DS|]. split; [exact RI|].
  split; [subst c5; cbn [app Nat.sub]; unfold RT_STEPS; destruct (steps_of 8 iflush_of _); reflexivity|].
  split; [reflexivity|]. split; [exact SET|]. split; [exact PL|]. split; [exact NI|]. split; [exact DD|].
  split; [intros k Hk; lia|]. split; [intros k Hk; apply IJ; lia|].
  split; [exact CJ|]. split; [exact SV|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** ** 7. The last deflate step, and ni: on to the inflate steps' loop *)

Theorem pc_dlast : forall (gp tp s6 s7 s8 s9 s10 s11 fp : word) Fr fc lo m0 c sv CD CE K ms,
  K = 7%nat ->
  dinv gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE K ms ->
  evt psegs (iinv gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE 0) ms.
Proof.
  intros until ms. intros HK INV. subst K.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   done & -> & HK7 & L0 & L1 & L2 & (CUR & DAT & LEN & HP & HN & HPN) & CDP & CEP & PF & STEPS & LD & SET & PL &
                   DONE & JUNK & IT & ST & MU & WM & MI).
  destruct IT as ((xni & NI0) & IJ & (jk & CJ) & SV).
  set (SP := bv_unsigned fp) in *.
  assert (ESP : SP = bv_unsigned fp) by reflexivity.
  set (Kz := Z.of_nat 7) in *.
  assert (EKz : Kz = Z.of_nat 7) by reflexivity.
  assert (UA0 : bv_unsigned (wz (SP + 440)) = SP + 440) by (apply unsigned_lit; lia).
  pose proof rt_piece_proof as RP. unfold rt_piece_stmt in RP.
  destruct (sj_parts m (SP + 56 + 24 * Kz) (JUNK 7%nat ltac:(lia))) as (xin & xout & xfl & SIN & SOUT).
  destruct (roc_split m P rest 3 DAT) as [D3 _].
  destruct (cur_move3 m P N rest DAT LEN HN) as (DR1 & LR1 & LF1).
  eapply evt_cut.
  { apply (RP (wz lf_ret_d1) fp gp tp t0 t1 t2 (wz Kz) (wz (7 - Kz)) (wz (SP + 440)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz (SP + 72 + 24 * Kz)) (wz 205) (wz (SP + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             Fr fc m lo P N 65536 (firstn 3 rest)); rewrite ?UA0; first [reflexivity| assumption| lia]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & MU1 & WM1 & MI1 & ST1 & CUR1).
  rewrite UA0 in MU1, CUR1.
  rewrite ret_pc_even by (unfold lf_ret_d1; first [lia| reflexivity]).
  pose proof (piece_rng (firstn 3 rest)) as PR1.
  pose proof lf_s3_proof as S3. unfold lf_s3_stmt in S3.
  assert (SIN1 : rw_cells psegs m1 (SP + 72 + 24 * Kz + -16) [C8 xin]).
  { eapply rw_cells_transport; [eapply rwc_eq; [exact SIN| lia]| exact MU1| exact WM1| cbn [cells_size csize]; dj]. }
  eapply evt_cut.
  { apply (S3 (wz lf_ret_d1) fp gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' xin
             Fr fc m1 Kz (SP + 72 + 24 * Kz) (piece_val (firstn 3 rest) 65536)); first [reflexivity| assumption| lia]. }
  intros ms2 (m2 & -> & VIN2 & MU2 & WM2 & MI2).
  set (P1 := P + Z.min N 3) in *.
  set (N1 := N - Z.min N 3) in *.
  assert (EP1 : P1 = P + Z.min N 3) by reflexivity.
  assert (EN1 : N1 = N - Z.min N 3) by reflexivity.
  assert (CUR2 : rw_cells psegs m2 (SP + 440) [C8 (wz P1); C8 (wz N1)]).
  { eapply rw_cells_transport; [exact CUR1| exact MU2| exact WM2| cbn [cells_size csize]; dj]. }
  assert (DR12 : ro_cells psegs m2 P1 (map C1 (skipn 3 rest))).
  { eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR1| exact MU1| rewrite cs_c1; dj]| exact MU2|].
    rewrite cs_c1. dj. }
  assert (ST2 : stk psegs m2 lo SP) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| dj]).
  destruct (roc_split m2 P1 (skipn 3 rest) 3 DR12) as [D3b _].
  destruct (cur_move3 m2 P1 N1 (skipn 3 rest) DR12 LR1 ltac:(lia)) as (DR2 & LR2 & LF2).
  eapply evt_cut.
  { apply (RP (wz lf_ret_d2) fp gp tp t0' t1' t2' (wz Kz) (wz (7 - Kz)) (wz (SP + 440)) (wz 65536) a2' a3' a4' a5' a6'
             a7' (wz (SP + 72 + 24 * Kz)) (wz 205) (wz (SP + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
             Fr fc m2 lo P1 N1 65536 (firstn 3 (skipn 3 rest))); rewrite ?UA0; first [reflexivity| assumption| lia]. }
  intros ms3 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 &
              -> & MU3 & WM3 & MI3 & ST3 & CUR3).
  rewrite UA0 in MU3, CUR3.
  rewrite ret_pc_even by (unfold lf_ret_d2; first [lia| reflexivity]).
  pose proof (piece_rng (firstn 3 (skipn 3 rest))) as PR2.
  set (P2 := P1 + Z.min N1 3) in *.
  set (N2 := N1 - Z.min N1 3) in *.
  assert (EP2 : P2 = P1 + Z.min N1 3) by reflexivity.
  assert (EN2 : N2 = N1 - Z.min N1 3) by reflexivity.
  assert (DR23 : ro_cells psegs m3 P2 (map C1 (skipn 3 (skipn 3 rest)))).
  { eapply ro_cells_transport; [exact DR2| exact MU3| rewrite cs_c1; dj]. }
  assert (X3 : forall A cs, rw_cells psegs m A cs ->
             disjoint_from [(SP - 32, SP); (SP + 440, SP + 440 + 16)] A (Z.of_nat (cells_size cs)) ->
             disjoint_from [(SP + 72 + 24 * Kz + -16, SP + 72 + 24 * Kz + -8)] A (Z.of_nat (cells_size cs)) ->
             rw_cells psegs m3 A cs).
  { intros A cs H D1 D2. eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [exact H| exact MU1| exact WM1| exact D1]| exact MU2| exact WM2| exact D2]| exact MU3| exact WM3| exact D1]. }
  assert (SOUT3 : rw_cells psegs m3 (SP + 72 + 24 * Kz + -8) [C8 xout; C4 xfl])
    by (apply X3; [eapply rwc_eq; [exact SOUT| lia]| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]).
  assert (NI3 : rw_cells psegs m3 (SP + 48) [C4 xni])
    by (apply X3; [exact NI0| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]).
  assert (VIN3 : rw_cells psegs m3 (SP + 72 + 24 * Kz + -16) [C8 (wz (piece_val (firstn 3 rest) 65536))]).
  { eapply rw_cells_transport; [exact VIN2| exact MU3| exact WM3| cbn [cells_size csize]; dj]. }
  assert (MU03 : munch [(SP - 32, SP + 992)] m0 m3).
  { eapply munch_step; [eapply munch_step; [eapply munch_step; [exact MU| exact MU1| sfp]| exact MU2| sfp]| exact MU3|
      sfp]. }
  assert (WM03 : wmono psegs m0 m3) by (eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; eauto|]|]; eauto).
  assert (SJ3 : forall A, slot_junk m A -> disjoint_from [(SP - 32, SP); (SP + 440, SP + 440 + 16)] A 20 ->
             disjoint_from [(SP + 72 + 24 * Kz + -16, SP + 72 + 24 * Kz + -8)] A 20 -> slot_junk m3 A).
  { intros A (a & b & cc & H) D1 D2. exists a, b, cc. apply X3; [exact H| exact D1| exact D2]. }
  (* the model: the last deflate step *)
  change (8 - 7)%nat with 1%nat in STEPS.
  rewrite steps_step in STEPS. cbn [steps_of fst snd] in STEPS.
  assert (CASES : 2 <= N2 \/ N2 = 1 \/ N2 = 0) by lia.
  destruct CASES as [C2|[C1|C0]].
  - (* two or more bytes left: the flush byte and the ni byte *)
    destruct (skipn 3 (skipn 3 rest)) as [|b [|b' rest4]] eqn:ER2; try rewrite ER2 in DR23; try rewrite ER2 in LR2;
      try rewrite ER2 in STEPS; cbn [length] in LR2; try lia.
    cbn [rd8 map fst snd] in STEPS.
    pose proof lf_s4i2_proof as S4. unfold lf_s4i2_stmt in S4.
    destruct (ro_c1_split m3 P2 b (b' :: rest4) DR23) as [RB DR3].
    destruct (ro_c1_split m3 (P2 + 1) b' rest4 DR3) as [RB' DR4].
    assert (RBB : ro_cells psegs m3 P2 [C1 b; C1 b']).
    { change [C1 b; C1 b'] with ([C1 b] ++ [C1 b']). apply roc_app. split; [exact RB| exact RB']. }
    eapply evt_cut.
    { apply (S4 (wz lf_ret_d2) fp gp tp t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s6 s7 s8 s9 s10 s11 t3'' t4''
               t5'' t6'' xout xfl xni b b' Fr fc m3 (SP + 72 + 24 * Kz) (piece_val (firstn 3 (skipn 3 rest)) 65536)
               P2 N2); first [reflexivity| assumption| lia]. }
    intros ms4 (a2s & a3s & a4s & a5s & m4 & -> & CUR4 & FL4 & NI4 & MU4 & WM4 & MI4).
    apply evt_done.
    apply iinv0_intro with (P := P2 + 2) (N := N2 - 2) (rest := rest4) (st := st) (mb := mb) (bd := bd) (c3 := c3)
      (ds := done ++ [mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                             (dflush_of (bv_unsigned b))])
      (c4 := bv_unsigned b' :: map (fun b => bv_unsigned b) rest4) (bi := bv_unsigned b')
      (c5 := map (fun b => bv_unsigned b) rest4); rewrite <- ?ESP.
    + exact L0.
    + lia.
    + lia.
    + split; [exact CUR4|]. split.
      * eapply ro_cells_transport; [eapply roc_eq; [exact DR4| lia]| exact MU4|]. rewrite cs_c1. dj.
      * split; [lia|]. lia.
    + lia.
    + lia.
    + exact PF.
    + rewrite STEPS. reflexivity.
    + reflexivity.
    + reflexivity.
    + eapply rw_cells_transport; [apply X3; [exact SET| cbn [settings_cells cells_size csize]; dj|
        cbn [settings_cells cells_size csize]; dj]| exact MU4| exact WM4| cbn [settings_cells cells_size csize]; dj].
    + eapply rw_cells_transport; [apply X3; [exact PL| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|
        exact MU4| exact WM4| cbn [cells_size csize]; dj].
    + exact NI4.
    + intros k Hk. destruct (Nat.eq_dec k 7) as [->|NE].
      * rewrite (nth_snoc done _ dflt_step 7 LD). unfold step_cells. cbn [st_in st_out st_flush].
        rewrite dflush_lf.
        change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
          C4 (wz (lf_dfl (bv_unsigned b)))] with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++
          [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536)); C4 (wz (lf_dfl (bv_unsigned b)))]).
        apply (rwc_join _ _ (SP + 72 + 24 * Kz + -8)).
        -- eapply rw_cells_transport; [eapply rwc_eq; [exact VIN3| lia]| exact MU4| exact WM4| cbn [cells_size csize]; dj].
        -- exact FL4.
        -- cbn [cells_size csize]. lia.
      * rewrite app_nth1 by lia.
        eapply rw_cells_transport; [apply X3; [apply DONE; lia| unfold step_cells; cbn [cells_size csize]; dj|
          unfold step_cells; cbn [cells_size csize]; dj]| exact MU4| exact WM4| unfold step_cells; cbn [cells_size csize]; dj].
    + intros k Hk. eapply sj_xport; [apply SJ3; [apply IJ; exact Hk| dj| dj]| exact MU4| exact WM4| dj].
    + exists jk. eapply rw_cells_transport; [apply X3; [exact CJ| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|
        exact MU4| exact WM4| cbn [cells_size csize]; dj].
    + eapply rw_cells_transport; [apply X3; [exact SV| dj| dj]| exact MU4| exact WM4| dj].
    + eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| dj].
    + eapply munch_step; [exact MU03| exact MU4| sfp].
    + eapply wmono_trans; eauto.
    + exact MI4.
  - (* one byte left: the flush byte; ni = 1 *)
    destruct (skipn 3 (skipn 3 rest)) as [|b [|b' rest4]] eqn:ER2; try rewrite ER2 in DR23; try rewrite ER2 in LR2;
      try rewrite ER2 in STEPS; cbn [length] in LR2; try lia.
    cbn [rd8 map fst snd] in STEPS.
    pose proof lf_s4i1_proof as S4. unfold lf_s4i1_stmt in S4.
    destruct (ro_c1_split m3 P2 b [] DR23) as [RB _].
    rewrite C1 in CUR3.
    eapply evt_cut.
    { apply (S4 (wz lf_ret_d2) fp gp tp t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s6 s7 s8 s9 s10 s11 t3'' t4''
               t5'' t6'' xout xfl xni b Fr fc m3 (SP + 72 + 24 * Kz) (piece_val (firstn 3 (skipn 3 rest)) 65536) P2);
        first [reflexivity| assumption| lia]. }
    intros ms4 (a2s & a3s & a4s & a5s & m4 & -> & CUR4 & FL4 & NI4 & MU4 & WM4 & MI4).
    apply evt_done.
    apply iinv0_intro with (P := P2 + 1) (N := 0) (rest := []) (st := st) (mb := mb) (bd := bd) (c3 := c3)
      (ds := done ++ [mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                             (dflush_of (bv_unsigned b))])
      (c4 := []) (bi := 0) (c5 := []); rewrite <- ?ESP.
    + exact L0.
    + lia.
    + lia.
    + split; [exact CUR4|]. split; [apply roc_nil; lia|]. split; [reflexivity|]. lia.
    + lia.
    + lia.
    + exact PF.
    + rewrite STEPS. reflexivity.
    + reflexivity.
    + reflexivity.
    + eapply rw_cells_transport; [apply X3; [exact SET| cbn [settings_cells cells_size csize]; dj|
        cbn [settings_cells cells_size csize]; dj]| exact MU4| exact WM4| cbn [settings_cells cells_size csize]; dj].
    + eapply rw_cells_transport; [apply X3; [exact PL| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|
        exact MU4| exact WM4| cbn [cells_size csize]; dj].
    + exact NI4.
    + intros k Hk. destruct (Nat.eq_dec k 7) as [->|NE].
      * rewrite (nth_snoc done _ dflt_step 7 LD). unfold step_cells. cbn [st_in st_out st_flush].
        rewrite dflush_lf.
        change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
          C4 (wz (lf_dfl (bv_unsigned b)))] with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++
          [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536)); C4 (wz (lf_dfl (bv_unsigned b)))]).
        apply (rwc_join _ _ (SP + 72 + 24 * Kz + -8)).
        -- eapply rw_cells_transport; [eapply rwc_eq; [exact VIN3| lia]| exact MU4| exact WM4| cbn [cells_size csize]; dj].
        -- exact FL4.
        -- cbn [cells_size csize]. lia.
      * rewrite app_nth1 by lia.
        eapply rw_cells_transport; [apply X3; [apply DONE; lia| unfold step_cells; cbn [cells_size csize]; dj|
          unfold step_cells; cbn [cells_size csize]; dj]| exact MU4| exact WM4| unfold step_cells; cbn [cells_size csize]; dj].
    + intros k Hk. eapply sj_xport; [apply SJ3; [apply IJ; exact Hk| dj| dj]| exact MU4| exact WM4| dj].
    + exists jk. eapply rw_cells_transport; [apply X3; [exact CJ| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|
        exact MU4| exact WM4| cbn [cells_size csize]; dj].
    + eapply rw_cells_transport; [apply X3; [exact SV| dj| dj]| exact MU4| exact WM4| dj].
    + eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| dj].
    + eapply munch_step; [exact MU03| exact MU4| sfp].
    + eapply wmono_trans; eauto.
    + exact MI4.
  - (* no byte left: flush 0, ni = 1 *)
    destruct (skipn 3 (skipn 3 rest)) as [|b rest4] eqn:ER2; try rewrite ER2 in DR23; try rewrite ER2 in LR2;
      try rewrite ER2 in STEPS; cbn [length] in LR2; try lia.
    cbn [rd8 map fst snd] in STEPS.
    pose proof lf_s4iz_proof as S4. unfold lf_s4iz_stmt in S4.
    rewrite C0 in CUR3.
    eapply evt_cut.
    { apply (S4 (wz lf_ret_d2) fp gp tp t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s6 s7 s8 s9 s10 s11 t3'' t4''
               t5'' t6'' xout xfl xni Fr fc m3 (SP + 72 + 24 * Kz) (piece_val (firstn 3 (skipn 3 rest)) 65536) P2);
        first [reflexivity| assumption| lia]. }
    intros ms4 (m4 & -> & FL4 & NI4 & MU4 & WM4 & MI4).
    apply evt_done.
    apply iinv0_intro with (P := P2) (N := 0) (rest := []) (st := st) (mb := mb) (bd := bd) (c3 := c3)
      (ds := done ++ [mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                             (dflush_of 0)])
      (c4 := []) (bi := 0) (c5 := []); rewrite <- ?ESP.
    + exact L0.
    + lia.
    + lia.
    + split; [eapply rw_cells_transport; [exact CUR3| exact MU4| exact WM4| cbn [cells_size csize]; dj]|].
      split; [apply roc_nil; lia|]. split; [reflexivity|]. lia.
    + lia.
    + lia.
    + exact PF.
    + rewrite STEPS. reflexivity.
    + reflexivity.
    + reflexivity.
    + eapply rw_cells_transport; [apply X3; [exact SET| cbn [settings_cells cells_size csize]; dj|
        cbn [settings_cells cells_size csize]; dj]| exact MU4| exact WM4| cbn [settings_cells cells_size csize]; dj].
    + eapply rw_cells_transport; [apply X3; [exact PL| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|
        exact MU4| exact WM4| cbn [cells_size csize]; dj].
    + exact NI4.
    + intros k Hk. destruct (Nat.eq_dec k 7) as [->|NE].
      * rewrite (nth_snoc done _ dflt_step 7 LD). unfold step_cells. cbn [st_in st_out st_flush].
        change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
          C4 (wz (dflush_of 0))] with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++
          [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536)); C4 (wz 0)]).
        apply (rwc_join _ _ (SP + 72 + 24 * Kz + -8)).
        -- eapply rw_cells_transport; [eapply rwc_eq; [exact VIN3| lia]| exact MU4| exact WM4| cbn [cells_size csize]; dj].
        -- exact FL4.
        -- cbn [cells_size csize]. lia.
      * rewrite app_nth1 by lia.
        eapply rw_cells_transport; [apply X3; [apply DONE; lia| unfold step_cells; cbn [cells_size csize]; dj|
          unfold step_cells; cbn [cells_size csize]; dj]| exact MU4| exact WM4| unfold step_cells; cbn [cells_size csize]; dj].
    + intros k Hk. eapply sj_xport; [apply SJ3; [apply IJ; exact Hk| dj| dj]| exact MU4| exact WM4| dj].
    + exists jk. eapply rw_cells_transport; [apply X3; [exact CJ| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|
        exact MU4| exact WM4| cbn [cells_size csize]; dj].
    + eapply rw_cells_transport; [apply X3; [exact SV| dj| dj]| exact MU4| exact WM4| dj].
    + eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| dj].
    + eapply munch_step; [exact MU03| exact MU4| sfp].
    + eapply wmono_trans; eauto.
    + exact MI4.
Qed.

(** ** 8. Round the inflate steps' loop *)

Theorem pc_iloop : forall (gp tp s6 s7 s8 s9 s10 s11 fp : word) Fr fc lo m0 c sv CD CE J ms,
  (J < 7)%nat ->
  iinv gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE J ms ->
  evt psegs (iinv gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE (S J)) ms.
Proof.
  intros until ms. intros HJ INV.
  destruct INV as (t0 & t1 & t2 & s0 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd &
                   c3 & ds & c4 & bi & c5 & done & -> & HJ7 & L0 & L1 & L2 & (CUR & DAT & LEN & HP & HN & HPN) & CDP & CEP & PF & DS &
                   RI & STEPS & LD & SET & PL & NI & DD & DONE & JUNK & (jk & CJ) & SV & ST & MU & WM & MI).
  set (SP := bv_unsigned fp) in *.
  assert (ESP : SP = bv_unsigned fp) by reflexivity.
  set (Jz := Z.of_nat J) in *.
  assert (EJz : Jz = Z.of_nat J) by reflexivity.
  assert (UA0 : bv_unsigned (wz (SP + 440)) = SP + 440) by (apply unsigned_lit; lia).
  pose proof rt_piece_proof as RP. unfold rt_piece_stmt in RP.
  destruct (sj_parts m (SP + 248 + 24 * Jz) (JUNK J ltac:(lia))) as (xin & xout & xfl & SIN & SOUT).
  destruct (roc_split m P rest 3 DAT) as [D3 _].
  destruct (cur_move3 m P N rest DAT LEN HN) as (DR1 & LR1 & LF1).
  eapply evt_cut.
  { apply (RP (wz lf_ret_i1) fp gp tp t0 t1 t2 s0 (wz (SP + 264 + 24 * Jz)) (wz (SP + 440)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz (SP + 456)) (wz lf_itab) (wz (SP + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             Fr fc m lo P N 65536 (firstn 3 rest)); rewrite ?UA0; first [reflexivity| assumption| lia]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & MU1 & WM1 & MI1 & ST1 & CUR1).
  rewrite UA0 in MU1, CUR1.
  rewrite ret_pc_even by (unfold lf_ret_i1; first [lia| reflexivity]).
  pose proof (piece_rng (firstn 3 rest)) as PR1.
  pose proof lf_s5_proof as S5. unfold lf_s5_stmt in S5.
  assert (SIN1 : rw_cells psegs m1 (SP + 264 + 24 * Jz + -16) [C8 xin]).
  { eapply rw_cells_transport; [eapply rwc_eq; [exact SIN| lia]| exact MU1| exact WM1| cbn [cells_size csize]; dj]. }
  eapply evt_cut.
  { apply (S5 (wz lf_ret_i1) fp gp tp t0' t1' t2' s0 a1' a2' a3' a4' a5' a6' a7' s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' xin
             Fr fc m1 Jz (SP + 264 + 24 * Jz) (piece_val (firstn 3 rest) 65536)); first [reflexivity| assumption| lia]. }
  intros ms2 (m2 & -> & VIN2 & MU2 & WM2 & MI2).
  set (P1 := P + Z.min N 3) in *.
  set (N1 := N - Z.min N 3) in *.
  assert (EP1 : P1 = P + Z.min N 3) by reflexivity.
  assert (EN1 : N1 = N - Z.min N 3) by reflexivity.
  assert (CUR2 : rw_cells psegs m2 (SP + 440) [C8 (wz P1); C8 (wz N1)]).
  { eapply rw_cells_transport; [exact CUR1| exact MU2| exact WM2| cbn [cells_size csize]; dj]. }
  assert (DR12 : ro_cells psegs m2 P1 (map C1 (skipn 3 rest))).
  { eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR1| exact MU1| rewrite cs_c1; dj]| exact MU2|].
    rewrite cs_c1. dj. }
  assert (ST2 : stk psegs m2 lo SP) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| dj]).
  destruct (roc_split m2 P1 (skipn 3 rest) 3 DR12) as [D3b _].
  destruct (cur_move3 m2 P1 N1 (skipn 3 rest) DR12 LR1 ltac:(lia)) as (DR2 & LR2 & LF2).
  eapply evt_cut.
  { apply (RP (wz lf_ret_i2) fp gp tp t0' t1' t2' s0 (wz (SP + 264 + 24 * Jz)) (wz (SP + 440)) (wz 65536) a2' a3' a4'
             a5' a6' a7' (wz (SP + 456)) (wz lf_itab) (wz (SP + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
             Fr fc m2 lo P1 N1 65536 (firstn 3 (skipn 3 rest))); rewrite ?UA0; first [reflexivity| assumption| lia]. }
  intros ms3 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 &
              -> & MU3 & WM3 & MI3 & ST3 & CUR3).
  rewrite UA0 in MU3, CUR3.
  rewrite ret_pc_even by (unfold lf_ret_i2; first [lia| reflexivity]).
  pose proof (piece_rng (firstn 3 (skipn 3 rest))) as PR2.
  set (P2 := P1 + Z.min N1 3) in *.
  set (N2 := N1 - Z.min N1 3) in *.
  assert (EP2 : P2 = P1 + Z.min N1 3) by reflexivity.
  assert (EN2 : N2 = N1 - Z.min N1 3) by reflexivity.
  assert (DR23 : ro_cells psegs m3 P2 (map C1 (skipn 3 (skipn 3 rest)))).
  { eapply ro_cells_transport; [exact DR2| exact MU3| rewrite cs_c1; dj]. }
  assert (X3 : forall A cs, rw_cells psegs m A cs ->
             disjoint_from [(SP - 32, SP); (SP + 440, SP + 440 + 16)] A (Z.of_nat (cells_size cs)) ->
             disjoint_from [(SP + 264 + 24 * Jz + -16, SP + 264 + 24 * Jz + -8)] A (Z.of_nat (cells_size cs)) ->
             rw_cells psegs m3 A cs).
  { intros A cs H D1 D2. eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [exact H| exact MU1| exact WM1| exact D1]| exact MU2| exact WM2| exact D2]| exact MU3| exact WM3| exact D1]. }
  assert (SJ3 : forall A, slot_junk m A -> disjoint_from [(SP - 32, SP); (SP + 440, SP + 440 + 16)] A 20 ->
             disjoint_from [(SP + 264 + 24 * Jz + -16, SP + 264 + 24 * Jz + -8)] A 20 -> slot_junk m3 A).
  { intros A (a & b & cc & H) D1 D2. exists a, b, cc. apply X3; [exact H| exact D1| exact D2]. }
  assert (SOUT3 : rw_cells psegs m3 (SP + 264 + 24 * Jz + -8) [C8 xout; C4 xfl])
    by (apply X3; [eapply rwc_eq; [exact SOUT| lia]| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]).
  assert (VIN3 : rw_cells psegs m3 (SP + 264 + 24 * Jz + -16) [C8 (wz (piece_val (firstn 3 rest) 65536))]).
  { eapply rw_cells_transport; [exact VIN2| exact MU3| exact WM3| cbn [cells_size csize]; dj]. }
  assert (MU03 : munch [(SP - 32, SP + 992)] m0 m3).
  { eapply munch_step; [eapply munch_step; [eapply munch_step; [exact MU| exact MU1| sfp]| exact MU2| sfp]| exact MU3|
      sfp]. }
  assert (WM03 : wmono psegs m0 m3) by (eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; eauto|]|]; eauto).
  replace (8 - J)%nat with (S (7 - J)) in STEPS by lia.
  rewrite steps_step in STEPS.
  assert (CASES : 1 <= N2 \/ N2 = 0) by lia.
  destruct CASES as [C1|C0].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; try rewrite ER2 in DR23; try rewrite ER2 in LR2;
      try rewrite ER2 in STEPS; cbn [length] in LR2; [lia|].
    pose proof lf_s6l_proof as S6. unfold lf_s6l_stmt in S6.
    destruct (ro_c1_split m3 P2 b rest3 DR23) as [RB DR3].
    eapply evt_cut.
    { apply (S6 (wz lf_ret_i2) fp gp tp t0'' t1'' t2'' s0 a1'' a2'' a3'' a4'' a5'' a6'' a7'' s6 s7 s8 s9 s10 s11 t3'' t4''
               t5'' t6'' xout xfl b Fr fc m3 Jz (SP + 264 + 24 * Jz) (piece_val (firstn 3 (skipn 3 rest)) 65536) P2 N2);
        first [reflexivity| assumption| lia]. }
    intros ms4 (a2s & m4 & -> & CUR4 & FL4 & MU4 & WM4 & MI4).
    assert (X4 : forall A cs, rw_cells psegs m A cs ->
               disjoint_from [(SP - 32, SP); (SP + 440, SP + 440 + 16)] A (Z.of_nat (cells_size cs)) ->
               disjoint_from [(SP + 264 + 24 * Jz + -16, SP + 264 + 24 * Jz + 4)] A (Z.of_nat (cells_size cs)) ->
               rw_cells psegs m4 A cs).
    { intros A cs H D1 D2. eapply rw_cells_transport; [apply X3; [exact H| exact D1|]| exact MU4| exact WM4|].
      - clear -D2. cbn [disjoint_from] in *. repeat split; lia.
      - clear -D1 D2 ESP. cbn [disjoint_from] in *. repeat split; lia. }
    apply evt_done. unfold iinv.
    exists t0'', t1'', t2'', (wz (N2 - 1)), a2s, a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m4, (P2 + 1),
      (N2 - 1), rest3, st, mb, bd, c3, ds, c4, bi, c5,
      (done ++ [mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                       (iflush_of (bv_unsigned b))]).
    rewrite <- ESP. rewrite Nat2Z.inj_succ. unfold Z.succ. fold Jz.
    split; [replace (SP + 264 + 24 * (Jz + 1)) with (SP + 264 + 24 * Jz + 24) by lia; reflexivity|].
    split; [lia|]. split; [exact L0|]. split; [lia|]. split; [lia|].
    split.
    { split; [exact CUR4|]. split.
      - eapply ro_cells_transport; [exact DR3| exact MU4|]. rewrite cs_c1. dj.
      - split; [lia|]. lia. }
    split; [lia|]. split; [lia|]. split; [exact PF|]. split; [exact DS|]. split; [exact RI|].
    split.
    { rewrite STEPS. cbn [rd8 map fst snd]. rewrite <- app_assoc. reflexivity. }
    split; [rewrite length_app; cbn [length]; lia|].
    split; [apply X4; [exact SET| cbn [settings_cells cells_size csize]; dj| cbn [settings_cells cells_size csize]; dj]|].
    split; [apply X4; [exact PL| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
    split; [apply X4; [exact NI| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
    split.
    { intros k Hk. apply X4; [apply DD; exact Hk| unfold step_cells; cbn [cells_size csize]; dj|
                              unfold step_cells; cbn [cells_size csize]; dj]. }
    split.
    { intros k Hk. destruct (Nat.eq_dec k J) as [->|NE].
      - rewrite (nth_snoc done _ dflt_step J LD). unfold step_cells. cbn [st_in st_out st_flush].
        rewrite iflush_lf.
        change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
          C4 (wz (lf_ifl (bv_unsigned b)))] with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++
          [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536)); C4 (wz (lf_ifl (bv_unsigned b)))]).
        apply (rwc_join _ _ (SP + 264 + 24 * Jz + -8)).
        + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN3| lia]| exact MU4| exact WM4| cbn [cells_size csize]; dj].
        + exact FL4.
        + cbn [cells_size csize]. lia.
      - rewrite app_nth1 by lia.
        apply X4; [apply DONE; lia| unfold step_cells; cbn [cells_size csize]; dj|
                   unfold step_cells; cbn [cells_size csize]; dj]. }
    split.
    { intros k Hk. eapply sj_xport; [apply SJ3; [apply JUNK; lia| dj| dj]| exact MU4| exact WM4| dj]. }
    split; [exists jk; apply X4; [exact CJ| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
    split; [apply X4; [exact SV| dj| dj]|].
    split; [eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| dj]|].
    split; [eapply munch_step; [exact MU03| exact MU4| sfp]|].
    split; [eapply wmono_trans; eauto| exact MI4].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; try rewrite ER2 in DR23; try rewrite ER2 in LR2;
      try rewrite ER2 in STEPS; cbn [length] in LR2; [|lia].
    pose proof lf_s6lz_proof as S6. unfold lf_s6lz_stmt in S6.
    rewrite C0 in CUR3.
    eapply evt_cut.
    { apply (S6 (wz lf_ret_i2) fp gp tp t0'' t1'' t2'' s0 a1'' a2'' a3'' a4'' a5'' a6'' a7'' s6 s7 s8 s9 s10 s11 t3'' t4''
               t5'' t6'' xout xfl Fr fc m3 Jz (SP + 264 + 24 * Jz) (piece_val (firstn 3 (skipn 3 rest)) 65536) P2);
        first [reflexivity| assumption| lia]. }
    intros ms4 (m4 & -> & FL4 & MU4 & WM4 & MI4).
    assert (X4 : forall A cs, rw_cells psegs m A cs ->
               disjoint_from [(SP - 32, SP); (SP + 440, SP + 440 + 16)] A (Z.of_nat (cells_size cs)) ->
               disjoint_from [(SP + 264 + 24 * Jz + -16, SP + 264 + 24 * Jz + 4)] A (Z.of_nat (cells_size cs)) ->
               rw_cells psegs m4 A cs).
    { intros A cs H D1 D2. eapply rw_cells_transport; [apply X3; [exact H| exact D1|]| exact MU4| exact WM4|].
      - clear -D2. cbn [disjoint_from] in *. repeat split; lia.
      - clear -D2. cbn [disjoint_from] in *. repeat split; lia. }
    apply evt_done. unfold iinv.
    exists t0'', t1'', t2'', (wz 0), a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m4, P2, 0, [], st, mb,
      bd, c3, ds, c4, bi, c5,
      (done ++ [mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536) (iflush_of 0)]).
    rewrite <- ESP. rewrite Nat2Z.inj_succ. unfold Z.succ. fold Jz.
    split; [replace (SP + 264 + 24 * (Jz + 1)) with (SP + 264 + 24 * Jz + 24) by lia; reflexivity|].
    split; [lia|]. split; [exact L0|]. split; [lia|]. split; [lia|].
    split.
    { split; [eapply rw_cells_transport; [exact CUR3| exact MU4| exact WM4| cbn [cells_size csize]; dj]|]. split.
      - apply roc_nil. lia.
      - split; [reflexivity|]. lia. }
    split; [lia|]. split; [lia|]. split; [exact PF|]. split; [exact DS|]. split; [exact RI|].
    split.
    { rewrite STEPS. cbn [rd8 map fst snd]. rewrite <- app_assoc. reflexivity. }
    split; [rewrite length_app; cbn [length]; lia|].
    split; [apply X4; [exact SET| cbn [settings_cells cells_size csize]; dj| cbn [settings_cells cells_size csize]; dj]|].
    split; [apply X4; [exact PL| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
    split; [apply X4; [exact NI| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
    split.
    { intros k Hk. apply X4; [apply DD; exact Hk| unfold step_cells; cbn [cells_size csize]; dj|
                              unfold step_cells; cbn [cells_size csize]; dj]. }
    split.
    { intros k Hk. destruct (Nat.eq_dec k J) as [->|NE].
      - rewrite (nth_snoc done _ dflt_step J LD). unfold step_cells. cbn [st_in st_out st_flush].
        change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
          C4 (wz (iflush_of 0))] with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++
          [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536)); C4 (wz 0)]).
        apply (rwc_join _ _ (SP + 264 + 24 * Jz + -8)).
        + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN3| lia]| exact MU4| exact WM4| cbn [cells_size csize]; dj].
        + exact FL4.
        + cbn [cells_size csize]. lia.
      - rewrite app_nth1 by lia.
        apply X4; [apply DONE; lia| unfold step_cells; cbn [cells_size csize]; dj|
                   unfold step_cells; cbn [cells_size csize]; dj]. }
    split.
    { intros k Hk. eapply sj_xport; [apply SJ3; [apply JUNK; lia| dj| dj]| exact MU4| exact WM4| dj]. }
    split; [exists jk; apply X4; [exact CJ| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
    split; [apply X4; [exact SV| dj| dj]|].
    split; [eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| dj]|].
    split; [eapply munch_step; [exact MU03| exact MU4| sfp]|].
    split; [eapply wmono_trans; eauto| exact MI4].
Qed.

(** ** 9. The plan as RtLoop decodes it, in the frame *)

Lemma fm_odd : forall a, lf_fm a = Z.b2z (Z.odd a).
Proof.
  intros a. unfold lf_fm. rewrite <- Z.bit0_odd, Z.bit0_mod. change 1 with (Z.ones 1).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma fl_odd : forall a, lf_fl a = Z.b2z (Z.odd (Z.shiftr a 1)).
Proof. intros a. exact (fm_odd (Z.shiftr a 1)). Qed.

Lemma n8_nat : forall a, lf_n8 a = Z.of_nat (S (Z.to_nat (a mod 8))).
Proof.
  intros a. unfold lf_n8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound a 8 ltac:(lia)). change (2 ^ 3) with 8. lia.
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

(** the plan's cells as the frame holds them (the plan at SP + 8): settings, file_mode, finish_last, nd, ni, and the
    sixteen steps *)
Definition plan_cellsF (m : mem) (SP : Z) (pl : rt_plan) : Prop :=
  rw_cells psegs m (SP + 8) (settings_cells (p_set pl))
  /\ rw_cells psegs m (SP + 36) [C4 (wz (Z.b2z (p_file pl))); C4 (wz (Z.b2z (p_finlast pl)));
                                 C4 (wz (Z.of_nat (p_nd pl)))]
  /\ rw_cells psegs m (SP + 48) [C4 (wz (Z.of_nat (p_ni pl)))]
  /\ (forall k, (0 <= k < 8)%nat ->
        rw_cells psegs m (SP + 56 + 24 * Z.of_nat k) (step_cells (nth k (p_d pl) dflt_step)))
  /\ (forall k, (0 <= k < 8)%nat ->
        rw_cells psegs m (SP + 248 + 24 * Z.of_nat k) (step_cells (nth k (p_i pl) dflt_step))).

(** the plan's cells at the plan's own address [PL] (run_init and the run read them through r->pl) *)
Definition plan_cells (m : mem) (PL : Z) (pl : rt_plan) : Prop :=
  rw_cells psegs m PL (settings_cells (p_set pl))
  /\ rw_cells psegs m (PL + 28) [C4 (wz (Z.b2z (p_file pl))); C4 (wz (Z.b2z (p_finlast pl)));
                                 C4 (wz (Z.of_nat (p_nd pl)))]
  /\ rw_cells psegs m (PL + 40) [C4 (wz (Z.of_nat (p_ni pl)))]
  /\ (forall k, (0 <= k < 8)%nat ->
        rw_cells psegs m (PL + 48 + 24 * Z.of_nat k) (step_cells (nth k (p_d pl) dflt_step)))
  /\ (forall k, (0 <= k < 8)%nat ->
        rw_cells psegs m (PL + 240 + 24 * Z.of_nat k) (step_cells (nth k (p_i pl) dflt_step))).

Lemma plan_cells_shift : forall m SP pl, plan_cellsF m SP pl -> plan_cells m (SP + 8) pl.
Proof.
  intros m SP pl (H1 & H2 & H3 & H4 & H5). unfold plan_cells.
  split; [exact H1|]. split; [eapply rwc_eq; [exact H2| lia]|]. split; [eapply rwc_eq; [exact H3| lia]|].
  split; [intros k Hk; eapply rwc_eq; [apply H4; exact Hk| lia]|].
  intros k Hk; eapply rwc_eq; [apply H5; exact Hk| lia].
Qed.

(** At the mode dispatch: [s0] holds what is left at the cursor, the frame holds [plan_decode c]'s plan, and the
    cursor its rest. *)
Definition plan_post (gp tp s6 s7 s8 s9 s10 s11 fp : word) (Fr : bvmap 5 word) (fc : bv 32) (lo : Z) (m0 : mem)
    (c : list Z) (sv : list cell) (CD CE : Z) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte) (pl : rt_plan),
    ms = MS (mkR (wz lf_ret_i2) fp gp tp t0 t1 t2 (wz N) (wz (bv_unsigned fp + 456)) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz (bv_unsigned fp + 456)) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz 205)
                 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            Fr (wz lf_dispatch) fc None m (seg_rom psegs)
    /\ plan_decode c = (pl, map (fun b => bv_unsigned b) rest)
    /\ 0 <= lo /\ lo + 32 <= bv_unsigned fp /\ bv_unsigned fp + 992 <= 2 ^ 64
    /\ cur_ok m (bv_unsigned fp) lo P N rest /\ CD <= P /\ P + N = CE
    /\ plan_cells m (bv_unsigned fp + 8) pl
    /\ (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk])
    /\ rw_cells psegs m (bv_unsigned fp + 912) sv
    /\ stk psegs m lo (bv_unsigned fp)
    /\ munch [(bv_unsigned fp - 32, bv_unsigned fp + 992)] m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

(** ** 10. The last inflate step: on to the mode dispatch *)

Theorem pc_ilast : forall (gp tp s6 s7 s8 s9 s10 s11 fp : word) Fr fc lo m0 c sv CD CE J ms,
  J = 7%nat ->
  iinv gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE J ms ->
  evt psegs (plan_post gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE) ms.
Proof.
  intros until ms. intros HJ INV. subst J.
  destruct INV as (t0 & t1 & t2 & s0 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd &
                   c3 & ds & c4 & bi & c5 & done & -> & HJ7 & L0 & L1 & L2 & (CUR & DAT & LEN & HP & HN & HPN) & CDP & CEP & PF & DS &
                   RI & STEPS & LD & SET & PL & NI & DD & DONE & JUNK & (jk & CJ) & SV & ST & MU & WM & MI).
  rewrite fm_odd, fl_odd, n8_nat in PL. rewrite n8_nat in NI.
  set (SP := bv_unsigned fp) in *.
  assert (ESP : SP = bv_unsigned fp) by reflexivity.
  set (Jz := Z.of_nat 7) in *.
  assert (EJz : Jz = Z.of_nat 7) by reflexivity.
  assert (UA0 : bv_unsigned (wz (SP + 440)) = SP + 440) by (apply unsigned_lit; lia).
  pose proof rt_piece_proof as RP. unfold rt_piece_stmt in RP.
  destruct (sj_parts m (SP + 248 + 24 * Jz) (JUNK 7%nat ltac:(lia))) as (xin & xout & xfl & SIN & SOUT).
  destruct (roc_split m P rest 3 DAT) as [D3 _].
  destruct (cur_move3 m P N rest DAT LEN HN) as (DR1 & LR1 & LF1).
  eapply evt_cut.
  { apply (RP (wz lf_ret_i1) fp gp tp t0 t1 t2 s0 (wz (SP + 264 + 24 * Jz)) (wz (SP + 440)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz (SP + 456)) (wz lf_itab) (wz (SP + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             Fr fc m lo P N 65536 (firstn 3 rest)); rewrite ?UA0; first [reflexivity| assumption| lia]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & MU1 & WM1 & MI1 & ST1 & CUR1).
  rewrite UA0 in MU1, CUR1.
  rewrite ret_pc_even by (unfold lf_ret_i1; first [lia| reflexivity]).
  pose proof (piece_rng (firstn 3 rest)) as PR1.
  pose proof lf_s5_proof as S5. unfold lf_s5_stmt in S5.
  assert (SIN1 : rw_cells psegs m1 (SP + 264 + 24 * Jz + -16) [C8 xin]).
  { eapply rw_cells_transport; [eapply rwc_eq; [exact SIN| lia]| exact MU1| exact WM1| cbn [cells_size csize]; dj]. }
  eapply evt_cut.
  { apply (S5 (wz lf_ret_i1) fp gp tp t0' t1' t2' s0 a1' a2' a3' a4' a5' a6' a7' s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' xin
             Fr fc m1 Jz (SP + 264 + 24 * Jz) (piece_val (firstn 3 rest) 65536)); first [reflexivity| assumption| lia]. }
  intros ms2 (m2 & -> & VIN2 & MU2 & WM2 & MI2).
  set (P1 := P + Z.min N 3) in *.
  set (N1 := N - Z.min N 3) in *.
  assert (EP1 : P1 = P + Z.min N 3) by reflexivity.
  assert (EN1 : N1 = N - Z.min N 3) by reflexivity.
  assert (CUR2 : rw_cells psegs m2 (SP + 440) [C8 (wz P1); C8 (wz N1)]).
  { eapply rw_cells_transport; [exact CUR1| exact MU2| exact WM2| cbn [cells_size csize]; dj]. }
  assert (DR12 : ro_cells psegs m2 P1 (map C1 (skipn 3 rest))).
  { eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR1| exact MU1| rewrite cs_c1; dj]| exact MU2|].
    rewrite cs_c1. dj. }
  assert (ST2 : stk psegs m2 lo SP) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| dj]).
  destruct (roc_split m2 P1 (skipn 3 rest) 3 DR12) as [D3b _].
  destruct (cur_move3 m2 P1 N1 (skipn 3 rest) DR12 LR1 ltac:(lia)) as (DR2 & LR2 & LF2).
  eapply evt_cut.
  { apply (RP (wz lf_ret_i2) fp gp tp t0' t1' t2' s0 (wz (SP + 264 + 24 * Jz)) (wz (SP + 440)) (wz 65536) a2' a3' a4'
             a5' a6' a7' (wz (SP + 456)) (wz lf_itab) (wz (SP + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
             Fr fc m2 lo P1 N1 65536 (firstn 3 (skipn 3 rest))); rewrite ?UA0; first [reflexivity| assumption| lia]. }
  intros ms3 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 &
              -> & MU3 & WM3 & MI3 & ST3 & CUR3).
  rewrite UA0 in MU3, CUR3.
  rewrite ret_pc_even by (unfold lf_ret_i2; first [lia| reflexivity]).
  pose proof (piece_rng (firstn 3 (skipn 3 rest))) as PR2.
  set (P2 := P1 + Z.min N1 3) in *.
  set (N2 := N1 - Z.min N1 3) in *.
  assert (EP2 : P2 = P1 + Z.min N1 3) by reflexivity.
  assert (EN2 : N2 = N1 - Z.min N1 3) by reflexivity.
  assert (DR23 : ro_cells psegs m3 P2 (map C1 (skipn 3 (skipn 3 rest)))).
  { eapply ro_cells_transport; [exact DR2| exact MU3| rewrite cs_c1; dj]. }
  assert (X3 : forall A cs, rw_cells psegs m A cs ->
             disjoint_from [(SP - 32, SP); (SP + 440, SP + 440 + 16)] A (Z.of_nat (cells_size cs)) ->
             disjoint_from [(SP + 264 + 24 * Jz + -16, SP + 264 + 24 * Jz + -8)] A (Z.of_nat (cells_size cs)) ->
             rw_cells psegs m3 A cs).
  { intros A cs H D1 D2. eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [exact H| exact MU1| exact WM1| exact D1]| exact MU2| exact WM2| exact D2]| exact MU3| exact WM3| exact D1]. }
  assert (SOUT3 : rw_cells psegs m3 (SP + 264 + 24 * Jz + -8) [C8 xout; C4 xfl])
    by (apply X3; [eapply rwc_eq; [exact SOUT| lia]| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]).
  assert (VIN3 : rw_cells psegs m3 (SP + 264 + 24 * Jz + -16) [C8 (wz (piece_val (firstn 3 rest) 65536))]).
  { eapply rw_cells_transport; [exact VIN2| exact MU3| exact WM3| cbn [cells_size csize]; dj]. }
  assert (MU03 : munch [(SP - 32, SP + 992)] m0 m3).
  { eapply munch_step; [eapply munch_step; [eapply munch_step; [exact MU| exact MU1| sfp]| exact MU2| sfp]| exact MU3|
      sfp]. }
  assert (WM03 : wmono psegs m0 m3) by (eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; eauto|]|]; eauto).
  change (8 - 7)%nat with 1%nat in STEPS.
  rewrite steps_step in STEPS. cbn [steps_of fst snd] in STEPS.
  assert (CASES : 1 <= N2 \/ N2 = 0) by lia.
  destruct CASES as [C1|C0].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; try rewrite ER2 in DR23; try rewrite ER2 in LR2;
      try rewrite ER2 in STEPS; cbn [length] in LR2; [lia|].
    cbn [rd8 map fst snd] in STEPS.
    pose proof lf_s6x_proof as S6. unfold lf_s6x_stmt in S6.
    destruct (ro_c1_split m3 P2 b rest3 DR23) as [RB DR3].
    eapply evt_cut.
    { apply (S6 (wz lf_ret_i2) fp gp tp t0'' t1'' t2'' s0 a1'' a2'' a3'' a4'' a5'' a6'' a7'' s6 s7 s8 s9 s10 s11 t3'' t4''
               t5'' t6'' xout xfl b Fr fc m3 (SP + 264 + 24 * Jz) (piece_val (firstn 3 (skipn 3 rest)) 65536) P2 N2);
        first [reflexivity| assumption| lia]. }
    intros ms4 (a0s & a1s & a2s & m4 & -> & CUR4 & FL4 & MU4 & WM4 & MI4).
    assert (X4 : forall A cs, rw_cells psegs m A cs ->
               disjoint_from [(SP - 32, SP); (SP + 440, SP + 440 + 16)] A (Z.of_nat (cells_size cs)) ->
               disjoint_from [(SP + 264 + 24 * Jz + -16, SP + 264 + 24 * Jz + 4)] A (Z.of_nat (cells_size cs)) ->
               rw_cells psegs m4 A cs).
    { intros A cs H D1 D2. eapply rw_cells_transport; [apply X3; [exact H| exact D1|]| exact MU4| exact WM4|].
      - clear -D2. cbn [disjoint_from] in *. repeat split; lia.
      - clear -D1 D2 ESP. cbn [disjoint_from] in *. repeat split; lia. }
    apply evt_done. unfold plan_post.
    set (is := done ++ [mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                               (iflush_of (bv_unsigned b))]).
    exists t0'', t1'', t2'', a0s, a1s, a2s, a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m4, (P2 + 1), (N2 - 1),
      rest3, (mkPlan st (Z.odd mb) (Z.odd (Z.shiftr mb 1)) (S (Z.to_nat (bd mod 8))) ds (S (Z.to_nat (bi mod 8))) is).
    rewrite <- ESP.
    split; [reflexivity|].
    split; [eapply plan_of; [exact PF| exact DS| exact RI| exact STEPS]|].
    split; [exact L0|]. split; [lia|]. split; [lia|].
    split.
    { split; [exact CUR4|]. split.
      - eapply ro_cells_transport; [exact DR3| exact MU4|]. rewrite cs_c1. dj.
      - split; [lia|]. lia. }
    split; [lia|]. split; [lia|].
    split.
    { apply plan_cells_shift. unfold plan_cellsF. cbn [p_set p_file p_finlast p_nd p_ni p_d p_i].
      split; [apply X4; [exact SET| cbn [settings_cells cells_size csize]; dj| cbn [settings_cells cells_size csize]; dj]|].
      split; [apply X4; [exact PL| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
      split; [apply X4; [exact NI| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
      split.
      - intros k Hk. apply X4; [apply DD; exact Hk| unfold step_cells; cbn [cells_size csize]; dj|
                                unfold step_cells; cbn [cells_size csize]; dj].
      - intros k Hk. unfold is. destruct (Nat.eq_dec k 7) as [->|NE].
        + rewrite (nth_snoc done _ dflt_step 7 LD). unfold step_cells. cbn [st_in st_out st_flush].
          rewrite iflush_lf.
          change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
            C4 (wz (lf_ifl (bv_unsigned b)))] with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++
            [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536)); C4 (wz (lf_ifl (bv_unsigned b)))]).
          apply (rwc_join _ _ (SP + 264 + 24 * Jz + -8)).
          * eapply rw_cells_transport; [eapply rwc_eq; [exact VIN3| lia]| exact MU4| exact WM4|
              cbn [cells_size csize]; dj].
          * exact FL4.
          * cbn [cells_size csize]. lia.
        + rewrite app_nth1 by lia.
          apply X4; [apply DONE; lia| unfold step_cells; cbn [cells_size csize]; dj|
                     unfold step_cells; cbn [cells_size csize]; dj]. }
    split; [exists jk; apply X4; [exact CJ| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
    split; [apply X4; [exact SV| dj| dj]|].
    split; [eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| dj]|].
    split; [eapply munch_step; [exact MU03| exact MU4| sfp]|].
    split; [eapply wmono_trans; eauto| exact MI4].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; try rewrite ER2 in DR23; try rewrite ER2 in LR2;
      try rewrite ER2 in STEPS; cbn [length] in LR2; [|lia].
    cbn [rd8 map fst snd] in STEPS.
    pose proof lf_s6xz_proof as S6. unfold lf_s6xz_stmt in S6.
    rewrite C0 in CUR3.
    eapply evt_cut.
    { apply (S6 (wz lf_ret_i2) fp gp tp t0'' t1'' t2'' s0 a1'' a2'' a3'' a4'' a5'' a6'' a7'' s6 s7 s8 s9 s10 s11 t3'' t4''
               t5'' t6'' xout xfl Fr fc m3 (SP + 264 + 24 * Jz) (piece_val (firstn 3 (skipn 3 rest)) 65536) P2);
        first [reflexivity| assumption| lia]. }
    intros ms4 (a0s & m4 & -> & FL4 & MU4 & WM4 & MI4).
    assert (X4 : forall A cs, rw_cells psegs m A cs ->
               disjoint_from [(SP - 32, SP); (SP + 440, SP + 440 + 16)] A (Z.of_nat (cells_size cs)) ->
               disjoint_from [(SP + 264 + 24 * Jz + -16, SP + 264 + 24 * Jz + 4)] A (Z.of_nat (cells_size cs)) ->
               rw_cells psegs m4 A cs).
    { intros A cs H D1 D2. eapply rw_cells_transport; [apply X3; [exact H| exact D1|]| exact MU4| exact WM4|].
      - clear -D2. cbn [disjoint_from] in *. repeat split; lia.
      - clear -D2. cbn [disjoint_from] in *. repeat split; lia. }
    apply evt_done. unfold plan_post.
    set (is := done ++ [mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                               (iflush_of 0)]).
    exists t0'', t1'', t2'', a0s, a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m4, P2, 0, [],
      (mkPlan st (Z.odd mb) (Z.odd (Z.shiftr mb 1)) (S (Z.to_nat (bd mod 8))) ds (S (Z.to_nat (bi mod 8))) is).
    rewrite <- ESP.
    split; [reflexivity|].
    split; [eapply plan_of; [exact PF| exact DS| exact RI| exact STEPS]|].
    split; [exact L0|]. split; [lia|]. split; [lia|].
    split.
    { split; [eapply rw_cells_transport; [exact CUR3| exact MU4| exact WM4| cbn [cells_size csize]; dj]|]. split.
      - apply roc_nil. lia.
      - split; [reflexivity|]. lia. }
    split; [lia|]. split; [lia|].
    split.
    { apply plan_cells_shift. unfold plan_cellsF. cbn [p_set p_file p_finlast p_nd p_ni p_d p_i].
      split; [apply X4; [exact SET| cbn [settings_cells cells_size csize]; dj| cbn [settings_cells cells_size csize]; dj]|].
      split; [apply X4; [exact PL| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
      split; [apply X4; [exact NI| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
      split.
      - intros k Hk. apply X4; [apply DD; exact Hk| unfold step_cells; cbn [cells_size csize]; dj|
                                unfold step_cells; cbn [cells_size csize]; dj].
      - intros k Hk. unfold is. destruct (Nat.eq_dec k 7) as [->|NE].
        + rewrite (nth_snoc done _ dflt_step 7 LD). unfold step_cells. cbn [st_in st_out st_flush].
          change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
            C4 (wz (iflush_of 0))] with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++
            [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536)); C4 (wz 0)]).
          apply (rwc_join _ _ (SP + 264 + 24 * Jz + -8)).
          * eapply rw_cells_transport; [eapply rwc_eq; [exact VIN3| lia]| exact MU4| exact WM4|
              cbn [cells_size csize]; dj].
          * exact FL4.
          * cbn [cells_size csize]. lia.
        + rewrite app_nth1 by lia.
          apply X4; [apply DONE; lia| unfold step_cells; cbn [cells_size csize]; dj|
                     unfold step_cells; cbn [cells_size csize]; dj]. }
    split; [exists jk; apply X4; [exact CJ| cbn [cells_size csize]; dj| cbn [cells_size csize]; dj]|].
    split; [apply X4; [exact SV| dj| dj]|].
    split; [eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| dj]|].
    split; [eapply munch_step; [exact MU03| exact MU4| sfp]|].
    split; [eapply wmono_trans; eauto| exact MI4].
Qed.

(** ** 11. The chain: from the entry to the mode dispatch *)

Theorem pc_plan : forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (Fr : bvmap 5 word) (fc : bv 32) (m : mem) (lo D SZ : Z) (bs : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp - 992 ->
    0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
    ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ ->
    mem_inv psegs m ->
    evt psegs (plan_post gp tp s6 s7 s8 s9 s10 s11 (wz (bv_unsigned sp - 992)) Fr fc lo m
                 (map (fun b => bv_unsigned b) bs) (lf_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8) D (D + SZ))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Fr (wz rt_entry_entry) fc None m (seg_rom psegs)).
Proof.
  intros until bs. intros ST LO HD HSZ HDL DAT LEN MI.
  set (fp := wz (bv_unsigned sp - 992)).
  set (c := map (fun b => bv_unsigned b) bs).
  set (sv := lf_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8).
  assert (DL : forall n ms, (n <= 7)%nat -> dinv gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m c sv D (D + SZ) (7 - n) ms ->
                 evt psegs (dinv gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m c sv D (D + SZ) 7) ms).
  { induction n as [|n IH]; intros ms Hn H.
    - apply evt_done. exact H.
    - eapply evt_cut; [apply pc_dloop with (K := (7 - S n)%nat); [lia| exact H]|]. intros ms' H'. apply IH; [lia|].
      replace (7 - n)%nat with (S (7 - S n)) by lia. exact H'. }
  assert (IL : forall n ms, (n <= 7)%nat -> iinv gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m c sv D (D + SZ) (7 - n) ms ->
                 evt psegs (iinv gp tp s6 s7 s8 s9 s10 s11 fp Fr fc lo m c sv D (D + SZ) 7) ms).
  { induction n as [|n IH]; intros ms Hn H.
    - apply evt_done. exact H.
    - eapply evt_cut; [apply pc_iloop with (J := (7 - S n)%nat); [lia| exact H]|]. intros ms' H'. apply IH; [lia|].
      replace (7 - n)%nat with (S (7 - S n)) by lia. exact H'. }
  eapply evt_cut; [eapply pc_prefix; eauto|]. intros ms0 H0.
  eapply evt_cut; [apply (DL 7%nat); [lia| exact H0]|]. intros ms1 H1.
  eapply evt_cut; [eapply pc_dlast; [reflexivity| exact H1]|]. intros ms2 H2.
  eapply evt_cut; [apply (IL 7%nat); [lia| exact H2]|]. intros ms3 H3.
  eapply pc_ilast; [reflexivity| exact H3].
Qed.

(** ** 12. Under implM: the model's plan decode is pure, so the harness's entry refines any continuation of
    [plan_decode] that the mode dispatch refines *)

Corollary pc_plan_implM : forall {St A : Type} (k : rt_plan -> list Z -> @Monad.M St A) (s : St)
    (Q : A -> St -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (m : mem) (lo D SZ : Z) (bs : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp - 992 ->
    0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
    ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ ->
    mem_inv psegs m ->
    (forall ms', plan_post gp tp s6 s7 s8 s9 s10 s11 (wz (bv_unsigned sp - 992)) Fr fc lo m
                   (map (fun b => bv_unsigned b) bs) (lf_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8) D (D + SZ) ms' ->
       Monad.implM psegs (k (fst (plan_decode (map (fun b => bv_unsigned b) bs)))
                            (snd (plan_decode (map (fun b => bv_unsigned b) bs)))) s Q ms') ->
    Monad.implM psegs (k (fst (plan_decode (map (fun b => bv_unsigned b) bs)))
                         (snd (plan_decode (map (fun b => bv_unsigned b) bs)))) s Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Fr (wz rt_entry_entry) fc None m (seg_rom psegs)).
Proof.
  intros St A k s Q. intros until bs. intros ST LO HD HSZ HDL DAT LEN MI K.
  eapply Monad.implM_evt; [eapply pc_plan; eauto| exact K].
Qed.

(** The same in the model's let form: RtMProg's [rt_fuzz_one] begins [let '(pl, rest) := plan_decode d in ...]. *)
Corollary pc_plan_implM_let : forall {St A : Type} (k : rt_plan -> list Z -> @Monad.M St A) (s : St)
    (Q : A -> St -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (m : mem) (lo D SZ : Z) (bs : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp - 992 ->
    0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
    ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ ->
    mem_inv psegs m ->
    (forall ms' pl rest, plan_decode (map (fun b => bv_unsigned b) bs) = (pl, rest) ->
       plan_post gp tp s6 s7 s8 s9 s10 s11 (wz (bv_unsigned sp - 992)) Fr fc lo m
         (map (fun b => bv_unsigned b) bs) (lf_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8) D (D + SZ) ms' ->
       Monad.implM psegs (k pl rest) s Q ms') ->
    Monad.implM psegs (let '(pl, rest) := plan_decode (map (fun b => bv_unsigned b) bs) in k pl rest) s Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Fr (wz rt_entry_entry) fc None m (seg_rom psegs)).
Proof.
  intros St A k s Q. intros until bs. intros ST LO HD HSZ HDL DAT LEN MI K.
  destruct (plan_decode (map (fun b => bv_unsigned b) bs)) as [pl rest] eqn:E.
  change (Monad.implM psegs (k (fst (pl, rest)) (snd (pl, rest))) s Q
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     t3 t4 t5 t6) Fr (wz rt_entry_entry) fc None m (seg_rom psegs))).
  rewrite <- E.
  eapply pc_plan_implM; try eassumption.
  intros ms' H. rewrite E. cbn [fst snd]. exact (K ms' pl rest eq_refl H).
Qed.
