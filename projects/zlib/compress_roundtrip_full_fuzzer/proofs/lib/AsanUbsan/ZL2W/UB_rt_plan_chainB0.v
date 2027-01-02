(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_rt_plan_chainB0 — NEW (       ,           ; the RT-both harness chain merge,           s1): the
      generic pieces of the plan chain on the both-sanitizer round-trip image (RtImageB), for UB_rt_plan_chainB.

    The chain on image B has UU_rt_plan_chainA's shape (the mode / nd / ni / flush bytes are rt_u8 CALLS) and
    UA_rt_plan_chainA's frame (ASan's: the fake-stack frame FK, or the real frame FB carved below S1; the frame's
    196 shadow bytes; the cursor's and the take-out slot's shadow zero).  Every UB_rt_entry_plan segment from 2z on
    is stated over one context [lfb_ctx m lo SP0 S1 FB FK SP] for any FK, so one chain serves both arms.

    This file: the cell / stack / shadow lemmas, copied word for word from UU_rt_plan_chainA and UA_rt_plan_chainA
    (they are image-generic proofs over the [psegs] notation, bound here to RtImageB.rtb_psegs), and the B layout:
    the frame's plan slots, the locals at S1 + 24, the write footprint of the plan part, the protected ranges.

    v6 port (         ,                 group G10a): the frame of UB_rt_entry_plan         , 1568 bytes and 196 shadow
    bytes, the plan at FB + 1072 (d[] at FB + 1120, i[] at FB + 1312, the frame's tail FB + 1504 .. FB + 1568), and
    lfb_loc's v6 slots S1 + 24 .. S1 + 56 (FB + 688, FB + 528, FB + 480, FB + 416, FK). *)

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
  AsanUbsan.ZL2W.UB_rt_alloc AsanUbsan.ZL2W.UB_rt_piece AsanUbsan.ZL2W.UB_rt_entry_plan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.UB_rt_settings_decode.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

                                                             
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

                                                              
Lemma munch_step : forall W0 W m0 m m', munch W0 m0 m -> munch W m m' -> sub_fp W W0 -> munch W0 m0 m'.
Proof. intros. eapply munch_trans; [eassumption| eapply munch_weaken; eassumption]. Qed.

Ltac dj := cbn [disjoint_from]; repeat split; lia.
Ltac sfp := let x := fresh "x" in let H := fresh "H" in
  intros x H; cbn [outside] in *; repeat split; try exact I; lia.

                                                              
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

(** ** 3U. The cursor reads and the deflate steps' loop head (UBSan frame) *)

(** rt_u8's value is a byte's value: the next byte, or 0 at the end *)
Lemma u8_byte : forall bs : list byte, exists b : byte, u8_of bs = bv_unsigned b.
Proof. intros [|b bs]; [exists (Z_to_bv 8 0); reflexivity| exists b; reflexivity]. Qed.

(** rt_u8 on the cursor's next (at most one) byte reads what RtLoop's rd8 reads *)
Lemma u8_rd8 : forall l : list byte,
  u8_of (firstn 1 l) = fst (rd8 (map (fun b => bv_unsigned b) l))
  /\ snd (rd8 (map (fun b => bv_unsigned b) l)) = map (fun b => bv_unsigned b) (skipn 1 l).
Proof. intros [|b l]; split; reflexivity. Qed.

(** the cursor's bytes cut after (at most) [k] of them *)
Lemma cur_cut : forall m P N (rest : list byte) k,
  ro_cells psegs m P (map C1 rest) -> length rest = Z.to_nat N -> 0 <= N ->
  ro_cells psegs m P (map C1 (firstn k rest)) /\ length (firstn k rest) = Z.to_nat (Z.min N (Z.of_nat k))
  /\ ro_cells psegs m (P + Z.min N (Z.of_nat k)) (map C1 (skipn k rest))
  /\ length (skipn k rest) = Z.to_nat (N - Z.min N (Z.of_nat k)).
Proof.
  intros m P N rest k H L HN. destruct (roc_split m P rest k H) as [H1 H2].
  rewrite length_firstn in H2. rewrite length_firstn, length_skipn.
  split; [exact H1|]. split; [lia|]. split; [eapply roc_eq; [exact H2| lia]| lia].
Qed.

                                                              
Lemma pca_c8_cons : forall m A w cs, rw_cells psegs m A [C8 w] -> rw_cells psegs m (A + 8) cs ->
  rw_cells psegs m A (C8 w :: cs).
Proof.
  intros m A w cs H1 H2. change (C8 w :: cs) with ([C8 w] ++ cs).
  eapply rwc_join; [exact H1| exact H2| cbn [cells_size csize]; lia].
Qed.

Lemma pca_c4_cons : forall m A w cs, rw_cells psegs m A [C4 w] -> rw_cells psegs m (A + 4) cs ->
  rw_cells psegs m A (C4 w :: cs).
Proof.
  intros m A w cs H1 H2. change (C4 w :: cs) with ([C4 w] ++ cs).
  eapply rwc_join; [exact H1| exact H2| cbn [cells_size csize]; lia].
Qed.

Lemma zshR_munch : forall W (m m' : mem) A k, zshR psegs m A k -> munch W m m' ->
  disjoint_from W (shad A) (Z.of_nat k) -> zshR psegs m' A k.
Proof.
  intros W m m' A k H MU D. unfold zshR in *.
  apply (bytes_at_transport psegs W m m' (shad A) (repeat z8 k)); [exact H| exact MU| rewrite repeat_length; exact D].
Qed.

Lemma acc_munch : forall W (m m' : mem) a n, munch W m m' ->
  (forall i, 0 <= i < n -> disjoint_from W (shad (a + i)) 1) -> acc psegs m a n -> acc psegs m' a n.
Proof.
  intros W m m' a n MU D H i Hi. destruct (H i Hi) as [b [B OK]]. exists b. split; [| exact OK].
  eapply bytes_at_transport; [exact B| exact MU| exact (D i Hi)].
Qed.

Lemma acc_munch_lo : forall W (m m' : mem) a n lo, munch W m m' ->
  (forall x, a <= x < a + n -> shad x < lo) -> Forall (fun iv => lo <= fst iv) W -> acc psegs m a n -> acc psegs m' a n.
Proof.
  intros W m m' a n lo MU HL HW H. eapply acc_munch; [exact MU| | exact H].
  intros i Hi. specialize (HL (a + i) ltac:(lia)). clear H MU. induction W as [|[l h] W IH]; cbn [disjoint_from]; [exact I|].
  inversion HW as [|? ? H1 H2]; subst. cbn [fst] in H1. split; [left; lia| exact (IH H2)].
Qed.

                                                              
Lemma pca_psegs_w_r : forallb (fun seg => negb (seg_writable seg) || seg_readable seg) psegs = true.
Proof. vm_compute. reflexivity. Qed.

Lemma pca_find_segment_in : forall segs a n seg, find_segment segs a n = Some seg -> In seg segs.
Proof.
  induction segs as [|s0 segs IH]; intros a n seg H; cbn in H; [discriminate|].
  destruct (_ && _); [injection H as <-; left; reflexivity| right; eapply IH; eassumption].
Qed.

Lemma pca_wview_mrd : forall (m : mem) a, wview psegs m a <> None -> exists b, mrd psegs m a = Some b.
Proof.
  intros m a H. unfold wview, mrd in *. destruct (m a) as [b|]; [exists b; reflexivity|].
  unfold seg_rom, memory_read.
  destruct (find_segment psegs (bv_unsigned a) 1) as [seg|] eqn:FS; [| contradiction].
  change (Z.of_N 1) with 1. rewrite FS.
  pose proof (pca_find_segment_in _ _ _ _ FS) as IN.
  pose proof pca_psegs_w_r as W. rewrite forallb_forall in W. specialize (W seg IN).
  destruct (seg_writable seg) eqn:SW; [| contradiction]. cbn in W. rewrite W.
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
  destruct (segment_byte_at _ _) as [b|]; [| contradiction]. exists b. reflexivity.
Qed.

Lemma pca_stk_of : forall (m : mem) A cs B, rw_cells psegs m A cs -> A + Z.of_nat (cells_size cs) = B ->
  stk psegs m A B.
Proof. intros m A cs B H E. rewrite <- E. exact (stk_of_rw_cells psegs m A cs H). Qed.

Lemma pca_stk_wmono : forall (m m' : mem) lo hi, stk psegs m lo hi -> wmono psegs m m' -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) W. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [Hw _]. pose proof (W _ Hw) as Hw'. split; [exact Hw' | exact (pca_wview_mrd m' _ Hw')].
Qed.

                                                              
Lemma pca_shad_add8 : forall x k, shad (x + 8 * k) = shad x + k.
Proof. intros x k. unfold shad. rewrite (Z.mul_comm 8 k), Z.div_add by lia. lia. Qed.

Lemma pca_shad_mono : forall x y, x <= y -> shad x <= shad y.
Proof. intros x y H. unfold shad. pose proof (Z.div_le_mono x y 8 ltac:(lia) H). lia. Qed.

Lemma pca_shad_lt : forall x y, x + 8 <= y -> shad x + 1 <= shad y.
Proof. intros x y H. unfold shad. Z.div_mod_to_equations. lia. Qed.

(** ** B. The both image's layout (UB_rt_entry_plan) *)

(** a sub-range of a range apart from W is apart from W *)
Lemma dj_sub : forall W A n B k, disjoint_from W A n -> A <= B -> B + k <= A + n -> 0 <= k -> disjoint_from W B k.
Proof.
  induction W as [|[l h] W IH]; intros A n B k H H1 H2 H3; cbn [disjoint_from] in *; [exact I|].
  destruct H as [H0 HW]. split; [lia| exact (IH A n B k HW H1 H2 H3)].
Qed.

(** the plan's slots in the frame block FB + 24 .. FB + 1568 (the plan at FB + 1072: settings 28 bytes, file_mode /
    finish_last at 1100, nd 1108, ni 1112, d[8] at 1120, i[8] at 1312) *)
Lemma fb_split : forall m FB jk,
  rw_cells psegs m (FB + 24) [CB 1544 jk] ->
  (exists j0, rw_cells psegs m (FB + 1072) [CB 28 j0])
  /\ (exists x0 x1 : word, rw_cells psegs m (FB + 1100) [C4 x0; C4 x1])
  /\ (exists xnd : word, rw_cells psegs m (FB + 1108) [C4 xnd])
  /\ (exists xni : word, rw_cells psegs m (FB + 1112) [C4 xni])
  /\ (forall k, (0 <= k < 8)%nat -> slot_junk m (FB + 1120 + 24 * Z.of_nat k))
  /\ (forall k, (0 <= k < 8)%nat -> slot_junk m (FB + 1312 + 24 * Z.of_nat k)).
Proof.
  intros m FB jk HB.
  split; [|split; [|split; [|split; [|split]]]].
  - exists (firstn 28 (skipn 1048 jk)). eapply rwc_eq; [exact (rwc_cut m (FB + 24) 1544 jk 1048 28 HB ltac:(lia))| lia].
  - destruct (rwc_w4 m (FB + 24) 1544 jk 1076 HB ltac:(lia)) as [x0 H0].
    destruct (rwc_w4 m (FB + 24) 1544 jk 1080 HB ltac:(lia)) as [x1 H1].
    exists x0, x1. change [C4 x0; C4 x1] with ([C4 x0] ++ [C4 x1]).
    apply (rwc_join _ _ (FB + 1104)); [eapply rwc_eq; [exact H0| lia]| eapply rwc_eq; [exact H1| lia]
                                     | cbn [cells_size csize]; lia].
  - destruct (rwc_w4 m (FB + 24) 1544 jk 1084 HB ltac:(lia)) as [x H0]. exists x. eapply rwc_eq; [exact H0| lia].
  - destruct (rwc_w4 m (FB + 24) 1544 jk 1088 HB ltac:(lia)) as [x H0]. exists x. eapply rwc_eq; [exact H0| lia].
  - intros k Hk. replace (FB + 1120 + 24 * Z.of_nat k) with (FB + 24 + Z.of_nat (1096 + 24 * k)) by lia.
    apply (slot_of_cb m (FB + 24) 1544 jk). exact HB. lia.
  - intros k Hk. replace (FB + 1312 + 24 * Z.of_nat k) with (FB + 24 + Z.of_nat (1288 + 24 * k)) by lia.
    apply (slot_of_cb m (FB + 24) 1544 jk). exact HB. lia.
Qed.

(** the frame block's parts outside the plan: FB + 24 .. FB + 1072 and FB + 1504 .. FB + 1568 *)
Lemma fb_rest : forall m FB jk,
  rw_cells psegs m (FB + 24) [CB 1544 jk] ->
  rw_cells psegs m (FB + 24) [CB 1048 (firstn 1048 jk)] /\ rw_cells psegs m (FB + 1504) [CB 64 (firstn 64 (skipn 1480 jk))].
Proof.
  intros m FB jk HB. split.
  - pose proof (rwc_cut m (FB + 24) 1544 jk 0 1048 HB ltac:(lia)) as H. cbn [skipn] in H. eapply rwc_eq; [exact H| lia].
  - pose proof (rwc_cut m (FB + 24) 1544 jk 1480 64 HB ltac:(lia)) as H. eapply rwc_eq; [exact H| lia].
Qed.

(** the spill slots at S1 + 24 .. S1 + 152 (lfb_loc; v6: S1 + 24 .. S1 + 56 hold FB + 688, FB + 528, FB + 480,
    FB + 416 and the fake-stack frame FK), cut where the plan part reads or writes them *)
Lemma loc_split : forall m S1 FB FK p n j64 j96 j128,
  rw_cells psegs m (S1 + 24) (lfb_loc FB FK p n j64 j96 j128) ->
  rw_cells psegs m (S1 + 24) [C8 (wz (FB + 688))]
  /\ rw_cells psegs m (S1 + 32) [C8 (wz (FB + 528)); C8 (wz (FB + 480)); C8 (wz (FB + 416)); C8 (wz FK)]
  /\ rw_cells psegs m (S1 + 64) [CB 16 j64]
  /\ rw_cells psegs m (S1 + 80) [C8 (wz (FB + 32)); C8 (wz (FB + 1072))]
  /\ rw_cells psegs m (S1 + 96) [CB 24 j96; C8 (wz FB)]
  /\ rw_cells psegs m (S1 + 128) [CB 8 j128]
  /\ rw_cells psegs m (S1 + 136) [C8 (wz p); C8 (wz n)].
Proof.
  intros m S1 FB FK p n j64 j96 j128 H. unfold lfb_loc in H.
  change [C8 (wz (FB + 688)); C8 (wz (FB + 528)); C8 (wz (FB + 480)); C8 (wz (FB + 416)); C8 (wz FK); CB 16 j64;
          C8 (wz (FB + 32)); C8 (wz (FB + 1072)); CB 24 j96; C8 (wz FB); CB 8 j128; C8 (wz p); C8 (wz n)]
    with ([C8 (wz (FB + 688))] ++ [C8 (wz (FB + 528)); C8 (wz (FB + 480)); C8 (wz (FB + 416)); C8 (wz FK)]
          ++ [CB 16 j64] ++ [C8 (wz (FB + 32)); C8 (wz (FB + 1072))] ++ [CB 24 j96; C8 (wz FB)] ++ [CB 8 j128]
          ++ [C8 (wz p); C8 (wz n)]) in H.
  apply rwc_app in H. destruct H as [L1 H].
  apply rwc_app in H. destruct H as [L2 H].
  apply rwc_app in H. destruct H as [L3 H].
  apply rwc_app in H. destruct H as [L4 H].
  apply rwc_app in H. destruct H as [L5 H].
  apply rwc_app in H. destruct H as [L6 L7].
  cbn [cells_size csize] in L2, L3, L4, L5, L6, L7.
  split; [exact L1|].
  split; [eapply rwc_eq; [exact L2| lia]|].
  split; [eapply rwc_eq; [exact L3| lia]|].
  split; [eapply rwc_eq; [exact L4| lia]|].
  split; [eapply rwc_eq; [exact L5| lia]|].
  split; [eapply rwc_eq; [exact L6| lia]|].
  eapply rwc_eq; [exact L7| lia].
Qed.

(** ** The plan part's writes and what it keeps *)

(** where the plan part's tail writes, on either arm: the callees' frames below SP, the plan in the frame, the two
    spill slots segment 4l fills (S1 + 64, S1 + 72), the take-out slot (S1 + 128) and the cursor (S1 + 136) *)
Definition WRB (S1 FB SP : Z) : list (Z * Z) :=
  [(SP - 80, SP); (FB + 1072, FB + 1504); (S1 + 64, S1 + 80); (S1 + 128, S1 + 152)].

(** what it reads and never writes, every range below lo: the take-out slot's and cursor's shadow, the shadow
    offset's two cells, the frame's shadow, the input and its shadow, the three tables' shadow *)
Definition protB (S1 FB D SZ : Z) : list (Z * Z) :=
  [(shad (S1 + 128), 3); (rtb_got_shadow, 8); (rtb_shadow_dyn, 8); (shad FB, 196); (D, SZ); (shad D, SZ / 8 + 2);
   (shad lfb_dtab, 3); (shad lfb_itab, 3); (shad UB_rt_settings_decode.rtb_strategy_table, 3)].

(** the both image's bounds: its first segment's base and its last segment's end (rtb_psegs:         ..         ) *)
Definition pcb_img_lo : Z := 0x10000.
Definition pcb_img_hi : Z := 0x5ff000.

(** the fake frame, when it lies below lo, lies apart from every protected range, outside the image, and outside the
    shadow of user space (with the locals and the input below UTOP when it lies above that shadow); the real frame
    and a fake frame above SP0 lie above lo, so apart by geometry.  These are __asan_stack_malloc's post facts
    (UA_rt_plan_chainA.pca_fake_obl's premises on FF, at the both image) *)
Definition fapB (FK FB lo S1 D SZ : Z) : Prop :=
  FK <> 0 -> FB + 1568 <= lo ->
  (forall r, In r (protB S1 FB D SZ) -> fst r + snd r <= FB \/ FB + 1568 <= fst r)
  /\ (FB + 1568 <= pcb_img_lo \/ pcb_img_hi <= FB)
  /\ (FB + 1568 <= shad 0 \/ (shad UTOP <= FB /\ S1 + 152 <= UTOP /\ D + SZ + 6 <= UTOP)).

(** the facts at the state the plan part's tail starts from, which it reads and never writes *)
Definition keepB (m : mem) (lo SP0 S1 FB FK SP D SZ : Z) (bs : list byte) : Prop :=
  lfb_ctx m lo SP0 S1 FB FK SP
  /\ (forall x, 0 <= x < SP0 -> shad x < lo) /\ lo + 4384 <= SP0
  /\ acc psegs m lfb_dtab 20 /\ acc psegs m lfb_itab 20 /\ acc psegs m UB_rt_settings_decode.rtb_strategy_table 20
  /\ ro_cells psegs m D (map C1 bs) /\ length bs = Z.to_nat SZ /\ 0 < D /\ 0 <= SZ /\ D + SZ + 8 <= lo
  /\ acc psegs m D SZ
  /\ fapB FK FB lo S1 D SZ.

(** the geometry lfb_ctx and lo + 4384 <= SP0 give *)
Lemma geoB : forall m lo SP0 S1 FB FK SP, lfb_ctx m lo SP0 S1 FB FK SP -> lo + 4384 <= SP0 ->
  SP0 - 287 <= S1 /\ S1 <= SP0 - 256 /\ S1 mod 32 = 0 /\ lo + 4096 <= S1 /\ lo + 2440 <= SP /\ SP <= S1
  /\ (FK = 0 -> FB = SP /\ S1 - 1599 <= FB /\ FB + 1568 <= S1) /\ (FK <> 0 -> FB = FK /\ SP = S1)
  /\ FB mod 32 = 0 /\ 0 <= FB /\ shad FB + 196 <= lo /\ shad (S1 + 128) + 3 <= lo /\ rtb_shadow_dyn + 8 <= lo
  /\ (FK <> 0 -> FB + 1568 <= lo \/ SP0 <= FB) /\ 0 <= lo /\ SP0 <= 2 ^ 64.
Proof.
  intros m lo SP0 S1 FB FK SP C L.
  pose proof (lfb_ctx_dj _ _ _ _ _ _ _ C) as DJ.
  unfold lfb_ctx in C.
  destruct C as (H0 & H1 & H2 & HS1 & HFK & HF0 & HF1 & HST & HLO & HDYN & HSF & HSO & _).
  rewrite lfb_land32 in HS1.
  assert (ES : SP0 - 287 <= S1 <= SP0 - 256 /\ S1 mod 32 = 0).
  { rewrite HS1. pose proof (Z.mod_pos_bound (SP0 - 256) 32 ltac:(lia)). pose proof (Z.div_mod (SP0 - 256) 32 ltac:(lia)).
    split; [lia|]. rewrite Z.mul_comm, Z.mod_mul by lia. reflexivity. }
  destruct (Z.eq_dec FK 0) as [E|E].
  - destruct (HF0 E) as [HFB HSP]. rewrite lfb_land32 in HFB.
    assert (EF : S1 - 1599 <= FB <= S1 - 1568 /\ FB mod 32 = 0).
    { rewrite HFB. pose proof (Z.mod_pos_bound (S1 - 1568) 32 ltac:(lia)). pose proof (Z.div_mod (S1 - 1568) 32 ltac:(lia)).
      split; [lia|]. rewrite Z.mul_comm, Z.mod_mul by lia. reflexivity. }
    repeat match goal with |- _ /\ _ => split | |- _ -> _ => intro end; lia.
  - destruct (HF1 E) as (HFB & HSP & HM & HD).
    repeat match goal with |- _ /\ _ => split | |- _ -> _ => intro end; lia.
Qed.

(** a protected range (below lo; apart from the fake frame when that lies below lo) misses the plan part's writes *)
Lemma prot_dj : forall m lo SP0 S1 FB FK SP D SZ a n,
  lfb_ctx m lo SP0 S1 FB FK SP -> lo + 4384 <= SP0 -> fapB FK FB lo S1 D SZ ->
  In (a, n) (protB S1 FB D SZ) -> a + n <= lo ->
  disjoint_from (WRB S1 FB SP) a n.
Proof.
  intros m lo SP0 S1 FB FK SP D SZ a n C L FAP IN AL.
  pose proof (geoB m lo SP0 S1 FB FK SP C L) as G.
  destruct G as (GS1 & GS2 & GS3 & GS4 & GS5 & GS6 & GR & GF & GFM & GF0 & _ & _ & _ & GFA & _).
  unfold WRB. cbn [disjoint_from]. split; [left; lia|]. split; [|split; [left; lia| split; [left; lia| exact I]]].
  destruct (Z.eq_dec FK 0) as [E|E].
  - destruct (GR E) as (EFB & _ & _). left. lia.
  - destruct (GF E) as [EFB _]. destruct (GFA E) as [B|B].
    + pose proof (proj1 (FAP E B) (a, n) IN) as FA. cbn [fst snd] in FA. lia.
    + left. lia.
Qed.

(** each protected range lies below lo *)
Lemma prot_lo : forall m lo SP0 S1 FB FK SP D SZ,
  lfb_ctx m lo SP0 S1 FB FK SP -> (forall x, 0 <= x < SP0 -> shad x < lo) -> lo + 4384 <= SP0 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  forall r, In r (protB S1 FB D SZ) -> fst r + snd r <= lo.
Proof.
  intros m lo SP0 S1 FB FK SP D SZ C SH L HD HSZ HDL r IN.
  pose proof (geoB m lo SP0 S1 FB FK SP C L) as G.
  destruct G as (_ & _ & _ & GS4 & _ & _ & _ & _ & _ & _ & GSF & GSO & GDY & _ & GLO & _).
  unfold protB in IN. cbn [In] in IN.
  assert (SHL : forall x k, 0 <= x -> 0 <= k -> x + 8 * k < SP0 -> shad x + k < lo).
  { intros x k X0 K0 XK. rewrite <- pca_shad_add8. apply SH. lia. }
  destruct IN as [E | [E | [E | [E | [E | [E | [E | [E | [E | E]]]]]]]]]; try contradiction; subst r; cbn [fst snd].
  - lia.
  - unfold rtb_got_shadow, rtb_shadow_dyn in *. lia.
  - lia.
  - lia.
  - lia.
  - pose proof (SHL D (SZ / 8 + 1) ltac:(lia) ltac:(pose proof (Z.div_pos SZ 8); lia)
                  ltac:(pose proof (Z.mul_div_le SZ 8 ltac:(lia)); lia)). lia.
  - pose proof (SHL lfb_dtab 2 ltac:(unfold lfb_dtab; lia) ltac:(lia) ltac:(unfold lfb_dtab, rtb_shadow_dyn in *; lia)). lia.
  - pose proof (SHL lfb_itab 2 ltac:(unfold lfb_itab; lia) ltac:(lia) ltac:(unfold lfb_itab, rtb_shadow_dyn in *; lia)). lia.
  - pose proof (SHL UB_rt_settings_decode.rtb_strategy_table 2
                  ltac:(unfold UB_rt_settings_decode.rtb_strategy_table; lia) ltac:(lia)
                  ltac:(unfold UB_rt_settings_decode.rtb_strategy_table, rtb_shadow_dyn in *; lia)). lia.
Qed.

(** every protected range misses the writes *)
Lemma keep_dj : forall m lo SP0 S1 FB FK SP D SZ bs, keepB m lo SP0 S1 FB FK SP D SZ bs ->
  forall a n, In (a, n) (protB S1 FB D SZ) -> disjoint_from (WRB S1 FB SP) a n.
Proof.
  intros m lo SP0 S1 FB FK SP D SZ bs K a n IN.
  destruct K as (C & SH & L & _ & _ & _ & _ & _ & HD & HSZ & HDL & _ & FAP).
  apply (prot_dj m lo SP0 S1 FB FK SP D SZ a n C L FAP IN).
  exact (prot_lo m lo SP0 S1 FB FK SP D SZ C SH L HD HSZ HDL (a, n) IN).
Qed.

(** the kept facts, at any later state the writes reach *)
Lemma keep_now : forall m0 m lo SP0 S1 FB FK SP D SZ bs,
  keepB m0 lo SP0 S1 FB FK SP D SZ bs ->
  munch (WRB S1 FB SP) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
  lfb_ctx m lo SP0 S1 FB FK SP
  /\ acc psegs m lfb_dtab 20 /\ acc psegs m lfb_itab 20 /\ acc psegs m UB_rt_settings_decode.rtb_strategy_table 20
  /\ ro_cells psegs m D (map C1 bs) /\ acc psegs m D SZ.
Proof.
  intros m0 m lo SP0 S1 FB FK SP D SZ bs K MU WM MI.
  pose proof (keep_dj m0 lo SP0 S1 FB FK SP D SZ bs K) as DJ.
  destruct K as (C & SH & L & AD & AI & AS & DAT & LEN & HD & HSZ & HDL & AC & FAP).
  unfold protB in DJ. cbn [In] in DJ.
  pose proof (DJ _ _ (or_introl eq_refl)) as D1.
  pose proof (DJ _ _ (or_intror (or_introl eq_refl))) as D2.
  pose proof (DJ _ _ (or_intror (or_intror (or_introl eq_refl)))) as D3.
  pose proof (DJ _ _ (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as D5.
  pose proof (DJ _ _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))) as D6.
  pose proof (DJ _ _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))))) as D7.
  pose proof (DJ _ _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror
                (or_introl eq_refl))))))))) as D8.
  pose proof (DJ _ _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror
                (or_introl eq_refl)))))))))) as D9.
  assert (TB : forall T, T mod 8 = 0 -> 0 <= T -> disjoint_from (WRB S1 FB SP) (shad T) 3 -> acc psegs m0 T 20 ->
                 acc psegs m T 20).
  { intros T TM T0 DT A0. eapply acc_munch; [exact MU| | exact A0].
    intros i Hi. eapply dj_sub; [exact DT| | |lia].
    - apply pca_shad_mono. lia.
    - unfold shad in *. Z.div_mod_to_equations. lia. }
  split; [|split; [|split; [|split; [|split]]]].
  - unfold lfb_ctx in C |- *.
    destruct C as (H0 & H1 & H2 & HS1 & HFK & HF0 & HF1 & HST & HLO & HDYN & HSF & HSO & HAP & HSC & HZ & _).
    split; [exact H0|]. split; [exact H1|]. split; [exact H2|]. split; [exact HS1|]. split; [exact HFK|].
    split; [exact HF0|]. split; [exact HF1|]. split; [exact (pca_stk_wmono m0 m lo SP HST WM)|].
    split; [exact HLO|]. split; [exact HDYN|]. split; [exact HSF|]. split; [exact HSO|]. split; [exact HAP|].
    split; [|split; [eapply zshR_munch; [exact HZ| exact MU| exact D1]| exact MI]].
    unfold UB_rt_cur.rtb_shadow_cells in HSC |- *. destruct HSC as [SC1 SC2].
    split; [eapply ro_cells_transport; [exact SC1| exact MU| exact D2]
           | eapply ro_cells_transport; [exact SC2| exact MU| exact D3]].
  - apply TB; [unfold lfb_dtab; reflexivity| unfold lfb_dtab; lia| exact D7| exact AD].
  - apply TB; [unfold lfb_itab; reflexivity| unfold lfb_itab; lia| exact D8| exact AI].
  - apply TB; [unfold UB_rt_settings_decode.rtb_strategy_table; reflexivity
              | unfold UB_rt_settings_decode.rtb_strategy_table; lia| exact D9| exact AS].
  - eapply ro_cells_transport; [exact DAT| exact MU|]. rewrite cs_c1, LEN, Z2Nat.id by lia. exact D5.
  - eapply acc_munch; [exact MU| | exact AC].
    intros i Hi. eapply dj_sub; [exact D6| | |lia].
    + apply pca_shad_mono. lia.
    + unfold shad in *. Z.div_mod_to_equations. lia.
Qed.

(** the frame against the callees' frames and against the spill slots, on either arm *)
Lemma geoB_fr : forall m lo SP0 S1 FB FK SP, lfb_ctx m lo SP0 S1 FB FK SP -> lo + 4384 <= SP0 ->
  (FB + 1568 <= SP - 80 \/ SP <= FB) /\ (FB + 1568 <= S1 \/ S1 + 256 <= FB).
Proof.
  intros m lo SP0 S1 FB FK SP C L.
  pose proof (geoB m lo SP0 S1 FB FK SP C L) as G.
  destruct G as (GS1 & GS2 & GS3 & GS4 & GS5 & GS6 & GR & GF & GFM & GF0 & _ & _ & _ & GFA & _).
  destruct (Z.eq_dec FK 0) as [E|E].
  - destruct (GR E) as (EFB & G1 & G2). split; [right; lia| left; lia].
  - destruct (GF E) as [EFB ESP]. destruct (GFA E) as [B|B]; split; lia.
Qed.

Lemma rwc_bounds : forall m A cs, rw_cells psegs m A cs -> 0 <= A /\ A + Z.of_nat (cells_size cs) <= 2 ^ 64.
Proof. intros m A cs [_ (H0 & H1 & _)]. split; assumption. Qed.

(** k + 1 zero shadow granules from A: k of them from A + 8 *)
Lemma zshR_tail : forall m A k, zshR psegs m A (S k) -> zshR psegs m (A + 8) k.
Proof.
  intros m A k H. unfold zshR in *. change (repeat z8 (S k)) with ([z8] ++ repeat z8 k) in H.
  apply bytes_at_app in H. destruct H as [_ H]. cbn [length] in H.
  replace (A + 8) with (A + 8 * 1) by lia. rewrite pca_shad_add8. exact H.
Qed.

(** the plan's 54 granules among the frame's 196 shadow bytes (lfb_sh1) are zero *)
Lemma sh1_split : lfb_sh1 = firstn 134 lfb_sh1 ++ repeat z8 54 ++ skipn 188 lfb_sh1.
Proof. vm_compute. reflexivity. Qed.

Lemma plan_shB : forall m FB, rw_cells psegs m (shad FB) [CB 196 lfb_sh1] -> zshR psegs m (FB + 1072) 54.
Proof.
  intros m FB [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  rewrite sh1_split in B. apply bytes_at_app in B. destruct B as [_ B]. apply bytes_at_app in B.
  destruct B as [B _].
  assert (L : length (firstn 134 lfb_sh1) = 134%nat) by reflexivity. rewrite L in B.
  unfold zshR. replace (FB + 1072) with (FB + 8 * 134) by lia. rewrite pca_shad_add8. exact B.
Qed.

(** ** rt_settings_decode with the plan in a fake frame below lo: UB_rt_settings_decode's statement with
    [bv_unsigned sp <= S] widened to a disjunction, as UA_rt_plan_fakeA.rta_settings_decode_stmtF widens A's (the plan
    below lo, apart from the image and the shadow of user space); the rest word for word.  A NAMED hypothesis of the
    fake arm, as in A, until it is proved. *)
Definition rtb_settings_decode_stmtF : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> rtb_shadow_dyn + 8 <= lo ->
    a0 = wz C -> a1 = wz S ->
    0 < C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 -> 0 < S -> S mod 4 = 0 -> S + 28 <= 2 ^ 64 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 6) ->
    rw_cells psegs m S [CB 28 junk] ->
    0 < p -> p + 6 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    UB_rt_cur.rtb_shadow_cells m ->
    zshR psegs m C 2 -> acc psegs m p (Z.min n 6) -> acc psegs m S 28 ->
    acc psegs m UB_rt_settings_decode.rtb_strategy_table 20 ->
    bv_unsigned sp <= C ->
    (bv_unsigned sp <= S \/ (S + 28 <= lo /\ (S + 28 <= pcb_img_lo \/ pcb_img_hi <= S)
                              /\ (S + 28 <= shad 0 \/ (shad UTOP <= S /\ C + 16 <= UTOP /\ p + 6 <= UTOP)))) ->
    (bv_unsigned sp <= p \/ p + 6 <= lo) ->
    (C + 16 <= p \/ p + 6 <= C) -> (S + 28 <= p \/ p + 6 <= S) -> (C + 16 <= S \/ S + 28 <= C) ->
    shad C + 2 <= lo -> shad p + 2 <= lo -> shad S + 5 <= lo -> shad UB_rt_settings_decode.rtb_strategy_table + 4 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 80, bv_unsigned sp); (C, C + 16); (S, S + 28)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 6)); C8 (wz (n - Z.min n 6))]
                 /\ rw_cells psegs m' S
                      (U_rt_settings_decode.settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs)))))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_settings_decode_entry) fc None m (seg_rom psegs)).

(** the variant gives the frozen statement (its left disjunct) *)
Lemma sdB_stmtF_stmt : rtb_settings_decode_stmtF -> UB_rt_settings_decode.rtb_settings_decode_stmt.
Proof.
  intros SDF. unfold UB_rt_settings_decode.rtb_settings_decode_stmt. intros until junk. intros.
  eapply SDF; try eassumption. left. assumption.
Qed.

(** ** The cursor and the slots the deflate loop does not touch *)

(** the cursor at S1 + 136 and the bytes it points at *)
Definition curB (m : mem) (S1 P N : Z) (rest : list byte) : Prop :=
  rw_cells psegs m (S1 + 136) [C8 (wz P); C8 (wz N)] /\ ro_cells psegs m P (map C1 rest)
  /\ length rest = Z.to_nat N /\ 0 < P /\ 0 <= N.

(** ni, the inflate steps' slots and the take-out slot: untouched until the inflate loop *)
Definition itailB (m : mem) (S1 FB : Z) : Prop :=
  (exists xni : word, rw_cells psegs m (FB + 1112) [C4 xni])
  /\ (forall k, (0 <= k < 8)%nat -> slot_junk m (FB + 1312 + 24 * Z.of_nat k))
  /\ (exists xo : word, rw_cells psegs m (S1 + 128) [C8 xo]).

Lemma itailB_xport : forall W m m' S1 FB, itailB m S1 FB -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (FB + 1112) 4 -> (forall k, (0 <= k < 8)%nat -> disjoint_from W (FB + 1312 + 24 * Z.of_nat k) 20) ->
  disjoint_from W (S1 + 128) 8 -> itailB m' S1 FB.
Proof.
  intros W m m' S1 FB ((xni & H1) & H2 & (xo & H3)) MU WM D1 D2 D3.
  split; [|split].
  - exists xni. eapply rw_cells_transport; eauto.
  - intros k Hk. eapply sj_xport; [apply H2; exact Hk| exact MU| exact WM| apply D2; exact Hk].
  - exists xo. eapply rw_cells_transport; eauto.
Qed.
