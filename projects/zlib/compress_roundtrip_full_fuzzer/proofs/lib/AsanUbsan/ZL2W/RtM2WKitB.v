(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2WKitB — NEW (          ,           ;           s2): the image-generic cell / shadow / interval kit of
      the three RT-both harness ports (RtM2WholeB,       's RtM2MemB,        's RtM2FileB), so that none of them waits
      on another.  Lines 1. Cells .. before Section WholeA of RtM2WholeA (live), carried to the both image under the SAME
      names (the wa and ws lemmas), plus the B strip helpers (wb_rwc_cons, wb_loc_size, wb_loc_cells: RtM3DefsPB's m3b_loc at
      S1 + 24 in place of RtM3DefsA's m3a_top_end).  m3a_sh_in / m3a_sh_cells are local notations for
      UB_rt_entry_plan's lfb_sh1 (the same 196 bytes in v6;           G10). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2KitB
  AsanUbsan.ZL2W.RtM2KitB2 AsanUbsan.ZL2W.RtM2KitB3 AsanUbsan.ZL2W.UB_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_entry_plan AsanUbsan.ZL2W.UB_run_end AsanUbsan.ZL2W.UB_rt_piece
  AsanUbsan.ZL2W.UB_rt_settings_decode AsanUbsan.ZL2W.UB_rt_entry_plan Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB AsanUbsan.ZL2W.RtM2FsB
  AsanUbsan.ZL2W.RtM3DefsPB AsanUbsan.ZL2W.RtM3DefsB AsanUbsan.ZL2W.RtM2PcbB AsanUbsan.ZL2W.UB_rt_plan_chainB0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain Core.ZL2W.U_cells_conv.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
(* B port (          ): the frame's shadow at the dispatch is UB_rt_entry_plan's lfb_sh1 (A: RtM3DefsA m3a_sh_in) *)
Local Notation m3a_sh_in := lfb_sh1.
Local Notation m3a_sh_cells := (map C1 lfb_sh1).

(** ** 1. Cells *)

Lemma wa_sh_split : forall (m : mem) A (l : list byte), (44 <= length l)%nat ->
  rw_cells psegs m A (map C1 l) ->
  rw_cells psegs m A (map C1 (firstn 4 l)) /\ rw_cells psegs m (A + 4) [CB 40 (firstn 40 (skipn 4 l))]
  /\ rw_cells psegs m (A + 44) (map C1 (skipn 44 l)).
Proof.
  intros m A l HL H.
  rewrite <- (firstn_skipn 4 l) in H. rewrite map_app in H. apply rwc_app in H. destruct H as [H1 H].
  rewrite pcb_c1_size, length_firstn in H. replace (Init.Nat.min 4 (length l)) with 4%nat in H by lia.
  rewrite <- (firstn_skipn 40 (skipn 4 l)) in H. rewrite map_app in H. apply rwc_app in H. destruct H as [H2 H3].
  rewrite pcb_c1_size, length_firstn, length_skipn in H3.
  replace (Init.Nat.min 40 (length l - 4)) with 40%nat in H3 by lia. rewrite skipn_skipn in H3.
  replace (40 + 4)%nat with 44%nat in H3 by lia.
  split; [exact H1|]. split.
  - apply pcb_c1_to_cb in H2. rewrite length_firstn, length_skipn in H2.
    replace (Init.Nat.min 40 (length l - 4)) with 40%nat in H2 by lia. eapply rwc_eq; [exact H2| reflexivity].
  - eapply rwc_eq; [exact H3| lia].
Qed.

Lemma wa_sh_join : forall (m : mem) A (l1 l2 l3 : list byte), length l1 = 4%nat -> length l2 = 40%nat ->
  rw_cells psegs m A (map C1 l1) -> rw_cells psegs m (A + 4) (map C1 l2) -> rw_cells psegs m (A + 44) (map C1 l3) ->
  rw_cells psegs m A (map C1 (l1 ++ l2 ++ l3)).
Proof.
  intros m A l1 l2 l3 L1 L2 H1 H2 H3. rewrite !map_app.
  eapply rwc_join; [exact H1| | rewrite pcb_c1_size, L1; reflexivity].
  eapply rwc_join; [exact H2| | rewrite pcb_c1_size, L2; reflexivity].
  eapply rwc_eq; [exact H3| lia].
Qed.

Lemma wa_sh_in_len : length m3a_sh_in = 196%nat. Proof. reflexivity. Qed.

(** ri_preA's shadow (d4): the first 195 bytes, and the last one apart *)
Lemma wa_run_split : forall (m : mem) A, rw_cells psegs m A m3b_sh_run ->
  rw_cells psegs m A (firstn 195 m3b_sh_run) /\ rw_cells psegs m (A + 195) (skipn 195 m3b_sh_run).
Proof.
  intros m A H. rewrite <- (firstn_skipn 195 m3b_sh_run) in H. apply rwc_app in H. destruct H as [H1 H2].
  split; [exact H1|]. eapply rwc_eq; [exact H2|].
  assert (E : Z.of_nat (cells_size (firstn 195 m3b_sh_run)) = 195) by (vm_compute; reflexivity). lia.
Qed.

(** B port (          ): the spill strip at S1 + 24 is RtM3DefsPB's m3b_loc (A: RtM3DefsA's m3a_top_end at S1);
    its cells one by one, and its size *)
Lemma wb_rwc_cons : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) ->
  rw_cells psegs m A [c] /\ rw_cells psegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply rwc_app in H. destruct H as [H1 H2].
  split; [exact H1|]. eapply rwc_eq; [exact H2| cbn [cells_size]; lia].
Qed.

Lemma wb_loc_size : forall FB FK P N j96, Z.of_nat (cells_size (m3b_loc FB FK P N j96)) = 128.
Proof. intros. unfold m3b_loc. cbn [cells_size csize]. reflexivity. Qed.

(** v6 (         , G10): RtM3DefsPB's v6 m3b_loc (                   /           lfb_loc v6 slots, FK at S1 + 56) *)
Lemma wb_loc_cells : forall (m : mem) S1 FB FK P N j96,
  rw_cells psegs m (S1 + 24) (m3b_loc FB FK P N j96) ->
  rw_cells psegs m (S1 + 24) [C8 (wz (FB + 688))]
  /\ rw_cells psegs m (S1 + 32) [C8 (wz (FB + 528))] /\ rw_cells psegs m (S1 + 40) [C8 (wz (FB + 480))]
  /\ rw_cells psegs m (S1 + 48) [C8 (wz (FB + 416))] /\ rw_cells psegs m (S1 + 56) [C8 (wz FK)]
  /\ rw_cells psegs m (S1 + 64) [C8 (wz (-1 - (FB + 1120)))] /\ rw_cells psegs m (S1 + 72) [C8 (wz (FB + 1120))]
  /\ rw_cells psegs m (S1 + 80) [C8 (wz (FB + 32))] /\ rw_cells psegs m (S1 + 88) [C8 (wz (FB + 1072))]
  /\ rw_cells psegs m (S1 + 96) [CB 24 j96] /\ rw_cells psegs m (S1 + 120) [C8 (wz FB)]
  /\ rw_cells psegs m (S1 + 128) [C8 (wz P)] /\ rw_cells psegs m (S1 + 136) [C8 (wz (P + N))]
  /\ rw_cells psegs m (S1 + 144) [C8 (wz 0)].
Proof.
  intros m S1 FB FK P N j96 H. unfold m3b_loc in H.
  apply wb_rwc_cons in H as [H1 H]. apply wb_rwc_cons in H as [H2 H]. apply wb_rwc_cons in H as [H3 H].
  apply wb_rwc_cons in H as [H4 H]. apply wb_rwc_cons in H as [H5 H]. apply wb_rwc_cons in H as [H6 H].
  apply wb_rwc_cons in H as [H7 H]. apply wb_rwc_cons in H as [H8 H]. apply wb_rwc_cons in H as [H9 H].
  apply wb_rwc_cons in H as [H10 H]. apply wb_rwc_cons in H as [H11 H]. apply wb_rwc_cons in H as [H12 H].
  apply wb_rwc_cons in H as [H13 H14]. cbn [csize] in *.
  do 13 (split; [eapply rwc_eq; [eassumption| lia]|]). eapply rwc_eq; [eassumption| lia].
Qed.

(** the plan's cells across a write apart from them *)
Lemma wa_plan_xport : forall (m m' : mem) A B F pl, munch [(A, B)] m m' -> wmono psegs m m' ->
  (B <= F \/ F + 432 <= A) -> plan_cellsA m F pl -> plan_cellsA m' F pl.
Proof.
  intros m m' A B F pl MU WM HD (P1 & P2 & P3 & P4 & P5).
  split; [|split; [|split; [|split]]].
  - eapply rw_cells_transport; [exact P1| exact MU| exact WM|].
    cbn [U_rt_settings_decode.settings_cells cells_size csize]. cbn [disjoint_from]. split; [lia| exact I].
  - eapply rw_cells_transport; [exact P2| exact MU| exact WM|]. cbn [cells_size csize disjoint_from]. split; [lia| exact I].
  - eapply rw_cells_transport; [exact P3| exact MU| exact WM|]. cbn [cells_size csize disjoint_from]. split; [lia| exact I].
  - intros k Hk. eapply rw_cells_transport; [exact (P4 k Hk)| exact MU| exact WM|].
    unfold U_rt_plan_chain.step_cells. cbn [cells_size csize disjoint_from]. split; [lia| exact I].
  - intros k Hk. eapply rw_cells_transport; [exact (P5 k Hk)| exact MU| exact WM|].
    unfold U_rt_plan_chain.step_cells. cbn [cells_size csize disjoint_from]. split; [lia| exact I].
Qed.

(** an 8-aligned frame's granules: a byte outside the frame has its shadow outside the frame's shadow *)
Lemma wa_sh_out : forall FR x, FR mod 8 = 0 -> (x < FR \/ FR + 1568 <= x) ->
  shad x + 1 <= shad FR \/ shad FR + 196 <= shad x.
Proof. intros FR x H1 H2. unfold shad. Z.div_mod_to_equations. lia. Qed.

(** the one-shot branch's cell and interval kit *)
Lemma ws_out_iv : forall (X : list (Z * Z)) l h x, Forall (fun iv => l <= fst iv /\ snd iv <= h) X ->
  x < l \/ h <= x -> outside X x.
Proof.
  induction X as [|[a b] X IH]; intros l h x HF Hx; cbn [outside]; [exact I|].
  inversion HF as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [lia| exact (IH l h x H2 Hx)].
Qed.

Lemma ws_dj : forall (X : list (Z * Z)) l h a n, Forall (fun iv => l <= fst iv /\ snd iv <= h) X ->
  a + n <= l \/ h <= a -> disjoint_from X a n.
Proof.
  induction X as [|[u v] X IH]; intros l h a n HF H; cbn [disjoint_from]; [exact I|].
  inversion HF as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [lia| exact (IH l h a n H2 H)].
Qed.

Lemma ws_dj_app : forall (X Y : list (Z * Z)) a n, disjoint_from X a n -> disjoint_from Y a n ->
  disjoint_from (X ++ Y) a n.
Proof.
  induction X as [|[u v] X IH]; intros Y a n H1 H2; cbn [app disjoint_from] in *; [exact H2|].
  destruct H1 as [H1a H1b]. split; [exact H1a| exact (IH Y a n H1b H2)].
Qed.

Lemma ws_rwc_rw : forall (m : mem) A cs, rw_cells psegs m A cs ->
  forall a, A <= a < A + Z.of_nat (cells_size cs) -> wview psegs m (wa a) <> None /\ exists b, mrd psegs m (wa a) = Some b.
Proof.
  intros m A cs [[Hwf (Ha & Hl & Hb)] (Ha' & Hl' & Hw)] a Hrange.
  rewrite cells_bytes_length in Hl, Hb by exact Hwf.
  split.
  - replace a with (A + (a - A)) by lia. apply Hw. lia.
  - specialize (Hb (Z.to_nat (a - A)) ltac:(lia)).
    replace (A + Z.of_nat (Z.to_nat (a - A))) with a in Hb by lia.
    destruct (nth_error (cells_bytes cs) (Z.to_nat (a - A))) as [b|] eqn:E.
    + exists b. exact Hb.
    + exfalso. apply nth_error_None in E. rewrite cells_bytes_length in E by exact Hwf. lia.
Qed.

Lemma ws_rwc_w8 : forall (m : mem) A n bs k, rw_cells psegs m A [CB n bs] -> (k + 8 <= n)%nat ->
  exists w : word, rw_cells psegs m (A + Z.of_nat k) [C8 w].
Proof.
  intros m A n bs k H Hk. pose proof (rwc_cut m A n bs k 8 H Hk) as E.
  eexists. exact (U_cells_conv.cc_cb8 psegs m _ [] [] _ E).
Qed.

Lemma ws_lfs : forall k n, (k + n <= 196)%nat -> length (firstn n (skipn k m3a_sh_in)) = n.
Proof. intros k n H. rewrite length_firstn, length_skipn, wa_sh_in_len. lia. Qed.

(** a piece of the frame's 196 shadow bytes as m3a_sh_in has them *)
Lemma ws_sh_cut : forall (m : mem) A k n, rw_cells psegs m A m3a_sh_cells -> (k + n <= 196)%nat ->
  rw_cells psegs m (A + Z.of_nat k) [CB n (firstn n (skipn k m3a_sh_in))].
Proof.
  intros m A k n H Hkn. unfold m3a_sh_cells in H. apply pcb_c1_to_cb in H. rewrite wa_sh_in_len in H.
  exact (rwc_cut m A 196 m3a_sh_in k n H Hkn).
Qed.

Lemma ws_c1_join : forall (m : mem) A B l1 l2, rw_cells psegs m A (map C1 l1) -> B = A + Z.of_nat (length l1) ->
  rw_cells psegs m B (map C1 l2) -> rw_cells psegs m A (map C1 (l1 ++ l2)).
Proof.
  intros m A B l1 l2 H1 E H2. rewrite map_app. eapply rwc_join; [exact H1| exact H2| rewrite pcb_c1_size; exact E].
Qed.

Lemma ws_cb_c1 : forall (m : mem) A n bs, rw_cells psegs m A [CB n bs] -> rw_cells psegs m A (map C1 bs).
Proof. intros m A n bs H. exact (proj2 (pcb_cb_to_c1 _ _ _ _ _ H)). Qed.

(** ri_preA's 195 shadow bytes after the one-shot pass: m3a_sh_in with the run's 40 cleared and destLen's, dlen's
    and slen's bytes (52, 56, 60) poisoned again *)
Lemma ws_run_eq : firstn 195 m3b_sh_run =
  map C1 (firstn 4 (skipn 0 m3a_sh_in) ++ repeat (Z_to_bv 8 0) 40 ++ firstn 8 (skipn 44 m3a_sh_in)
          ++ [nth 52 m3a_sh_in z8] ++ firstn 3 (skipn 53 m3a_sh_in) ++ [nth 56 m3a_sh_in z8]
          ++ firstn 3 (skipn 57 m3a_sh_in) ++ [nth 60 m3a_sh_in z8] ++ firstn 134 (skipn 61 m3a_sh_in)).
Proof. vm_compute. reflexivity. Qed.

Lemma ws_run_last : skipn 195 m3b_sh_run = map C1 (firstn 1 (skipn 195 m3a_sh_in)).
Proof. vm_compute. reflexivity. Qed.

Lemma ws_cons : forall (m : mem) A B c cs, rw_cells psegs m A [c] -> B = A + Z.of_nat (csize c) ->
  rw_cells psegs m B cs -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A B c cs H1 E H2. change (c :: cs) with ([c] ++ cs).
  eapply rwc_join; [exact H1| exact H2| cbn [cells_size]; lia].
Qed.

Lemma ws_b248 : forall k, (k = 52 \/ k = 56 \/ k = 60)%nat -> Z_to_bv 8 (-8) = nth k m3a_sh_in z8.
Proof. intros k [->|[->| ->]]; apply bv_eq; vm_compute; reflexivity. Qed.

Lemma ws_z8_self : forall b : byte, Z_to_bv 8 (bv_unsigned b) = b.
Proof. intros b. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma ws_zbytes_map : forall l : list byte, zbytes (map (fun b => bv_unsigned b) l) = l.
Proof. intros l. unfold zbytes. rewrite map_map. erewrite map_ext; [apply map_id| intros b; apply ws_z8_self]. Qed.

Lemma ws_cells_bytes_c1 : forall l : list byte, cells_bytes (map C1 l) = l.
Proof. induction l as [|b l IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma ws_bytes_of_roc : forall (m : mem) A (l : list byte), ro_cells psegs m A (map C1 l) -> bytes_at psegs m A l.
Proof. intros m A l [_ H]. rewrite ws_cells_bytes_c1 in H. exact H. Qed.

Lemma ws_bytes_rng : forall l : list byte, Forall (fun x => 0 <= x < 256) (map (fun b => bv_unsigned b) l).
Proof.
  intros l. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as H. unfold bv_modulus in H. change (2 ^ Z.of_N 8) with 256 in H. exact H.
Qed.

Lemma ws_nb2z : forall n, 0 <= n -> n + Z.b2z (n =? 0) = (if n =? 0 then 1 else n).
Proof. intros n Hn. destruct (Z.eqb_spec n 0) as [->|NE]; cbn; lia. Qed.

Lemma ws_dj_sub : forall (X : list (Z * Z)) A n A' n', disjoint_from X A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  disjoint_from X A' n'.
Proof.
  induction X as [|[l h] X IH]; intros A n A' n' D H1 H2 H3; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| exact (IH A n A' n' D2 H1 H2 H3)].
Qed.

Lemma ws_ao_ro : forall W (K : Z -> Prop) (m m' : mem) B cs, agree_outK W K m m' -> ro_cells psegs m B cs ->
  (forall x, B <= x < B + Z.of_nat (cells_size cs) -> K x) ->
  disjoint_from W B (Z.of_nat (cells_size cs)) -> ro_cells psegs m' B cs.
Proof.
  intros W K m m' B cs AO H HK D. apply (pcb_ro_agree m m' B cs); [| exact H].
  intros i Hi. destruct H as [Hwf (Ha & Hl & _)]. pose proof (cells_bytes_length cs Hwf) as L.
  apply AO; rewrite wa_unsigned by lia; [apply HK; lia| eapply disjoint_outside; [exact D| lia]].
Qed.

(** a zero shadow byte written as a one-byte block *)
Lemma ws_zsh1 : forall (m : mem) A, rw_cells psegs m (shad A) [CB 1 [Z_to_bv 8 0]] -> zshR psegs m A 1.
Proof. intros m A [[_ H] _]. unfold zshR. cbn [cells_bytes cbytes app] in H. exact H. Qed.

(** ** 2. The pass *)

