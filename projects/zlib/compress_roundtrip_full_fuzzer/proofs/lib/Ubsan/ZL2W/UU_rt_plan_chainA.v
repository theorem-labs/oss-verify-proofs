(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UU_rt_plan_chain — the plan part of LLVMFuzzerTestOneInput on the UBSan 1.3.1 image (zlib-98kb's
      Tgt_compress_roundtrip_full_fuzzer_ubsan), the UBSan twin of           's U_rt_plan_chain (       ,
                ,           s5).  Chained from the G-W segments of UU_rt_entry_plan and the callee walks of
      rt_settings_decode (UU_rt_settings_decode: its statement is a NAMED hypothesis [SD] here while its walk is open),
      rt_u8 / rt_take (UU_rt_cur) and rt_piece (UU_rt_piece).

             (          ,              group A2): PORTED to the v6 harness frame (UU_rt_entry_plan v6,        ):
    every frame offset moved, nothing else (the map is in the next item).

    Where the UBSan image differs from the plain one:
    - the frame is 1008 bytes (v6; was 896), laid out as the plain v6 frame plus rt_take's out cell at sp+0: the
      rt_plan at sp+8 (settings 8, file_mode 36, finish_last 40, nd 44, ni 48, d[8] at 56, i[8] at 248), the cursor at
      440, uncompress2's lengths, the file mode's struct stat and the rt_run at 456 .. 912, and twelve saved registers
      at 912 .. 1008;
    - the six settings bytes, the mode / nd / ni / flush bytes are read by CALLS to rt_u8 (the plain image inlines
      them), so the segments of the same names cut at those calls: 2b (to the mode byte's rt_u8), 2a (the mode byte
      stored, to the nd byte's rt_u8), 2z (nd stored, to the first rt_piece);
    - UBSan's trap arms are excluded by the callee statements' premises (non-NULL, 8-aligned cursor; non-NULL input
      pointer, which the entry gives: NULL data becomes the empty static lf_empty). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_piece Core.ZL2W.U_rt_settings_decode Core.ZL2W.U_rt_entry_plan Core.ZL2W.UU_rt_cur
  Core.ZL2W.UU_rt_piece Ubsan.ZL2W.UU_rt_settings_decode Ubsan.ZL2W.UU_rt_entry_plan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_cells_conv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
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

(** the frame the entry carves (UBSan v6: 1008 bytes), cut into the plan's slots *)
Lemma frame_split : forall m SP jk1 p n jk2 sv,
  rw_cells psegs m SP ([CB 440 jk1; C8 p; C8 n; CB 456 jk2] ++ sv) ->
  (exists xo : word, rw_cells psegs m SP [C8 xo])
  /\ (exists j0, rw_cells psegs m (SP + 8) [CB 28 j0])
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
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
  - destruct (rwc_w8 m SP 440 jk1 0 HB ltac:(lia)) as [x H0]. exists x. eapply rwc_eq; [exact H0| lia].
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

(**          (speed, proof change only): the cursor-length facts [length l = Z.to_nat (...)] carry Z.to_nat /
    Z.min, and each one doubles lia's cases.  [liaf] drops the length facts about lists the goal does not mention,
    then calls lia; [sfp] (footprint inclusion, never about lengths) drops every Z.min / Z.to_nat fact.  They are
    closing tactics: no other goal sees the clear. *)
Ltac clr_len := repeat match goal with
  | Hc : context [Z.min] |- _ => clear Hc
  | Hc : context [Z.to_nat] |- _ => clear Hc
  end.
Ltac clr_lenx := repeat match goal with
  | Hc : length ?l = _ |- _ => lazymatch goal with |- context [l] => fail | _ => clear Hc end
  end.
Ltac liaf := clr_lenx; lia.
Ltac dj := cbn [disjoint_from]; repeat split; liaf.
Ltac sfp := let x := fresh "x" in let H := fresh "H" in
  intros x H; cbn [outside] in *; repeat split; try exact I; clr_len; lia.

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
Proof. intros bs. unfold piece_val. pose proof (Z.mod_pos_bound (Z.shiftr (u16_of (tl bs)) (match bs with b :: _ => bv_unsigned b | [] => 0 end mod 17)) 65536). liaf. Qed.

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
  split; [exact H1|]. split; [liaf|]. split; [eapply roc_eq; [exact H2| liaf]| liaf].
Qed.

(** the cursor at [SP + 440] (UBSan) and the bytes it points at, below the stack floor; never NULL *)
Definition cur_okU (m : mem) (SP lo P N : Z) (rest : list byte) : Prop :=
  rw_cells psegs m (SP + 440) [C8 (wz P); C8 (wz N)] /\ ro_cells psegs m P (map C1 rest)
  /\ length rest = Z.to_nat N /\ 0 < P /\ 0 <= N /\ P + N + 8 <= lo.

(** the frame's slots the deflate loop does not touch (UBSan): rt_take's out cell, ni, the inflate steps, the
    lengths and the run record, the saved registers *)
Definition itailU (m : mem) (SP : Z) (sv : list cell) : Prop :=
  (exists xo : word, rw_cells psegs m SP [C8 xo])
  /\ (exists xni : word, rw_cells psegs m (SP + 48) [C4 xni])
  /\ (forall k, (0 <= k < 8)%nat -> slot_junk m (SP + 248 + 24 * Z.of_nat k))
  /\ (exists jk : list byte, rw_cells psegs m (SP + 456) [CB 456 jk])
  /\ rw_cells psegs m (SP + 912) sv.

Lemma itailU_xport : forall W m m' SP sv, itailU m SP sv -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W SP 8 -> disjoint_from W (SP + 48) 4 ->
  (forall k, (0 <= k < 8)%nat -> disjoint_from W (SP + 248 + 24 * Z.of_nat k) 20) ->
  disjoint_from W (SP + 456) (456 + Z.of_nat (cells_size sv)) ->
  itailU m' SP sv.
Proof.
  intros W m m' SP sv ((xo & H0) & (xni & H1) & H2 & (jk & H3) & H4) MU WM D0 D1 D2 D3.
  split; [|split; [|split; [|split]]].
  - exists xo. eapply rw_cells_transport; eauto.
  - exists xni. eapply rw_cells_transport; eauto.
  - intros k Hk. eapply sj_xport; [apply H2; exact Hk| exact MU| exact WM| apply D2; exact Hk].
  - exists jk. eapply rw_cells_transport; eauto. cbn [cells_size csize]. clear -D3.
    induction W as [|[l h] W IH]; cbn in *; [exact I|]. destruct D3 as [D3a D3b]. split; [liaf| exact (IH D3b)].
  - eapply rw_cells_transport; eauto. clear -D3.
    induction W as [|[l h] W IH]; cbn in *; [exact I|]. destruct D3 as [D3a D3b]. split; [liaf| exact (IH D3b)].
Qed.

(** The deflate loop's head (UBSan), at the call of step [K]'s first rt_piece: the registers as segments 2z / 4lz
    leave them (s0 = 8 - K steps left, s1 = &d[K].flush, s2 .. s6 the loop's constants and UBSan's check operands),
    the cursor, the settings and the mode / nd cells from [c]'s prefix, steps [0, K) written and equal to the first [K]
    of [steps_of 8 dflush_of c3], the rest still to read from the cursor. *)
Definition dinvU (gp tp s7 s8 s9 s10 s11 fp : word) (Fr : bvmap 5 word) (fc : bv 32) (lo : Z) (m0 : mem)
    (c : list Z) (sv : list cell) (CD CE : Z) (K : nat) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte)
         (st : rt_settings) (mb bd : Z) (c3 : list Z) (done : list rt_step),
    ms = MS (mkR (wz lfu_ret_d1) fp gp tp t0 t1 t2 (wz (8 - Z.of_nat K)) (wz (bv_unsigned fp + 72 + 24 * Z.of_nat K))
                 (wz (bv_unsigned fp + 440)) (wz 65536) a2 a3 a4 a5 a6 a7
                 (wz 205) (wz lf_dtab) (wz (bv_unsigned fp + 56)) (wz (- (bv_unsigned fp + 56) - 1))
                 (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
            Fr (wz rtu_piece_entry) fc None m (seg_rom psegs)
    /\ (K <= 7)%nat /\ 0 <= lo /\ lo + 48 <= bv_unsigned fp /\ bv_unsigned fp + 1008 <= 2 ^ 64
    /\ bv_unsigned fp mod 8 = 0
    /\ cur_okU m (bv_unsigned fp) lo P N rest /\ CD <= P /\ P + N = CE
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
    /\ itailU m (bv_unsigned fp) sv
    /\ stk psegs m lo (bv_unsigned fp)
    /\ munch [(bv_unsigned fp - 48, bv_unsigned fp + 1008)] m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

Lemma roc_nil : forall m A, 0 <= A <= 2 ^ 64 -> ro_cells psegs m A [].
Proof. intros m A H. split; [exact I|]. split; [liaf|]. split; [cbn; liaf|]. intros i Hi. cbn in Hi. liaf. Qed.

(** the loop head at step 0, from what segment 2z leaves *)
Lemma dinv0U_intro : forall (gp tp s7 s8 s9 s10 s11 fp : word) Fr fc lo m0 c sv CD CE
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m P N rest st mb bd c3,
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 <= 2 ^ 64 -> bv_unsigned fp mod 8 = 0 ->
  cur_okU m (bv_unsigned fp) lo P N rest -> CD <= P -> P + N = CE ->
  pfx c st mb bd c3 -> c3 = map (fun b => bv_unsigned b) rest ->
  rw_cells psegs m (bv_unsigned fp + 8) (settings_cells st) ->
  rw_cells psegs m (bv_unsigned fp + 36) [C4 (wz (lf_fm mb)); C4 (wz (lf_fl mb)); C4 (wz (lf_n8 bd))] ->
  (forall k, (0 <= k < 8)%nat -> slot_junk m (bv_unsigned fp + 56 + 24 * Z.of_nat k)) ->
  itailU m (bv_unsigned fp) sv -> stk psegs m lo (bv_unsigned fp) ->
  munch [(bv_unsigned fp - 48, bv_unsigned fp + 1008)] m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
  dinvU gp tp s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE 0
    (MS (mkR (wz lfu_ret_d1) fp gp tp t0 t1 t2 (wz 8) (wz (bv_unsigned fp + 72)) (wz (bv_unsigned fp + 440))
             (wz 65536) a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_dtab) (wz (bv_unsigned fp + 56))
             (wz (- (bv_unsigned fp + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz rtu_piece_entry) fc None m (seg_rom psegs)).
Proof.
  intros until c3. intros L0 L1 L2 AL CUR CDP CEP PF EC3 SET PL FD IT ST MU WM MI.
  unfold dinvU. exists t0, t1, t2, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m, P, N, rest, st, mb, bd, c3, [].
  split; [cbn [Z.of_nat]; rewrite Z.sub_0_r, Z.mul_0_r, Z.add_0_r; reflexivity|].
  split; [liaf|]. split; [exact L0|]. split; [exact L1|]. split; [exact L2|]. split; [exact AL|].
  split; [exact CUR|]. split; [exact CDP|]. split; [exact CEP|]. split; [exact PF|].
  split; [subst c3; cbn [app Nat.sub]; unfold RT_STEPS; destruct (steps_of 8 dflush_of _); reflexivity|].
  split; [reflexivity|]. split; [exact SET|]. split; [exact PL|].
  split; [intros k Hk; liaf|]. split; [intros k Hk; apply FD; liaf|].
  split; [exact IT|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

Ltac djc := cbn [cells_size csize lfu_saved settings_cells app]; dj.

(** the cursor bounds [CD <= P] / [P + N = CE] through the [set] cursor names *)
Ltac lia_sets := first [liaf| (repeat match goal with X := _ : Z |- _ => unfold X in *; clear X end; liaf)].

Section ChainU.
(** rt_settings_decode on this image (UU_rt_settings_decode): its walk is open, so its statement is a NAMED
    hypothesis of the chain, never a premise of a top *)
Hypothesis SD : rtu_settings_decode_stmt.

(** ** 4U. The prefix: entry, rt_settings_decode, the mode and nd bytes (two rt_u8 calls), to the deflate loop's head *)

Theorem pc_prefixU : forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (Fr : bvmap 5 word) (fc : bv 32) (m : mem) (lo D SZ : Z) (bs : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp - 1008 -> bv_unsigned sp mod 8 = 0 ->
    0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
    ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ ->
    mem_inv psegs m ->
    evt psegs (dinvU gp tp s7 s8 s9 s10 s11 (wz (bv_unsigned sp - 1008)) Fr fc lo m
                 (map (fun b => bv_unsigned b) bs) (lfu_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) D (D + SZ) 0)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Fr (wz rtu_entry_entry) fc None m (seg_rom psegs)).
Proof.
  intros until bs. intros ST LO SPA HD HSZ HDL DAT LEN MI.
  pose proof ST as (LO0 & SPH & _).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  set (fp := wz (bv_unsigned sp - 1008)).
  assert (HFP : bv_unsigned fp = bv_unsigned sp - 1008) by (apply unsigned_lit; liaf).
  pose proof lfu_s1_proof as S1. unfold lfu_s1_stmt in S1.
  eapply evt_cut; [eapply S1; [exact ST| liaf| liaf| liaf| exact MI]|].
  intros ms1 (jk1 & jk2 & a2' & m1 & -> & FR & ST1 & MU1 & WM1 & MI1).
  unfold lf_p0, lf_n0 in FR. rewrite (proj2 (Z.eqb_neq D 0)) in FR by liaf.
  change (if false then lf_empty else D) with D in FR. change (if false then 0 else SZ) with SZ in FR.
  apply frame_split in FR.
  destruct FR as ((xo & FO) & (j0 & FS) & (x0 & x1 & x2 & FM) & (xni & FNI) & FD & FI & FC & (jk & FJ) & FSV).
  set (SP := bv_unsigned sp - 1008) in *.
  assert (SPA8 : SP mod 8 = 0) by liaf.
  assert (DAT1 : ro_cells psegs m1 D (map C1 bs)).
  { eapply ro_cells_transport; [exact DAT| exact MU1|]. rewrite cs_c1. dj. }
  destruct (cur_cut m1 D SZ bs 6 DAT1 LEN HSZ) as (DAT6 & L6 & DATR & LR).
  change (Z.of_nat 6) with 6 in L6, DATR, LR.
  (* rt_settings_decode(&cur, &plan) *)
  pose proof SD as SDH. unfold rtu_settings_decode_stmt in SDH.
  eapply evt_cut.
  { apply (SDH (wz lfu_ret_sd) fp gp tp t0 t1 t2 s0 s1 (wz (SP + 440)) (wz (SP + 8)) a2' a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m1 lo (SP + 440) (SP + 8) D SZ (firstn 6 bs) j0);
      first [reflexivity| assumption|
             (rewrite ?HFP; first [assumption| liaf])]. }
  intros ms2 (t0' & t1' & t2' & a0' & a1' & a2'' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 &
              -> & MU2 & WM2 & MI2 & ST2 & CUR2 & SET2).
  rewrite ?HFP in MU2, ST2.
  destruct (sd_cut bs) as [SDF0 _]. rewrite SDF0 in SET2.
  rewrite ret_pc_even by (unfold lfu_ret_sd; first [reflexivity| liaf]).
  set (P1 := D + Z.min SZ 6) in *. set (N1 := SZ - Z.min SZ 6) in *.
  assert (DATR2 : ro_cells psegs m2 P1 (map C1 (skipn 6 bs))).
  { eapply ro_cells_transport; [exact DATR| exact MU2|]. rewrite cs_c1. dj. }
  (* segment 2b: on to rt_u8 (the mode byte) *)
  pose proof lfu_s2b_proof as S2b. unfold lfu_s2b_stmt in S2b.
  eapply evt_cut; [apply S2b|]. intros ms3 E3. cbv beta in E3. subst ms3.
  (* rt_u8: the mode byte *)
  destruct (cur_cut m2 P1 N1 (skipn 6 bs) 1 DATR2 LR ltac:(liaf)) as (DB1 & LB1 & DR1 & LR1).
  change (Z.of_nat 1) with 1 in LB1, DR1, LR1.
  pose proof rtu_u8_proof as U8. unfold rtu_u8_stmt in U8.
  eapply evt_cut.
  { apply (U8 (wz lfu_ret_u1) fp gp tp t0' t1' t2' s0 s1 (wz (bv_unsigned fp + 440)) a1' a2'' a3' a4' a5' a6' a7'
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' Fr fc m2 (bv_unsigned fp + 440) P1 N1
             (firstn 1 (skipn 6 bs)));
      first [reflexivity| assumption|
             (rewrite ?HFP; first [assumption| liaf| (intros; liaf)])]. }
  intros ms4 (a1u & a2u & a3u & m4 & -> & MU4 & WM4 & MI4 & CUR4).
  rewrite ?HFP in MU4, CUR4.
  rewrite ret_pc_even by (unfold lfu_ret_u1; first [reflexivity| liaf]).
  destruct (u8_byte (firstn 1 (skipn 6 bs))) as [b1 Eb1]. rewrite Eb1.
  (* segment 2a: the mode byte stored, on to rt_u8 (the nd byte) *)
  change [C4 x0; C4 x1; C4 x2] with ([C4 x0; C4 x1] ++ [C4 x2]) in FM. apply rwc_app in FM.
  destruct FM as [FM01 FM2]. cbn [cells_size csize] in FM2.
  assert (FM01' : rw_cells psegs m4 (bv_unsigned fp + 36) [C4 x0; C4 x1]).
  { rewrite HFP. eapply rw_cells_transport; [eapply rw_cells_transport; [exact FM01| exact MU2| exact WM2|]
      | exact MU4| exact WM4|]; djc. }
  pose proof lfu_s2a_proof as S2a. unfold lfu_s2a_stmt in S2a.
  eapply evt_cut.
  { apply (S2a (wz lfu_ret_u1) fp gp tp t0' t1' t2' s0 s1 a1u a2u a3u a4' a5' a6' a7'
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' x0 x1 b1 Fr fc m4);
      first [assumption| (rewrite ?HFP; liaf)]. }
  intros ms5 (m5 & -> & FM5 & MU5 & WM5 & MI5).
  rewrite ?HFP in FM5, MU5.
  (* rt_u8: the nd byte *)
  set (P2 := P1 + Z.min N1 1) in *. set (N2 := N1 - Z.min N1 1) in *.
  assert (DR1' : ro_cells psegs m5 P2 (map C1 (skipn 1 (skipn 6 bs)))).
  { eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR1| exact MU4|]| exact MU5|];
      rewrite cs_c1; dj. }
  assert (CUR5 : rw_cells psegs m5 (SP + 440) [C8 (wz P2); C8 (wz N2)]).
  { eapply rw_cells_transport; [exact CUR4| exact MU5| exact WM5|]. djc. }
  destruct (cur_cut m5 P2 N2 (skipn 1 (skipn 6 bs)) 1 DR1' LR1 ltac:(liaf)) as (DB2 & LB2 & DR2 & LR2).
  change (Z.of_nat 1) with 1 in LB2, DR2, LR2.
  eapply evt_cut.
  { apply (U8 (wz lfu_ret_u2) fp gp tp t0' t1' t2' s0 s1 (wz (bv_unsigned fp + 440)) (wz (lf_fm (bv_unsigned b1)))
             a2u a3u a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' Fr fc m5 (bv_unsigned fp + 440)
             P2 N2 (firstn 1 (skipn 1 (skipn 6 bs))));
      first [reflexivity| assumption|
             (rewrite ?HFP; first [assumption| liaf| (intros; liaf)])]. }
  intros ms6 (a1v & a2v & a3v & m6 & -> & MU6 & WM6 & MI6 & CUR6).
  rewrite ?HFP in MU6, CUR6.
  rewrite ret_pc_even by (unfold lfu_ret_u2; first [reflexivity| liaf]).
  destruct (u8_byte (firstn 1 (skipn 1 (skipn 6 bs)))) as [b2 Eb2]. rewrite Eb2.
  (* segment 2z: nd stored, the deflate loop starts *)
  assert (FM2' : rw_cells psegs m6 (bv_unsigned fp + 44) [C4 x2]).
  { rewrite HFP. eapply rw_cells_transport;
      [eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
         [eapply rwc_eq; [exact FM2| liaf]| exact MU2| exact WM2|]| exact MU4| exact WM4|]| exact MU5| exact WM5|]
      | exact MU6| exact WM6|]; djc. }
  pose proof lfu_s2z_proof as S2z. unfold lfu_s2z_stmt in S2z.
  eapply evt_cut.
  { apply (S2z (wz lfu_ret_u2) fp gp tp t0' t1' t2' s0 s1 a1v a2v a3v a4' a5' a6' a7'
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' x2 b2 Fr fc m6);
      first [assumption| (rewrite ?HFP; liaf)]. }
  intros ms7 (m7 & -> & FN7 & MU7 & WM7 & MI7).
  rewrite ?HFP in FN7, MU7.
  apply evt_done.
  set (P3 := P2 + Z.min N2 1) in *. set (N3 := N2 - Z.min N2 1) in *.
  set (rest3 := skipn 1 (skipn 1 (skipn 6 bs))) in *.
  (* a cell of m1 untouched since, carried to m7 *)
  assert (W17 : forall A cs, rw_cells psegs m1 A cs ->
            disjoint_from [(SP - 48, SP); (SP + 440, SP + 440 + 16); (SP + 8, SP + 8 + 28)] A (Z.of_nat (cells_size cs)) ->
            disjoint_from [(SP + 440, SP + 440 + 16)] A (Z.of_nat (cells_size cs)) ->
            disjoint_from [(SP + 36, SP + 44)] A (Z.of_nat (cells_size cs)) ->
            disjoint_from [(SP + 44, SP + 48)] A (Z.of_nat (cells_size cs)) ->
            rw_cells psegs m7 A cs).
  { intros A cs H D2 D4 D5 D7.
    eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [eapply rw_cells_transport; [eapply rw_cells_transport; [exact H| exact MU2| exact WM2| exact D2]
       | exact MU4| exact WM4| exact D4]| exact MU5| exact WM5| exact D5]| exact MU6| exact WM6| exact D4]
      | exact MU7| exact WM7| exact D7]. }
  apply dinv0U_intro with (P := P3) (N := N3) (rest := rest3) (mb := bv_unsigned b1) (bd := bv_unsigned b2)
                          (st := fst (settings_decode (map (fun b => bv_unsigned b) bs)))
                          (c3 := map (fun b => bv_unsigned b) rest3); rewrite ?HFP.
  - exact LO0.
  - liaf.
  - liaf.
  - exact SPA8.
  - split; [eapply rw_cells_transport; [exact CUR6| exact MU7| exact WM7| djc]|].
    split; [eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR2| exact MU6|]| exact MU7|];
            rewrite cs_c1; dj|].
    split; [exact LR2|]. split; [liaf|]. split; liaf.
  - lia_sets.
  - lia_sets.
  - destruct (sd_cut bs) as [SDF SDS].
    destruct (u8_rd8 (skipn 6 bs)) as [R1F R1S]. destruct (u8_rd8 (skipn 1 (skipn 6 bs))) as [R2F R2S].
    exists (snd (settings_decode (map (fun b => bv_unsigned b) bs))),
           (map (fun b => bv_unsigned b) (skipn 1 (skipn 6 bs))).
    split; [apply surjective_pairing|]. rewrite SDS.
    split; [rewrite <- R1S, <- Eb1, R1F; apply surjective_pairing|].
    unfold rest3. rewrite <- R2S, <- Eb2, R2F; apply surjective_pairing.
  - reflexivity.
  - eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [eapply rw_cells_transport; [exact SET2| exact MU4| exact WM4|]| exact MU5| exact WM5|]| exact MU6| exact WM6|]
      | exact MU7| exact WM7|]; djc.
  - change [C4 (wz (lf_fm (bv_unsigned b1))); C4 (wz (lf_fl (bv_unsigned b1))); C4 (wz (lf_n8 (bv_unsigned b2)))]
      with ([C4 (wz (lf_fm (bv_unsigned b1))); C4 (wz (lf_fl (bv_unsigned b1)))] ++ [C4 (wz (lf_n8 (bv_unsigned b2)))]).
    apply (rwc_join _ _ (SP + 44)).
    + eapply rw_cells_transport; [eapply rw_cells_transport; [exact FM5| exact MU6| exact WM6|]
        | exact MU7| exact WM7|]; djc.
    + exact FN7.
    + cbn [cells_size csize]. liaf.
  - intros k Hk. destruct (FD k Hk) as (a & b & c' & H). exists a, b, c'. apply W17; [exact H| djc| djc| djc| djc].
  - split; [|split; [|split; [|split]]].
    + exists xo. apply W17; [exact FO| djc| djc| djc| djc].
    + exists xni. apply W17; [exact FNI| djc| djc| djc| djc].
    + intros k Hk. destruct (FI k Hk) as (a & b & c' & H). exists a, b, c'. apply W17; [exact H| djc| djc| djc| djc].
    + exists jk. apply W17; [exact FJ| djc| djc| djc| djc].
    + apply W17; [exact FSV| djc| djc| djc| djc].
  - eapply stk_transport_disjoint; [eapply stk_transport_disjoint; [eapply stk_transport_disjoint;
      [eapply stk_transport_disjoint; [exact ST2| exact MU4| exact WM4| dj]| exact MU5| exact WM5| dj]
      | exact MU6| exact WM6| dj]| exact MU7| exact WM7| dj].
  - eapply munch_step; [eapply munch_step; [eapply munch_step; [eapply munch_step; [eapply munch_step;
      [eapply munch_step; [exact (munch_refl _ m)| exact MU1| sfp]| exact MU2| sfp]| exact MU4| sfp]
      | exact MU5| sfp]| exact MU6| sfp]| exact MU7| sfp].
  - eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans;
      [exact WM1| exact WM2]| exact WM4]| exact WM5]| exact WM6]| exact WM7].
  - exact MI7.
Qed.

End ChainU.

(** ** 5U. Round the deflate steps' loop (UBSan): rt_piece, segment 3, rt_piece, segment 4l, rt_u8, segment 4lz *)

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

Theorem pc_dloopU : forall (gp tp s7 s8 s9 s10 s11 fp : word) Fr fc lo m0 c sv CD CE K ms,
  (K < 7)%nat ->
  dinvU gp tp s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE K ms ->
  evt psegs (dinvU gp tp s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE (S K)) ms.
Proof.
  intros until ms. intros HK INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   done & -> & HK7 & L0 & L1 & L2 & AL & (CUR & DAT & LEN & HP & HN & HPN) & CDP & CEP & PF & STEPS & LD & SET & PL &
                   DONE & JUNK & IT & ST & MU & WM & MI).
  set (SP := bv_unsigned fp) in *.
  set (Kz := Z.of_nat K) in *.
  assert (HKz : 0 <= Kz <= 6) by liaf.
  set (Q := SP + 72 + 24 * Kz) in *.
  assert (ESP : SP = bv_unsigned fp) by reflexivity.
  assert (EQ : Q = SP + 72 + 24 * Kz) by reflexivity.
  pose proof rtu_piece_proof as RP. unfold rtu_piece_stmt in RP.
  pose proof rtu_u8_proof as U8. unfold rtu_u8_stmt in U8.
  (* step K's slot, in the parts the segments write *)
  destruct (sj_parts m (SP + 56 + 24 * Kz) (JUNK K ltac:(liaf))) as (xin & xout & xfl & SIN & SOUT).
  change [C8 xout; C4 xfl] with ([C8 xout] ++ [C4 xfl]) in SOUT. apply rwc_app in SOUT.
  destruct SOUT as [SOUT SFL]. cbn [cells_size csize] in SFL.
  (* the first rt_piece: d[K].in *)
  destruct (cur_cut m P N rest 3 DAT LEN HN) as (D3 & L3 & DR1 & LR1).
  change (Z.of_nat 3) with 3 in L3, DR1, LR1.
  eapply evt_cut.
  { apply (RP (wz lfu_ret_d1) fp gp tp t0 t1 t2 (wz (8 - Kz)) (wz Q) (wz (SP + 440)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz 205) (wz lf_dtab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11
             t3 t4 t5 t6 Fr fc m lo (SP + 440) P N 65536 (firstn 3 rest));
      first [reflexivity| assumption| liaf]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & MU1 & WM1 & MI1 & ST1 & CUR1).
  rewrite ret_pc_even by (unfold lfu_ret_d1; first [reflexivity| liaf]).
  pose proof (piece_rng (firstn 3 rest)) as PR1.
  (* segment 3 *)
  pose proof lfu_s3_proof as S3. unfold lfu_s3_stmt in S3.
  assert (SIN1 : rw_cells psegs m1 (Q - 16) [C8 xin]).
  { eapply rw_cells_transport; [eapply rwc_eq; [exact SIN| liaf]| exact MU1| exact WM1| djc]. }
  eapply evt_cut.
  { apply (S3 (wz lfu_ret_d1) fp gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s7 s8 s9 s10 s11 t3' t4' t5' t6' xin
             Fr fc m1 Kz Q (piece_val (firstn 3 rest) 65536)); first [reflexivity| assumption| liaf]. }
  intros ms2 (m2 & -> & VIN2 & MU2 & WM2 & MI2).
  (* the second rt_piece: d[K].out *)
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
  { apply (RP (wz lfu_ret_d2) fp gp tp t0' t1' t2' (wz (8 - Kz)) (wz Q) (wz (SP + 440)) (wz 65536)
             a2' a3' a4' a5' a6' a7' (wz 205) (wz lf_dtab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_dtab - 1))
             s7 s8 s9 s10 s11 t3' t4' t5' t6' Fr fc m2 lo (SP + 440) P1 N1 65536 (firstn 3 (skipn 3 rest)));
      first [reflexivity| assumption| liaf]. }
  intros ms3 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 &
              -> & MU3 & WM3 & MI3 & ST3 & CUR3).
  rewrite ret_pc_even by (unfold lfu_ret_d2; first [reflexivity| liaf]).
  pose proof (piece_rng (firstn 3 (skipn 3 rest))) as PR2.
  (* segment 4l *)
  pose proof lfu_s4l_proof as S4. unfold lfu_s4l_stmt in S4.
  assert (SOUT3 : rw_cells psegs m3 (Q - 8) [C8 xout]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [eapply rwc_eq; [exact SOUT| cbn [cells_size csize]; liaf]| exact MU1| exact WM1| djc]| exact MU2| exact WM2| djc]
      | exact MU3| exact WM3| djc]. }
  eapply evt_cut.
  { apply (S4 (wz lfu_ret_d2) fp gp tp t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s7 s8 s9 s10 s11
             t3'' t4'' t5'' t6'' xout Fr fc m3 Kz Q (piece_val (firstn 3 (skipn 3 rest)) 65536));
      first [reflexivity| assumption| liaf]. }
  intros ms4 (m4 & -> & VOUT4 & MU4 & WM4 & MI4).
  (* rt_u8: the flush byte *)
  set (P2 := P1 + Z.min N1 3) in *. set (N2 := N1 - Z.min N1 3) in *.
  assert (CUR4 : rw_cells psegs m4 (SP + 440) [C8 (wz P2); C8 (wz N2)]).
  { eapply rw_cells_transport; [exact CUR3| exact MU4| exact WM4| djc]. }
  assert (DR24 : ro_cells psegs m4 P2 (map C1 (skipn 3 (skipn 3 rest)))).
  { eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR2| exact MU3| rewrite cs_c1; dj]| exact MU4|].
    rewrite cs_c1. dj. }
  destruct (cur_cut m4 P2 N2 (skipn 3 (skipn 3 rest)) 1 DR24 LR2 ltac:(liaf)) as (DB & LB & DR3 & LR3).
  change (Z.of_nat 1) with 1 in LB, DR3, LR3.
  eapply evt_cut.
  { apply (U8 (wz lfu_ret_df) fp gp tp t0'' t1'' t2'' (wz (8 - Kz)) (wz Q) (wz (SP + 440)) a1'' a2'' a3'' a4'' a5''
             a6'' a7'' (wz 205) (wz lf_dtab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_dtab - 1))
             s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'' Fr fc m4 (SP + 440) P2 N2 (firstn 1 (skipn 3 (skipn 3 rest))));
      first [reflexivity| assumption| liaf| (intros; liaf)]. }
  intros ms5 (a1u & a2u & a3u & m5 & -> & MU5 & WM5 & MI5 & CUR5).
  rewrite ret_pc_even by (unfold lfu_ret_df; first [reflexivity| liaf]).
  destruct (u8_byte (firstn 1 (skipn 3 (skipn 3 rest)))) as [b Eb]. rewrite Eb.
  (* segment 4lz: d[K].flush, round the loop *)
  pose proof lfu_s4lz_proof as S4z. unfold lfu_s4lz_stmt in S4z.
  assert (SFL5 : rw_cells psegs m5 Q [C4 xfl]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [eapply rw_cells_transport; [eapply rwc_eq; [exact SFL| liaf]| exact MU1| exact WM1| djc]| exact MU2| exact WM2| djc]
      | exact MU3| exact WM3| djc]| exact MU4| exact WM4| djc]| exact MU5| exact WM5| djc]. }
  eapply evt_cut.
  { apply (S4z (wz lfu_ret_df) fp gp tp t0'' t1'' t2'' a1u a2u a3u a4'' a5'' a6'' a7'' s7 s8 s9 s10 s11
             t3'' t4'' t5'' t6'' xfl b Fr fc m5 Kz Q); first [reflexivity| assumption| liaf]. }
  intros ms6 (a2v & m6 & -> & FL6 & MU6 & WM6 & MI6).
  (* the whole round's writes *)
  assert (MUA : munch [(SP - 48, SP); (SP + 440, SP + 440 + 16); (Q - 16, Q + 4)] m m6).
  { eapply munch_step; [eapply munch_step; [eapply munch_step; [eapply munch_step; [eapply munch_step;
      [eapply munch_step; [exact (munch_refl _ m)| exact MU1| sfp]| exact MU2| sfp]| exact MU3| sfp]| exact MU4| sfp]
      | exact MU5| sfp]| exact MU6| sfp]. }
  assert (WMA : wmono psegs m m6).
  { eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans;
      [exact WM1| exact WM2]| exact WM3]| exact WM4]| exact WM5]| exact WM6]. }
  assert (XA : forall A cs, rw_cells psegs m A cs ->
            disjoint_from [(SP - 48, SP); (SP + 440, SP + 440 + 16); (Q - 16, Q + 4)] A (Z.of_nat (cells_size cs)) ->
            rw_cells psegs m6 A cs) by (intros A cs H D; eapply rw_cells_transport; [exact H| exact MUA| exact WMA| exact D]).
  apply evt_done. unfold dinvU.
  set (P3 := P2 + Z.min N2 1) in *. set (N3 := N2 - Z.min N2 1) in *.
  set (rest3 := skipn 1 (skipn 3 (skipn 3 rest))) in *.
  set (stp := mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                     (dflush_of (bv_unsigned b))).
  exists t0'', t1'', t2'', a2v, a3u, a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m6, P3, N3, rest3, st, mb, bd, c3,
    (done ++ [stp]).
  rewrite Nat2Z.inj_succ. unfold Z.succ. fold Kz.
  rewrite <- ESP.
  split; [replace (8 - (Kz + 1)) with (7 - Kz) by liaf; replace (SP + 72 + 24 * (Kz + 1)) with (Q + 24) by liaf;
          reflexivity|].
  split; [liaf|]. split; [exact L0|]. split; [exact L1|]. split; [exact L2|]. split; [exact AL|].
  split.
  { split; [eapply rw_cells_transport; [exact CUR5| exact MU6| exact WM6| djc]|].
    split; [eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR3| exact MU5| rewrite cs_c1; dj]
            | exact MU6| rewrite cs_c1; dj]|].
    split; [exact LR3|]. split; [liaf|]. split; liaf. }
  split; [lia_sets|].
  split; [lia_sets|].
  split; [exact PF|].
  split.
  { destruct (u8_rd8 (skipn 3 (skipn 3 rest))) as [RF RS].
    replace (8 - K)%nat with (S (7 - K)) in STEPS by liaf. replace (8 - S K)%nat with (7 - K)%nat by liaf.
    rewrite steps_step, <- RF, Eb, RS in STEPS. rewrite STEPS. cbn [fst snd]. rewrite <- app_assoc. reflexivity. }
  split; [rewrite length_app; cbn [length]; liaf|].
  split; [apply XA; [exact SET| djc]|].
  split; [apply XA; [exact PL| djc]|].
  split.
  { intros k Hk. destruct (Nat.eq_dec k K) as [->|NE].
    - rewrite (nth_snoc done _ dflt_step K LD). unfold step_cells, stp. cbn [st_in st_out st_flush].
      rewrite dflush_lf.
      change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
              C4 (wz (lf_dfl (bv_unsigned b)))]
        with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++ [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536))] ++
              [C4 (wz (lf_dfl (bv_unsigned b)))]).
      fold Kz.
      apply (rwc_join _ _ (Q - 8)).
      + eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
          [eapply rwc_eq; [exact VIN2| liaf]| exact MU3| exact WM3| djc]| exact MU4| exact WM4| djc]| exact MU5| exact WM5| djc]
          | exact MU6| exact WM6| djc].
      + apply (rwc_join _ _ Q).
        * eapply rw_cells_transport; [eapply rw_cells_transport; [exact VOUT4| exact MU5| exact WM5| djc]
            | exact MU6| exact WM6| djc].
        * exact FL6.
        * cbn [cells_size csize]. liaf.
      + cbn [cells_size csize]. liaf.
    - rewrite app_nth1 by liaf.
      apply XA; [apply DONE; liaf| unfold step_cells; djc]. }
  split.
  { intros k Hk. destruct (JUNK k ltac:(liaf)) as (x & y & z & H). exists x, y, z. apply XA; [exact H| djc]. }
  split.
  { eapply itailU_xport; [exact IT| exact MUA| exact WMA|..]; first [djc| (intros k Hk; djc)]. }
  split; [eapply stk_transport_disjoint; [eapply stk_transport_disjoint; [eapply stk_transport_disjoint;
          [exact ST3| exact MU4| exact WM4| dj]| exact MU5| exact WM5| dj]| exact MU6| exact WM6| dj]|].
  split; [eapply munch_step; [exact MU| exact MUA| sfp]|].
  split; [eapply wmono_trans; [exact WM| exact WMA]| exact MI6].
Qed.

(** ** 6U. The inflate steps' loop head (UBSan) *)

(** the frame's slots the inflate loop does not touch: rt_take's out cell, the lengths and the run record, the
    saved registers *)
Definition itail2U (m : mem) (SP : Z) (sv : list cell) : Prop :=
  (exists xo : word, rw_cells psegs m SP [C8 xo])
  /\ (exists jk : list byte, rw_cells psegs m (SP + 456) [CB 456 jk])
  /\ rw_cells psegs m (SP + 912) sv.

(** Before inflate step [J]'s first rt_piece: the deflate steps all written ([ds], with [c4] left), ni read ([bi],
    with [c5] left), inflate steps [0, J) written and equal to the first [J] of [steps_of 8 iflush_of c5]. *)
Definition iinvU (gp tp s7 s8 s9 s10 s11 fp : word) (Fr : bvmap 5 word) (fc : bv 32) (lo : Z) (m0 : mem)
    (c : list Z) (sv : list cell) (CD CE : Z) (J : nat) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte)
         (st : rt_settings) (mb bd : Z) (c3 : list Z) (ds : list rt_step) (c4 : list Z) (bi : Z) (c5 : list Z)
         (done : list rt_step),
    ms = MS (mkR (wz lfu_ret_i1) fp gp tp t0 t1 t2 (wz (8 - Z.of_nat J)) (wz (bv_unsigned fp + 264 + 24 * Z.of_nat J))
                 (wz (bv_unsigned fp + 440)) (wz 65536) a2 a3 a4 a5 a6 a7
                 (wz 205) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz (- (bv_unsigned fp + 56) - 1))
                 (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
            Fr (wz rtu_piece_entry) fc None m (seg_rom psegs)
    /\ (J <= 7)%nat /\ 0 <= lo /\ lo + 48 <= bv_unsigned fp /\ bv_unsigned fp + 1008 <= 2 ^ 64
    /\ bv_unsigned fp mod 8 = 0
    /\ cur_okU m (bv_unsigned fp) lo P N rest /\ CD <= P /\ P + N = CE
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
    /\ itail2U m (bv_unsigned fp) sv
    /\ stk psegs m lo (bv_unsigned fp)
    /\ munch [(bv_unsigned fp - 48, bv_unsigned fp + 1008)] m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

(** ** 7U. The last deflate step (rt_piece, 3, rt_piece, 4i2, rt_u8, 4iz) and ni (rt_u8, 4i1): on to the inflate loop *)

Lemma steps_of_0 : forall fl c, steps_of 0 fl c = ([], c).
Proof. reflexivity. Qed.

Theorem pc_dlastU : forall (gp tp s7 s8 s9 s10 s11 fp : word) Fr fc lo m0 c sv CD CE K ms,
  K = 7%nat ->
  dinvU gp tp s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE K ms ->
  evt psegs (iinvU gp tp s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE 0) ms.
Proof.
  intros until ms. intros HK INV. subst K.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   done & -> & HK7 & L0 & L1 & L2 & AL & (CUR & DAT & LEN & HP & HN & HPN) & CDP & CEP & PF & STEPS & LD & SET & PL &
                   DONE & JUNK & IT & ST & MU & WM & MI).
  set (SP := bv_unsigned fp) in *.
  change (Z.of_nat 7) with 7 in *.
  set (Q := SP + 72 + 24 * 7) in *.
  assert (ESP : SP = bv_unsigned fp) by reflexivity.
  assert (EQ : Q = SP + 72 + 24 * 7) by reflexivity.
  pose proof rtu_piece_proof as RP. unfold rtu_piece_stmt in RP.
  pose proof rtu_u8_proof as U8. unfold rtu_u8_stmt in U8.
  destruct (sj_parts m (SP + 56 + 24 * 7) (JUNK 7%nat ltac:(liaf))) as (xin & xout & xfl & SIN & SOUT).
  change [C8 xout; C4 xfl] with ([C8 xout] ++ [C4 xfl]) in SOUT. apply rwc_app in SOUT.
  destruct SOUT as [SOUT SFL]. cbn [cells_size csize] in SFL.
  destruct IT as ((xo & ITO) & (xni & ITN) & ITI & (jk & ITJ) & ITS).
  (* the first rt_piece *)
  destruct (cur_cut m P N rest 3 DAT LEN HN) as (D3 & L3 & DR1 & LR1).
  change (Z.of_nat 3) with 3 in L3, DR1, LR1.
  eapply evt_cut.
  { apply (RP (wz lfu_ret_d1) fp gp tp t0 t1 t2 (wz (8 - 7)) (wz Q) (wz (SP + 440)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz 205) (wz lf_dtab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11
             t3 t4 t5 t6 Fr fc m lo (SP + 440) P N 65536 (firstn 3 rest));
      first [reflexivity| assumption| liaf]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & MU1 & WM1 & MI1 & ST1 & CUR1).
  rewrite ret_pc_even by (unfold lfu_ret_d1; first [reflexivity| liaf]).
  pose proof (piece_rng (firstn 3 rest)) as PR1.
  (* segment 3 *)
  pose proof lfu_s3_proof as S3. unfold lfu_s3_stmt in S3.
  assert (SIN1 : rw_cells psegs m1 (Q - 16) [C8 xin]).
  { eapply rw_cells_transport; [eapply rwc_eq; [exact SIN| liaf]| exact MU1| exact WM1| djc]. }
  eapply evt_cut.
  { apply (S3 (wz lfu_ret_d1) fp gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s7 s8 s9 s10 s11 t3' t4' t5' t6' xin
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
  { apply (RP (wz lfu_ret_d2) fp gp tp t0' t1' t2' (wz (8 - 7)) (wz Q) (wz (SP + 440)) (wz 65536)
             a2' a3' a4' a5' a6' a7' (wz 205) (wz lf_dtab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_dtab - 1))
             s7 s8 s9 s10 s11 t3' t4' t5' t6' Fr fc m2 lo (SP + 440) P1 N1 65536 (firstn 3 (skipn 3 rest)));
      first [reflexivity| assumption| liaf]. }
  intros ms3 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 &
              -> & MU3 & WM3 & MI3 & ST3 & CUR3).
  rewrite ret_pc_even by (unfold lfu_ret_d2; first [reflexivity| liaf]).
  pose proof (piece_rng (firstn 3 (skipn 3 rest))) as PR2.
  (* segment 4i2 *)
  pose proof lfu_s4i2_proof as S4. unfold lfu_s4i2_stmt in S4.
  assert (SOUT3 : rw_cells psegs m3 (Q - 8) [C8 xout]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [eapply rwc_eq; [exact SOUT| cbn [cells_size csize]; liaf]| exact MU1| exact WM1| djc]| exact MU2| exact WM2| djc]
      | exact MU3| exact WM3| djc]. }
  eapply evt_cut.
  { apply (S4 (wz lfu_ret_d2) fp gp tp t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s7 s8 s9 s10 s11
             t3'' t4'' t5'' t6'' xout Fr fc m3 7 Q (piece_val (firstn 3 (skipn 3 rest)) 65536));
      first [reflexivity| assumption| liaf]. }
  intros ms4 (m4 & -> & VOUT4 & MU4 & WM4 & MI4).
  (* rt_u8: the flush byte *)
  set (P2 := P1 + Z.min N1 3) in *. set (N2 := N1 - Z.min N1 3) in *.
  assert (CUR4 : rw_cells psegs m4 (SP + 440) [C8 (wz P2); C8 (wz N2)]).
  { eapply rw_cells_transport; [exact CUR3| exact MU4| exact WM4| djc]. }
  assert (DR24 : ro_cells psegs m4 P2 (map C1 (skipn 3 (skipn 3 rest)))).
  { eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR2| exact MU3| rewrite cs_c1; dj]| exact MU4|].
    rewrite cs_c1. dj. }
  destruct (cur_cut m4 P2 N2 (skipn 3 (skipn 3 rest)) 1 DR24 LR2 ltac:(liaf)) as (DB & LB & DR3 & LR3).
  change (Z.of_nat 1) with 1 in LB, DR3, LR3.
  eapply evt_cut.
  { apply (U8 (wz lfu_ret_df) fp gp tp t0'' t1'' t2'' (wz (8 - 7)) (wz Q) (wz (SP + 440)) a1'' a2'' a3'' a4'' a5''
             a6'' a7'' (wz 205) (wz lf_dtab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_dtab - 1))
             s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'' Fr fc m4 (SP + 440) P2 N2 (firstn 1 (skipn 3 (skipn 3 rest))));
      first [reflexivity| assumption| liaf| (intros; liaf)]. }
  intros ms5 (a1u & a2u & a3u & m5 & -> & MU5 & WM5 & MI5 & CUR5).
  rewrite ret_pc_even by (unfold lfu_ret_df; first [reflexivity| liaf]).
  destruct (u8_byte (firstn 1 (skipn 3 (skipn 3 rest)))) as [b Eb]. rewrite Eb.
  (* segment 4iz: the last flush, the loop ends *)
  pose proof lfu_s4iz_proof as S4z. unfold lfu_s4iz_stmt in S4z.
  assert (SFL5 : rw_cells psegs m5 Q [C4 xfl]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [eapply rw_cells_transport; [eapply rwc_eq; [exact SFL| liaf]| exact MU1| exact WM1| djc]| exact MU2| exact WM2| djc]
      | exact MU3| exact WM3| djc]| exact MU4| exact WM4| djc]| exact MU5| exact WM5| djc]. }
  eapply evt_cut.
  { apply (S4z (wz lfu_ret_df) fp gp tp t0'' t1'' t2'' a1u a2u a3u a4'' a5'' a6'' a7'' s7 s8 s9 s10 s11
             t3'' t4'' t5'' t6'' xfl b Fr fc m5 7 Q); first [reflexivity| assumption| liaf]. }
  intros ms6 (a1w & a2w & m6 & -> & FL6 & MU6 & WM6 & MI6).
  (* rt_u8: the ni byte *)
  set (P3 := P2 + Z.min N2 1) in *. set (N3 := N2 - Z.min N2 1) in *.
  set (X3 := skipn 1 (skipn 3 (skipn 3 rest))) in *.
  assert (CUR6 : rw_cells psegs m6 (SP + 440) [C8 (wz P3); C8 (wz N3)]).
  { eapply rw_cells_transport; [exact CUR5| exact MU6| exact WM6| djc]. }
  assert (DR36 : ro_cells psegs m6 P3 (map C1 X3)).
  { eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR3| exact MU5| rewrite cs_c1; dj]| exact MU6|].
    rewrite cs_c1. dj. }
  destruct (cur_cut m6 P3 N3 X3 1 DR36 LR3 ltac:(liaf)) as (DB4 & LB4 & DR4 & LR4).
  change (Z.of_nat 1) with 1 in LB4, DR4, LR4.
  eapply evt_cut.
  { apply (U8 (wz lfu_ret_ni) fp gp tp t0'' t1'' t2'' (wz 0) (wz (Q + 24)) (wz (SP + 440)) a1w a2w a3u a4'' a5''
             a6'' a7'' (wz 205) (wz lf_dtab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_dtab - 1))
             s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'' Fr fc m6 (SP + 440) P3 N3 (firstn 1 X3));
      first [reflexivity| assumption| liaf| (intros; liaf)]. }
  intros ms7 (a1v & a2v & a3v & m7 & -> & MU7 & WM7 & MI7 & CUR7).
  rewrite ret_pc_even by (unfold lfu_ret_ni; first [reflexivity| liaf]).
  destruct (u8_byte (firstn 1 X3)) as [bni Ebni]. rewrite Ebni.
  (* segment 4i1: ni stored, the inflate loop starts *)
  pose proof lfu_s4i1_proof as S4i. unfold lfu_s4i1_stmt in S4i.
  assert (MUA7 : munch [(SP - 48, SP); (SP + 440, SP + 440 + 16); (Q - 16, Q + 4)] m m7).
  { eapply munch_step; [eapply munch_step; [eapply munch_step; [eapply munch_step; [eapply munch_step;
      [eapply munch_step; [eapply munch_step; [exact (munch_refl _ m)| exact MU1| sfp]| exact MU2| sfp]| exact MU3| sfp]
      | exact MU4| sfp]| exact MU5| sfp]| exact MU6| sfp]| exact MU7| sfp]. }
  assert (WMA7 : wmono psegs m m7).
  { eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans;
      [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]| exact WM4]| exact WM5]| exact WM6]| exact WM7]. }
  assert (ITN7 : rw_cells psegs m7 (bv_unsigned fp + 48) [C4 xni]).
  { eapply rw_cells_transport; [exact ITN| exact MUA7| exact WMA7| djc]. }
  eapply evt_cut.
  { apply (S4i (wz lfu_ret_ni) fp gp tp t0'' t1'' t2'' (wz 0) (wz (Q + 24)) a1v a2v a3v a4'' a5'' a6'' a7''
             (wz 205) (wz lf_dtab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11
             t3'' t4'' t5'' t6'' xni bni Fr fc m7); first [assumption| liaf]. }
  intros ms8 (m8 & -> & NI8 & MU8 & WM8 & MI8).
  assert (MUA : munch [(SP - 48, SP); (SP + 440, SP + 440 + 16); (Q - 16, Q + 4); (SP + 48, SP + 52)] m m8).
  { eapply munch_step; [eapply munch_step; [exact (munch_refl _ m)| exact MUA7| sfp]| exact MU8| sfp]. }
  assert (WMA : wmono psegs m m8) by (eapply wmono_trans; [exact WMA7| exact WM8]).
  assert (XA : forall A cs, rw_cells psegs m A cs ->
            disjoint_from [(SP - 48, SP); (SP + 440, SP + 440 + 16); (Q - 16, Q + 4); (SP + 48, SP + 52)] A
              (Z.of_nat (cells_size cs)) ->
            rw_cells psegs m8 A cs) by (intros A cs H D; eapply rw_cells_transport; [exact H| exact MUA| exact WMA| exact D]).
  apply evt_done. unfold iinvU.
  set (P4 := P3 + Z.min N3 1) in *. set (N4 := N3 - Z.min N3 1) in *.
  set (rest4 := skipn 1 X3) in *.
  set (stp := mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                     (dflush_of (bv_unsigned b))).
  destruct (u8_rd8 (skipn 3 (skipn 3 rest))) as [RF RS].
  destruct (u8_rd8 X3) as [RF2 RS2].
  exists t0'', t1'', t2'', a2v, a3v, a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m8, P4, N4, rest4, st, mb, bd, c3,
    (done ++ [stp]), (map (fun b => bv_unsigned b) X3), (bv_unsigned bni), (map (fun b => bv_unsigned b) rest4), [].
  rewrite <- ESP.
  split; [cbn [Z.of_nat]; rewrite Z.sub_0_r, Z.mul_0_r, Z.add_0_r; reflexivity|].
  split; [liaf|]. split; [exact L0|]. split; [exact L1|]. split; [exact L2|]. split; [exact AL|].
  split.
  { split; [eapply rw_cells_transport; [exact CUR7| exact MU8| exact WM8| djc]|].
    split; [eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR4| exact MU7| rewrite cs_c1; dj]
            | exact MU8| rewrite cs_c1; dj]|].
    split; [exact LR4|]. split; [liaf|]. split; liaf. }
  split; [lia_sets|].
  split; [lia_sets|].
  split; [exact PF|].
  split.
  { replace (8 - 7)%nat with 1%nat in STEPS by reflexivity.
    rewrite steps_step, <- RF, Eb, RS, steps_of_0 in STEPS. cbn [fst snd] in STEPS. rewrite STEPS. reflexivity. }
  split; [unfold rest4; rewrite <- RS2, <- Ebni, RF2; apply surjective_pairing|].
  split; [cbn [app Nat.sub]; unfold RT_STEPS; destruct (steps_of 8 iflush_of _); reflexivity|].
  split; [reflexivity|].
  split; [apply XA; [exact SET| djc]|].
  split; [apply XA; [exact PL| djc]|].
  split; [rewrite ESP; exact NI8|].
  split.
  { intros k Hk. destruct (Nat.eq_dec k 7) as [->|NE].
    - rewrite (nth_snoc done _ dflt_step 7 LD). unfold step_cells, stp. cbn [st_in st_out st_flush].
      rewrite dflush_lf.
      change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
              C4 (wz (lf_dfl (bv_unsigned b)))]
        with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++ [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536))] ++
              [C4 (wz (lf_dfl (bv_unsigned b)))]).
      change (Z.of_nat 7) with 7.
      apply (rwc_join _ _ (Q - 8)).
      + eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
          [eapply rw_cells_transport; [eapply rw_cells_transport;
          [eapply rwc_eq; [exact VIN2| liaf]| exact MU3| exact WM3| djc]| exact MU4| exact WM4| djc]| exact MU5| exact WM5| djc]
          | exact MU6| exact WM6| djc]| exact MU7| exact WM7| djc]| exact MU8| exact WM8| djc].
      + apply (rwc_join _ _ Q).
        * eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
            [exact VOUT4| exact MU5| exact WM5| djc]| exact MU6| exact WM6| djc]| exact MU7| exact WM7| djc]
            | exact MU8| exact WM8| djc].
        * eapply rw_cells_transport; [eapply rw_cells_transport; [exact FL6| exact MU7| exact WM7| djc]
            | exact MU8| exact WM8| djc].
        * cbn [cells_size csize]. liaf.
      + cbn [cells_size csize]. liaf.
    - rewrite app_nth1 by liaf.
      apply XA; [apply DONE; liaf| unfold step_cells; djc]. }
  split; [intros k Hk; liaf|].
  split.
  { intros k Hk. destruct (ITI k ltac:(liaf)) as (x & y & z & H). exists x, y, z. apply XA; [exact H| djc]. }
  split.
  { split; [exists xo; apply XA; [exact ITO| djc]|]. split; [exists jk; apply XA; [exact ITJ| djc]|].
    apply XA; [exact ITS| djc]. }
  split; [eapply stk_transport_disjoint; [eapply stk_transport_disjoint; [eapply stk_transport_disjoint;
          [eapply stk_transport_disjoint; [eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| dj]
          | exact MU5| exact WM5| dj]| exact MU6| exact WM6| dj]| exact MU7| exact WM7| dj]| exact MU8| exact WM8| dj]|].
  split; [eapply munch_step; [exact MU| exact MUA| sfp]|].
  split; [eapply wmono_trans; [exact WM| exact WMA]| exact MI8].
Qed.

(** ** 8U. Round the inflate steps' loop (UBSan): rt_piece, segment 5, rt_piece, segment 6l, rt_u8, segment 6lz.
    Made from pc_dloopU by renaming (                ), then the inflate invariant's extra fields by hand. *)

Theorem pc_iloopU : forall (gp tp s7 s8 s9 s10 s11 fp : word) Fr fc lo m0 c sv CD CE K ms,
  (K < 7)%nat ->
  iinvU gp tp s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE K ms ->
  evt psegs (iinvU gp tp s7 s8 s9 s10 s11 fp Fr fc lo m0 c sv CD CE (S K)) ms.
Proof.
  intros until ms. intros HK INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   ds & c4 & bi & c5 & done & -> & HK7 & L0 & L1 & L2 & AL & (CUR & DAT & LEN & HP & HN & HPN) & CDP & CEP & PF &
                   DS & RI & STEPS & LD & SET & PL & NI & DD & DONE & JUNK & IT & ST & MU & WM & MI).
  set (SP := bv_unsigned fp) in *.
  set (Kz := Z.of_nat K) in *.
  assert (HKz : 0 <= Kz <= 6) by liaf.
  set (Q := SP + 264 + 24 * Kz) in *.
  assert (ESP : SP = bv_unsigned fp) by reflexivity.
  assert (EQ : Q = SP + 264 + 24 * Kz) by reflexivity.
  pose proof rtu_piece_proof as RP. unfold rtu_piece_stmt in RP.
  pose proof rtu_u8_proof as U8. unfold rtu_u8_stmt in U8.
  (* step K's slot, in the parts the segments write *)
  destruct (sj_parts m (SP + 248 + 24 * Kz) (JUNK K ltac:(liaf))) as (xin & xout & xfl & SIN & SOUT).
  change [C8 xout; C4 xfl] with ([C8 xout] ++ [C4 xfl]) in SOUT. apply rwc_app in SOUT.
  destruct SOUT as [SOUT SFL]. cbn [cells_size csize] in SFL.
  (* the first rt_piece: d[K].in *)
  destruct (cur_cut m P N rest 3 DAT LEN HN) as (D3 & L3 & DR1 & LR1).
  change (Z.of_nat 3) with 3 in L3, DR1, LR1.
  eapply evt_cut.
  { apply (RP (wz lfu_ret_i1) fp gp tp t0 t1 t2 (wz (8 - Kz)) (wz Q) (wz (SP + 440)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz 205) (wz lf_itab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_itab - 1)) s7 s8 s9 s10 s11
             t3 t4 t5 t6 Fr fc m lo (SP + 440) P N 65536 (firstn 3 rest));
      first [reflexivity| assumption| liaf]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & MU1 & WM1 & MI1 & ST1 & CUR1).
  rewrite ret_pc_even by (unfold lfu_ret_i1; first [reflexivity| liaf]).
  pose proof (piece_rng (firstn 3 rest)) as PR1.
  (* segment 3 *)
  pose proof lfu_s5_proof as S3. unfold lfu_s5_stmt in S3.
  assert (SIN1 : rw_cells psegs m1 (Q - 16) [C8 xin]).
  { eapply rw_cells_transport; [eapply rwc_eq; [exact SIN| liaf]| exact MU1| exact WM1| djc]. }
  eapply evt_cut.
  { apply (S3 (wz lfu_ret_i1) fp gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s7 s8 s9 s10 s11 t3' t4' t5' t6' xin
             Fr fc m1 Kz Q (piece_val (firstn 3 rest) 65536)); first [reflexivity| assumption| liaf]. }
  intros ms2 (m2 & -> & VIN2 & MU2 & WM2 & MI2).
  (* the second rt_piece: d[K].out *)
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
  { apply (RP (wz lfu_ret_i2) fp gp tp t0' t1' t2' (wz (8 - Kz)) (wz Q) (wz (SP + 440)) (wz 65536)
             a2' a3' a4' a5' a6' a7' (wz 205) (wz lf_itab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_itab - 1))
             s7 s8 s9 s10 s11 t3' t4' t5' t6' Fr fc m2 lo (SP + 440) P1 N1 65536 (firstn 3 (skipn 3 rest)));
      first [reflexivity| assumption| liaf]. }
  intros ms3 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 &
              -> & MU3 & WM3 & MI3 & ST3 & CUR3).
  rewrite ret_pc_even by (unfold lfu_ret_i2; first [reflexivity| liaf]).
  pose proof (piece_rng (firstn 3 (skipn 3 rest))) as PR2.
  (* segment 4l *)
  pose proof lfu_s6l_proof as S4. unfold lfu_s6l_stmt in S4.
  assert (SOUT3 : rw_cells psegs m3 (Q - 8) [C8 xout]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [eapply rwc_eq; [exact SOUT| cbn [cells_size csize]; liaf]| exact MU1| exact WM1| djc]| exact MU2| exact WM2| djc]
      | exact MU3| exact WM3| djc]. }
  eapply evt_cut.
  { apply (S4 (wz lfu_ret_i2) fp gp tp t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s7 s8 s9 s10 s11
             t3'' t4'' t5'' t6'' xout Fr fc m3 Kz Q (piece_val (firstn 3 (skipn 3 rest)) 65536));
      first [reflexivity| assumption| liaf]. }
  intros ms4 (m4 & -> & VOUT4 & MU4 & WM4 & MI4).
  (* rt_u8: the flush byte *)
  set (P2 := P1 + Z.min N1 3) in *. set (N2 := N1 - Z.min N1 3) in *.
  assert (CUR4 : rw_cells psegs m4 (SP + 440) [C8 (wz P2); C8 (wz N2)]).
  { eapply rw_cells_transport; [exact CUR3| exact MU4| exact WM4| djc]. }
  assert (DR24 : ro_cells psegs m4 P2 (map C1 (skipn 3 (skipn 3 rest)))).
  { eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR2| exact MU3| rewrite cs_c1; dj]| exact MU4|].
    rewrite cs_c1. dj. }
  destruct (cur_cut m4 P2 N2 (skipn 3 (skipn 3 rest)) 1 DR24 LR2 ltac:(liaf)) as (DB & LB & DR3 & LR3).
  change (Z.of_nat 1) with 1 in LB, DR3, LR3.
  eapply evt_cut.
  { apply (U8 (wz lfu_ret_if) fp gp tp t0'' t1'' t2'' (wz (8 - Kz)) (wz Q) (wz (SP + 440)) a1'' a2'' a3'' a4'' a5''
             a6'' a7'' (wz 205) (wz lf_itab) (wz (SP + 56)) (wz (- (SP + 56) - 1)) (wz (- lf_itab - 1))
             s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'' Fr fc m4 (SP + 440) P2 N2 (firstn 1 (skipn 3 (skipn 3 rest))));
      first [reflexivity| assumption| liaf| (intros; liaf)]. }
  intros ms5 (a1u & a2u & a3u & m5 & -> & MU5 & WM5 & MI5 & CUR5).
  rewrite ret_pc_even by (unfold lfu_ret_if; first [reflexivity| liaf]).
  destruct (u8_byte (firstn 1 (skipn 3 (skipn 3 rest)))) as [b Eb]. rewrite Eb.
  (* segment 4lz: d[K].flush, round the loop *)
  pose proof lfu_s6lz_proof as S4z. unfold lfu_s6lz_stmt in S4z.
  assert (SFL5 : rw_cells psegs m5 Q [C4 xfl]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
      [eapply rw_cells_transport; [eapply rwc_eq; [exact SFL| liaf]| exact MU1| exact WM1| djc]| exact MU2| exact WM2| djc]
      | exact MU3| exact WM3| djc]| exact MU4| exact WM4| djc]| exact MU5| exact WM5| djc]. }
  eapply evt_cut.
  { apply (S4z (wz lfu_ret_if) fp gp tp t0'' t1'' t2'' a1u a2u a3u a4'' a5'' a6'' a7'' s7 s8 s9 s10 s11
             t3'' t4'' t5'' t6'' xfl b Fr fc m5 Kz Q); first [reflexivity| assumption| liaf]. }
  intros ms6 (a2v & m6 & -> & FL6 & MU6 & WM6 & MI6).
  (* the whole round's writes *)
  assert (MUA : munch [(SP - 48, SP); (SP + 440, SP + 440 + 16); (Q - 16, Q + 4)] m m6).
  { eapply munch_step; [eapply munch_step; [eapply munch_step; [eapply munch_step; [eapply munch_step;
      [eapply munch_step; [exact (munch_refl _ m)| exact MU1| sfp]| exact MU2| sfp]| exact MU3| sfp]| exact MU4| sfp]
      | exact MU5| sfp]| exact MU6| sfp]. }
  assert (WMA : wmono psegs m m6).
  { eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans;
      [exact WM1| exact WM2]| exact WM3]| exact WM4]| exact WM5]| exact WM6]. }
  assert (XA : forall A cs, rw_cells psegs m A cs ->
            disjoint_from [(SP - 48, SP); (SP + 440, SP + 440 + 16); (Q - 16, Q + 4)] A (Z.of_nat (cells_size cs)) ->
            rw_cells psegs m6 A cs) by (intros A cs H D; eapply rw_cells_transport; [exact H| exact MUA| exact WMA| exact D]).
  apply evt_done. unfold iinvU.
  set (P3 := P2 + Z.min N2 1) in *. set (N3 := N2 - Z.min N2 1) in *.
  set (rest3 := skipn 1 (skipn 3 (skipn 3 rest))) in *.
  set (stp := mkStep (piece_val (firstn 3 rest) 65536) (piece_val (firstn 3 (skipn 3 rest)) 65536)
                     (iflush_of (bv_unsigned b))).
  exists t0'', t1'', t2'', a2v, a3u, a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m6, P3, N3, rest3, st, mb, bd, c3,
    ds, c4, bi, c5, (done ++ [stp]).
  rewrite Nat2Z.inj_succ. unfold Z.succ. fold Kz.
  rewrite <- ESP.
  split; [replace (8 - (Kz + 1)) with (7 - Kz) by liaf; replace (SP + 264 + 24 * (Kz + 1)) with (Q + 24) by liaf;
          reflexivity|].
  split; [liaf|]. split; [exact L0|]. split; [exact L1|]. split; [exact L2|]. split; [exact AL|].
  split.
  { split; [eapply rw_cells_transport; [exact CUR5| exact MU6| exact WM6| djc]|].
    split; [eapply ro_cells_transport; [eapply ro_cells_transport; [exact DR3| exact MU5| rewrite cs_c1; dj]
            | exact MU6| rewrite cs_c1; dj]|].
    split; [exact LR3|]. split; [liaf|]. split; liaf. }
  split; [lia_sets|]. split; [lia_sets|].
  split; [exact PF|]. split; [exact DS|]. split; [exact RI|].
  split.
  { destruct (u8_rd8 (skipn 3 (skipn 3 rest))) as [RF RS].
    replace (8 - K)%nat with (S (7 - K)) in STEPS by liaf. replace (8 - S K)%nat with (7 - K)%nat by liaf.
    rewrite steps_step, <- RF, Eb, RS in STEPS. rewrite STEPS. cbn [fst snd]. rewrite <- app_assoc. reflexivity. }
  split; [rewrite length_app; cbn [length]; liaf|].
  split; [apply XA; [exact SET| djc]|].
  split; [apply XA; [exact PL| djc]|].
  split; [apply XA; [exact NI| djc]|].
  split; [intros k Hk; apply XA; [apply DD; exact Hk| unfold step_cells; djc]|].
  split.
  { intros k Hk. destruct (Nat.eq_dec k K) as [->|NE].
    - rewrite (nth_snoc done _ dflt_step K LD). unfold step_cells, stp. cbn [st_in st_out st_flush].
      rewrite iflush_lf.
      change [C8 (wz (piece_val (firstn 3 rest) 65536)); C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536));
              C4 (wz (lf_ifl (bv_unsigned b)))]
        with ([C8 (wz (piece_val (firstn 3 rest) 65536))] ++ [C8 (wz (piece_val (firstn 3 (skipn 3 rest)) 65536))] ++
              [C4 (wz (lf_ifl (bv_unsigned b)))]).
      fold Kz.
      apply (rwc_join _ _ (Q - 8)).
      + eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport;
          [eapply rwc_eq; [exact VIN2| liaf]| exact MU3| exact WM3| djc]| exact MU4| exact WM4| djc]| exact MU5| exact WM5| djc]
          | exact MU6| exact WM6| djc].
      + apply (rwc_join _ _ Q).
        * eapply rw_cells_transport; [eapply rw_cells_transport; [exact VOUT4| exact MU5| exact WM5| djc]
            | exact MU6| exact WM6| djc].
        * exact FL6.
        * cbn [cells_size csize]. liaf.
      + cbn [cells_size csize]. liaf.
    - rewrite app_nth1 by liaf.
      apply XA; [apply DONE; liaf| unfold step_cells; djc]. }
  split.
  { intros k Hk. destruct (JUNK k ltac:(liaf)) as (x & y & z & H). exists x, y, z. apply XA; [exact H| djc]. }
  split.
  { destruct IT as ((xo & ITO) & (jk & ITJ) & ITS).
    split; [exists xo; apply XA; [exact ITO| djc]|]. split; [exists jk; apply XA; [exact ITJ| djc]|].
    apply XA; [exact ITS| djc]. }
  split; [eapply stk_transport_disjoint; [eapply stk_transport_disjoint; [eapply stk_transport_disjoint;
          [exact ST3| exact MU4| exact WM4| dj]| exact MU5| exact WM5| dj]| exact MU6| exact WM6| dj]|].
  split; [eapply munch_step; [exact MU| exact MUA| sfp]|].
  split; [eapply wmono_trans; [exact WM| exact WMA]| exact MI6].
Qed.

