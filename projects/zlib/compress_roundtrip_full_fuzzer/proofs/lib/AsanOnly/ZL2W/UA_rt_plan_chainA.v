(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UA_rt_plan_chainA — DRAFT (g-residue,           ;       's ASan composition): the plan part of
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      LLVMFuzzerTestOneInput on the round-trip ASan image (RtImageA), chained from UA_rt_entry_plan's segments and
      the callee walks of rt_settings_decode (UA_rt_settings_decode_pf) and rt_piece (UA_rt_piece), as plain
      U_rt_plan_chain chains the plain image's.

    This part: the REAL arm's tail, from rt_settings_decode's call (the state segment 1r leaves) round the deflate and
    inflate steps' loops to the mode dispatch (lfa_dispatch        ), with the frame holding RtLoop's [plan_decode] of
    the input ([pca_tail]).  On the real arm the callees run at sp = FR, the frame FR = S1 - 1568 is stack, and every
    write lies in [FR - 48, sp0): the plan, the locals at S1, the cursor, the callees' frames.  Every byte read
    behind a check (the input, the tables, the cursor's and the plan's shadow) lies below lo.

    The shape of the plain chain is kept: a prefix (rt_settings_decode and the mode bytes), a loop head for the
    deflate steps ([dinvA]) and one for the inflate steps ([iinvA]), the last step of each.  The two rt_piece calls
    of a step and the segment between them are one lemma ([pca_two]) for both loops.  What the plain chain tracked
    as the frame's unwritten slots ([slot_junk], [itail]) comes here from the free stack's [stk], which every write
    keeps. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_entry_plan Asan.ZL2W.UA_run_end Asan.ZL2W.UA_rt_piece
  AsanOnly.ZL2W.UA_rt_settings_decode AsanOnly.ZL2W.UA_rt_entry_plan Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2MemDefsA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtM3DefsA
  AsanOnly.ZL2W.UA_rt_arm_s1r.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain
  Core.ZL2W.U_rt_settings_decode Core.ZL2W.U_rt_piece Core.ZL2W.U_cells_conv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** 1. Arithmetic, cells, the free stack *)

(** RtM2KitA2's / RtM2KitA3's / RtEnvA0's small cell, shadow and stack lemmas on [rta_psegs], restated (same
    statements, same proofs) so that this file waits only on the entry walks' build *)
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

Ltac dj := cbn [disjoint_from]; repeat split; lia.
Ltac sfp := let x := fresh "x" in let H := fresh "H" in
  intros x H; cbn [outside] in *; repeat split; try exact I; lia.

Lemma pca_shad_add8 : forall x k, shad (x + 8 * k) = shad x + k.
Proof. intros x k. unfold shad. rewrite (Z.mul_comm 8 k), Z.div_add by lia. lia. Qed.

Lemma pca_shad_mono : forall x y, x <= y -> shad x <= shad y.
Proof. intros x y H. unfold shad. pose proof (Z.div_le_mono x y 8 ltac:(lia) H). lia. Qed.

Lemma pca_shad_lt : forall x y, x + 8 <= y -> shad x + 1 <= shad y.
Proof. intros x y H. unfold shad. Z.div_mod_to_equations. lia. Qed.

Lemma pca_land32 : forall x, Z.land x (-32) = x - x mod 32.
Proof.
  intros x.
  assert (E : Z.land x (-32) = x - Z.land x 31).
  { replace (-32) with (Z.lnot 31) by reflexivity. rewrite <- Z.sub_land_same_l. reflexivity. }
  assert (L : Z.land x 31 = x mod 32).
  { replace 31 with (Z.ones 5) by reflexivity. rewrite Z.land_ones by lia. reflexivity. }
  rewrite E, L. reflexivity.
Qed.

Lemma pca_cs_c1 : forall l, cells_size (map C1 l) = length l.
Proof. induction l as [|b l IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma pca_roc_split : forall (m : mem) P (l : list byte) k,
  ro_cells psegs m P (map C1 l) ->
  ro_cells psegs m P (map C1 (firstn k l))
  /\ ro_cells psegs m (P + Z.of_nat (length (firstn k l))) (map C1 (skipn k l)).
Proof.
  intros m P l k H. rewrite <- (firstn_skipn k l) in H. rewrite map_app in H. apply roc_app in H.
  rewrite pca_cs_c1 in H. exact H.
Qed.

Lemma pca_ro_c1 : forall (m : mem) a b bs,
  ro_cells psegs m a (map C1 (b :: bs)) -> ro_cells psegs m a [C1 b] /\ ro_cells psegs m (a + 1) (map C1 bs).
Proof.
  intros m a b bs H. change (map C1 (b :: bs)) with ([C1 b] ++ map C1 bs) in H. apply roc_app in H.
  destruct H as [H1 H2]. split; [exact H1| exact H2].
Qed.

Lemma pca_roc_nil : forall (m : mem) A, 0 <= A <= 2 ^ 64 -> ro_cells psegs m A [].
Proof. intros m A H. split; [exact I|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. Qed.

(** the bytes left after rt_piece moved the cursor over (at most) three of them *)
Lemma pca_move3 : forall (m : mem) P N (rest : list byte),
  ro_cells psegs m P (map C1 rest) -> length rest = Z.to_nat N -> 0 <= N ->
  ro_cells psegs m P (map C1 (firstn 3 rest))
  /\ ro_cells psegs m (P + Z.min N 3) (map C1 (skipn 3 rest))
  /\ length (skipn 3 rest) = Z.to_nat (N - Z.min N 3)
  /\ length (firstn 3 rest) = Z.to_nat (Z.min N 3).
Proof.
  intros m P N rest H L HN. destruct (pca_roc_split m P rest 3 H) as [H1 H2].
  rewrite length_firstn in H2. rewrite length_firstn, length_skipn.
  split; [exact H1|]. split; [eapply roc_eq; [exact H2| lia]|]. split; lia.
Qed.

(** any bytes of the free stack, as a block, a word, a half-word, a step slot *)
Lemma pca_stk_cb : forall (m : mem) lo hi A (n : nat), stk psegs m lo hi -> lo <= A -> A + Z.of_nat n <= hi ->
  exists bs, rw_cells psegs m A [CB n bs].
Proof.
  intros m lo hi A n S H1 H2.
  destruct (stk_split psegs m lo (A + Z.of_nat n) hi S ltac:(lia)) as [S1 _].
  destruct (stk_carve psegs m lo (A + Z.of_nat n) n S1 ltac:(lia)) as [_ [bs B]].
  exists bs. replace A with (A + Z.of_nat n - Z.of_nat n) by lia. exact B.
Qed.

Lemma pca_stk_c8 : forall (m : mem) lo hi A, stk psegs m lo hi -> lo <= A -> A + 8 <= hi ->
  exists w : word, rw_cells psegs m A [C8 w].
Proof.
  intros m lo hi A S H1 H2. destruct (pca_stk_cb m lo hi A 8 S H1 ltac:(lia)) as [bs B].
  exists (le_bytes_to_word bs). exact (U_cells_conv.cc_cb8 psegs m A [] [] bs B).
Qed.

Lemma pca_stk_c4 : forall (m : mem) lo hi A, stk psegs m lo hi -> lo <= A -> A + 4 <= hi ->
  exists w : word, rw_cells psegs m A [C4 w].
Proof.
  intros m lo hi A S H1 H2. destruct (pca_stk_cb m lo hi A 4 S H1 ltac:(lia)) as [bs B].
  exists (le_bytes_to_word bs). exact (U_cells_conv.cc_cb4 psegs m A [] [] bs B).
Qed.

Lemma pca_stk_slot : forall (m : mem) lo hi A, stk psegs m lo hi -> lo <= A -> A + 20 <= hi ->
  exists a b c : word, rw_cells psegs m A [C8 a] /\ rw_cells psegs m (A + 8) [C8 b; C4 c].
Proof.
  intros m lo hi A S H1 H2.
  destruct (pca_stk_c8 m lo hi A S H1 ltac:(lia)) as [a Ha].
  destruct (pca_stk_c8 m lo hi (A + 8) S ltac:(lia) ltac:(lia)) as [b Hb].
  destruct (pca_stk_c4 m lo hi (A + 16) S ltac:(lia) ltac:(lia)) as [c Hc].
  exists a, b, c. split; [exact Ha|].
  change [C8 b; C4 c] with ([C8 b] ++ [C4 c]).
  eapply rwc_join; [exact Hb| exact Hc| cbn [cells_size csize]; lia].
Qed.

(** reads below [L], writes at or above it *)
Lemma pca_apart_below : forall (R W : list (Z * Z)) L,
  Forall (fun r => fst r + snd r <= L) R -> Forall (fun w => L <= fst w) W -> lfa_apart R W.
Proof.
  intros R W L HR HW r w Hr Hw. rewrite Forall_forall in HR, HW.
  pose proof (HR r Hr). pose proof (HW w Hw). left. lia.
Qed.

Ltac apart_lo L := apply (pca_apart_below _ _ L); repeat constructor; cbn [fst snd]; lia.

Lemma pca_dj_below : forall (W : list (Z * Z)) L A n, Forall (fun iv => L <= fst iv) W -> A + n <= L ->
  disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; intros L A n HW H; cbn [disjoint_from]; [exact I|].
  inversion HW as [|? ? H1 H2]; subst. cbn [fst] in H1. split; [lia| exact (IH L A n H2 H)].
Qed.

(** ** 2. The real arm's geometry *)

(** sp0 = SP0; the locals at S1 (sp0 - 192 realigned to 32); the frame FR = S1 - 1568 on the stack, at least a page
    above lo; the shadow of every address below sp0 lies below lo (the stack's shadow by law_sha_place on the
    caller's own frame, the composition's to give) *)
Definition pgeoA (SP0 S1 FR lo : Z) : Prop :=
  S1 = Z.land (SP0 - 192) (-32) /\ FR = S1 - 1568 /\ 0 <= lo /\ lo <= S1 - 4096 /\ SP0 < 2 ^ 62
  /\ rta_shadow_dyn + 8 <= lo /\ (forall x, 0 <= x < SP0 -> shad x < lo).

Lemma pca_shl : forall SP0 S1 FR lo, pgeoA SP0 S1 FR lo ->
  forall x k, 0 <= x -> 0 <= k -> x + 8 * k < SP0 -> shad x + k < lo.
Proof.
  intros SP0 S1 FR lo (_ & _ & _ & _ & _ & _ & SH) x k H0 H1 H2.
  rewrite <- pca_shad_add8. apply SH. lia.
Qed.

Lemma pca_shl0 : forall SP0 S1 FR lo, pgeoA SP0 S1 FR lo -> forall x, 0 <= x < SP0 -> shad x < lo.
Proof. intros SP0 S1 FR lo (_ & _ & _ & _ & _ & _ & SH) x H. exact (SH x H). Qed.

Lemma pca_geo : forall SP0 S1 FR lo, pgeoA SP0 S1 FR lo ->
  S1 mod 32 = 0 /\ SP0 - 223 <= S1 <= SP0 - 192 /\ FR mod 32 = 0 /\ lfa_geo S1 FR /\ shad FR + 196 <= lo.
Proof.
  intros SP0 S1 FR lo G. pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & SH).
  rewrite pca_land32 in ES1.
  pose proof (Z.mod_pos_bound (SP0 - 192) 32 ltac:(lia)) as MB.
  assert (M32 : S1 mod 32 = 0).
  { rewrite ES1. replace (SP0 - 192 - (SP0 - 192) mod 32) with (32 * ((SP0 - 192) / 32))
      by (pose proof (Z.div_mod (SP0 - 192) 32 ltac:(lia)); lia).
    rewrite Z.mul_comm. apply Z.mod_mul. lia. }
  assert (FM : FR mod 32 = 0) by (rewrite EFR; rewrite Zminus_mod, M32; reflexivity).
  assert (SHF : shad FR + 196 <= lo).
  { pose proof (pca_shl SP0 S1 FR lo G FR 195 ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
  split; [exact M32|]. split; [lia|]. split; [exact FM|]. split; [|exact SHF].
  unfold lfa_geo. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact FM|].
  split; [lia|]. apart_lo lo.
Qed.

(** the shadow of an image address (below the dynamic-shadow slot) lies below lo *)
Lemma pca_shl_img : forall SP0 S1 FR lo, pgeoA SP0 S1 FR lo ->
  forall x k, 0 <= x -> 0 <= k -> x + 8 * k <= rta_shadow_dyn -> shad x + k < lo.
Proof.
  intros SP0 S1 FR lo G x k H0 H1 H2.
  pose proof G as (_ & _ & _ & LOS & _ & DYN & _).
  pose proof (pca_geo SP0 S1 FR lo G) as (_ & SR & _).
  apply (pca_shl SP0 S1 FR lo G x k H0 H1). lia.
Qed.

(** ** 3. The tail's invariants *)

(** the cursor at S1 + 72 and the input bytes it points at: below lo, addressable *)
Definition curA (m : mem) (S1 lo P N : Z) (rest : list byte) : Prop :=
  rw_cells psegs m (S1 + 72) [C8 (wz P); C8 (wz N)] /\ ro_cells psegs m P (map C1 rest)
  /\ length rest = Z.to_nat N /\ 0 <= P /\ 0 <= N /\ P + N + 8 <= lo /\ acc psegs m P N.

(** the constants the checks read: the shadow offset's cells and the three tables' addressability *)
Definition kA (m : mem) : Prop := rta_shadow_cells m /\ sha_tables m.

(** the eight locals at S1 + 8 the mode segments leave (v6: the fake frame stays in s4, 0 on the real arm) *)
Definition locA (FR : Z) : list cell :=
  [C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416)); C8 (wz (FR + 480));
   C8 (wz (FR + 1072 + 48)); C8 (wz (FR + 1072)); C8 (wz FR)].

(** where the tail writes: the callees' frames, the plan, the locals and the cursor *)
Definition WRA (S1 FR : Z) : list (Z * Z) := [(FR - 48, FR); (FR + 1072, FR + 1504); (S1 + 8, S1 + 88)].

Lemma pca_wra_lo : forall SP0 S1 FR lo, pgeoA SP0 S1 FR lo -> Forall (fun iv => lo <= fst iv) (WRA S1 FR).
Proof.
  intros SP0 S1 FR lo G. pose proof G as (_ & EFR & _ & LOS & _). unfold WRA.
  repeat constructor; cbn [fst]; lia.
Qed.

Ltac sfpw := let x := fresh "x" in let H := fresh "H" in
  intros x H; unfold WRA in *; cbn [outside] in *; repeat split; try exact I; lia.

(** what the free stack, the constants and the cursor's shadow keep across the tail's writes *)
Lemma pca_fix : forall SP0 S1 FR lo (m0 m : mem), pgeoA SP0 S1 FR lo ->
  stk psegs m0 lo SP0 -> kA m0 -> zshR psegs m0 (S1 + 72) 2 -> munch (WRA S1 FR) m0 m -> wmono psegs m0 m ->
  stk psegs m lo SP0 /\ kA m /\ zshR psegs m (S1 + 72) 2.
Proof.
  intros SP0 S1 FR lo m0 m G ST (SC & TB) ZC MU WM.
  pose proof (pca_wra_lo SP0 S1 FR lo G) as WL.
  pose proof G as (_ & _ & LO0 & LOS & _ & DYN & _).
  pose proof (pca_geo SP0 S1 FR lo G) as (M32 & SR & _ & _ & _).
  unfold rta_shadow_dyn in DYN.
  split; [exact (pca_stk_wmono m0 m lo SP0 ST WM)|].
  split.
  - destruct SC as [G1 G2]. split; [split|].
    + eapply ro_cells_transport; [exact G1| exact MU|]. apply (pca_dj_below _ lo); [exact WL|].
      unfold rta_got_shadow. cbn [cells_size csize]. lia.
    + eapply ro_cells_transport; [exact G2| exact MU|]. apply (pca_dj_below _ lo); [exact WL|].
      unfold rta_shadow_dyn. cbn [cells_size csize]. lia.
    + destruct TB as (T1 & T2 & T3).
      split; [|split]; (eapply acc_munch_lo; [exact MU| | exact WL| eassumption]);
        intros x Hx; apply (pca_shl0 SP0 S1 FR lo G x); unfold rta_strategy_tbl, rta_dflush_tbl, rta_iflush_tbl in *;
        lia.
  - eapply zshR_munch; [exact ZC| exact MU|]. apply (pca_dj_below _ lo); [exact WL|].
    pose proof (pca_shl SP0 S1 FR lo G (S1 + 72) 1 ltac:(lia) ltac:(lia) ltac:(lia)). change (Z.of_nat 2) with 2. lia.
Qed.

(** the input's [acc] and bytes across a write at or above lo *)
Lemma pca_cur_xport : forall SP0 S1 FR lo (m m' : mem) W P N rest, pgeoA SP0 S1 FR lo ->
  Forall (fun iv => lo <= fst iv) W -> munch W m m' ->
  ro_cells psegs m P (map C1 rest) -> length rest = Z.to_nat N -> 0 <= P -> 0 <= N -> P + N + 8 <= lo ->
  acc psegs m P N ->
  ro_cells psegs m' P (map C1 rest) /\ acc psegs m' P N.
Proof.
  intros SP0 S1 FR lo m m' W P N rest G WL MU DAT LEN HP HN HPN AC.
  pose proof G as (_ & _ & _ & LOS & _).
  pose proof (pca_geo SP0 S1 FR lo G) as (_ & SR & _).
  split.
  - eapply ro_cells_transport; [exact DAT| exact MU|]. apply (pca_dj_below _ lo); [exact WL|].
    rewrite pca_cs_c1. lia.
  - eapply acc_munch_lo; [exact MU| | exact WL| exact AC]. intros x Hx.
    apply (pca_shl0 SP0 S1 FR lo G x); lia.
Qed.

(** the constants and the cursor's shadow across a write at or above lo *)
Lemma pca_low : forall SP0 S1 FR lo (m m' : mem) W, pgeoA SP0 S1 FR lo ->
  Forall (fun iv => lo <= fst iv) W -> munch W m m' -> kA m -> zshR psegs m (S1 + 72) 2 ->
  kA m' /\ zshR psegs m' (S1 + 72) 2.
Proof.
  intros SP0 S1 FR lo m m' W G WL MU (SC & TB) ZC.
  pose proof G as (_ & _ & LO0 & LOS & _ & DYN & _).
  pose proof (pca_geo SP0 S1 FR lo G) as (M32 & SR & _ & _ & _).
  unfold rta_shadow_dyn in DYN.
  split.
  - destruct SC as [G1 G2]. split; [split|].
    + eapply ro_cells_transport; [exact G1| exact MU|]. apply (pca_dj_below _ lo); [exact WL|].
      unfold rta_got_shadow. cbn [cells_size csize]. lia.
    + eapply ro_cells_transport; [exact G2| exact MU|]. apply (pca_dj_below _ lo); [exact WL|].
      unfold rta_shadow_dyn. cbn [cells_size csize]. lia.
    + destruct TB as (T1 & T2 & T3).
      split; [|split]; (eapply acc_munch_lo; [exact MU| | exact WL| eassumption]);
        intros x Hx; apply (pca_shl0 SP0 S1 FR lo G x); unfold rta_strategy_tbl, rta_dflush_tbl, rta_iflush_tbl in *;
        lia.
  - eapply zshR_munch; [exact ZC| exact MU|]. apply (pca_dj_below _ lo); [exact WL|].
    pose proof (pca_shl SP0 S1 FR lo G (S1 + 72) 1 ltac:(lia) ltac:(lia) ltac:(lia)). change (Z.of_nat 2) with 2. lia.
Qed.

(** ** 4. One step's two rt_piece calls and the segment between them (s3 on a deflate step, s5 on an inflate one) *)

Definition mid_stmt (ret1 ret2 tab base : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 : word)
         (xin : word) (S1 FR K Q V : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR -> 0 <= K <= 7 -> Q = FR + 1072 + base + 24 * K -> 0 <= V < 2 ^ 64 ->
    rw_cells psegs m (Q + -16) [C8 xin] -> mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ret2) sp gp tp t0 t1 t2 s0 (wz S1) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7
                              (wz Q) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (8 - K))
                              (wz 205) (wz tab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -16) [C8 (wz V)]
                 /\ munch [(Q + -16, Q + -8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz S1) (wz V) a1 a2 a3 a4 a5 a6 a7 (wz Q) (wz (shad FR)) s4
               (wz SHB) (wz (FR + 32)) (wz (8 - K)) (wz 205) (wz tab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz ret1) fc None m (seg_rom psegs)).

Lemma pca_mid_d : mid_stmt lfa_ret_d1 lfa_ret_d2 lfa_dtab 64.
Proof. exact lfa_s3_proof. Qed.

Lemma pca_mid_i : mid_stmt lfa_ret_i1 lfa_ret_i2 lfa_itab 256.
Proof. exact lfa_s5_proof. Qed.

Lemma pca_two : forall ret1 ret2 tab base, mid_stmt ret1 ret2 tab base ->
  0 <= ret1 < 2 ^ 64 -> ret1 mod 2 = 0 -> 0 <= ret2 < 2 ^ 64 -> ret2 mod 2 = 0 -> 64 <= base <= 256 ->
  forall (gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
         (SP0 S1 FR lo K P N : Z) (m : mem) (rest : list byte) (xin : word),
  pgeoA SP0 S1 FR lo -> 0 <= K <= 7 ->
  curA m S1 lo P N rest -> stk psegs m lo SP0 -> kA m -> zshR psegs m (S1 + 72) 2 ->
  rw_cells psegs m (FR + 1072 + base + 24 * K + -16) [C8 xin] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
      ms' = MS (mkR (wz ret2) (wz FR) gp tp t0' t1' t2' (wz SP0) (wz S1)
                    (wz (U_rt_piece.piece_val (firstn 3 (skipn 3 rest)) 65536)) a1' a2' a3' a4' a5' a6' a7'
                    (wz (FR + 1072 + base + 24 * K)) (wz (shad FR)) (wz 0) (wz SHB) (wz (FR + 32))
                    (wz (8 - K)) (wz 205) (wz tab) (wz (FR + 448)) (wz FR) t3' t4' t5' t6')
               Fr (wz ret2) fc None m' (seg_rom psegs)
      /\ curA m' S1 lo (P + Z.min N 3 + Z.min (N - Z.min N 3) 3) (N - Z.min N 3 - Z.min (N - Z.min N 3) 3)
              (skipn 3 (skipn 3 rest))
      /\ rw_cells psegs m' (FR + 1072 + base + 24 * K + -16) [C8 (wz (U_rt_piece.piece_val (firstn 3 rest) 65536))]
      /\ 1 <= U_rt_piece.piece_val (firstn 3 rest) 65536 <= 65536
      /\ 1 <= U_rt_piece.piece_val (firstn 3 (skipn 3 rest)) 65536 <= 65536
      /\ munch [(FR - 48, FR); (S1 + 72, S1 + 88);
                (FR + 1072 + base + 24 * K + -16, FR + 1072 + base + 24 * K + -8)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR (wz ret1) (wz FR) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz (FR + 1072 + base + 24 * K)) (wz (shad FR)) (wz 0) (wz SHB) (wz (FR + 32))
             (wz (8 - K)) (wz 205) (wz tab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
        Fr (wz rta_piece_entry) fc None m (seg_rom psegs)).
Proof.
  intros ret1 ret2 tab base MID R1 R1e R2 R2e HB gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc SP0 S1 FR lo K P N
    m rest xin G HK (CUR & DAT & LEN & HP & HN & HPN & AC) ST KA ZC SIN MI.
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & _).
  pose proof (pca_geo SP0 S1 FR lo G) as (M32 & SR & FM & GEO & SHF).
  assert (UFR : bv_unsigned (wz FR) = FR) by (apply unsigned_lit; lia).
  assert (STF : stk psegs m lo FR) by (exact (proj1 (stk_split psegs m lo FR SP0 ST ltac:(lia)))).
  assert (C8M : (S1 + 72) mod 8 = 0) by (Z.div_mod_to_equations; lia).
  pose proof rta_piece_proof as RP. unfold rta_piece_stmt in RP.
  pose proof (pca_shl SP0 S1 FR lo G (S1 + 72) 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SHC.
  pose proof (U_rt_plan_chain.piece_rng (firstn 3 rest)) as PR1.
  pose proof (U_rt_plan_chain.piece_rng (firstn 3 (skipn 3 rest))) as PR2.
  pose proof KA as (SC & _).
  (* first rt_piece: the step's in *)
  destruct (pca_move3 m P N rest DAT LEN HN) as (D3 & DR1 & LR1 & LF1).
  pose proof (pca_shl SP0 S1 FR lo G P 2 HP ltac:(lia) ltac:(lia)) as SHP.
  assert (AC3 : acc psegs m P (Z.min N 3)) by (eapply acc_sub; [exact AC| lia| lia]).
  eapply evt_cut.
  { apply (RP (wz ret1) (wz FR) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz (FR + 1072 + base + 24 * K)) (wz (shad FR)) (wz 0) (wz SHB) (wz (FR + 32))
             (wz (8 - K)) (wz 205) (wz tab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6 Fr fc m lo (S1 + 72) P N 65536
             (firstn 3 rest)); rewrite ?UFR; first [reflexivity| assumption| lia]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & MU1 & WM1 & MI1 & ST1 & CUR1).
  rewrite UFR in MU1, ST1.
  rewrite ret_pc_even by first [lia| assumption].
  (* the segment between: the step's in stored *)
  assert (SIN1 : rw_cells psegs m1 (FR + 1072 + base + 24 * K + -16) [C8 xin]).
  { eapply rw_cells_transport; [exact SIN| exact MU1| exact WM1| cbn [cells_size csize]; dj]. }
  eapply evt_cut.
  { apply (MID (wz ret1) (wz FR) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz 0) t3' t4' t5' t6' xin S1 FR K
             (FR + 1072 + base + 24 * K) (U_rt_piece.piece_val (firstn 3 rest) 65536) Fr fc m1);
      first [reflexivity| assumption| lia]. }
  intros ms2 (m2 & -> & VIN2 & MU2 & WM2 & MI2).
  assert (MU12 : munch [(FR - 48, FR); (S1 + 72, S1 + 88);
                        (FR + 1072 + base + 24 * K + -16, FR + 1072 + base + 24 * K + -8)] m m2).
  { eapply U_rt_plan_chain.munch_step; [eapply U_rt_plan_chain.munch_step; [exact (munch_refl _ m)| exact MU1| sfp]|
      exact MU2| sfp]. }
  assert (WL12 : Forall (fun iv => lo <= fst iv) [(FR - 48, FR); (S1 + 72, S1 + 88);
                        (FR + 1072 + base + 24 * K + -16, FR + 1072 + base + 24 * K + -8)])
    by (repeat constructor; cbn [fst]; lia).
  destruct (pca_low SP0 S1 FR lo m m2 _ G WL12 MU12 KA ZC) as ((SC2 & _) & ZC2).
  (* second rt_piece: the step's out *)
  assert (CUR2 : rw_cells psegs m2 (S1 + 72) [C8 (wz (P + Z.min N 3)); C8 (wz (N - Z.min N 3))]).
  { eapply rw_cells_transport; [exact CUR1| exact MU2| exact WM2| cbn [cells_size csize]; dj]. }
  assert (ST2 : stk psegs m2 lo FR) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| dj]).
  assert (AC1 : acc psegs m (P + Z.min N 3) (N - Z.min N 3)) by (eapply acc_sub; [exact AC| lia| lia]).
  destruct (pca_cur_xport SP0 S1 FR lo m m2 _ (P + Z.min N 3) (N - Z.min N 3) (skipn 3 rest) G WL12 MU12
              DR1 LR1 ltac:(lia) ltac:(lia) ltac:(lia) AC1) as [DR12 AC12].
  destruct (pca_move3 m2 (P + Z.min N 3) (N - Z.min N 3) (skipn 3 rest) DR12 LR1 ltac:(lia)) as (D3b & DR2 & LR2 & LF2).
  pose proof (pca_shl SP0 S1 FR lo G (P + Z.min N 3) 2 ltac:(lia) ltac:(lia) ltac:(lia)) as SHP2.
  assert (AC3b : acc psegs m2 (P + Z.min N 3) (Z.min (N - Z.min N 3) 3)) by (eapply acc_sub; [exact AC12| lia| lia]).
  eapply evt_cut.
  { apply (RP (wz ret2) (wz FR) gp tp t0' t1' t2' (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2' a3' a4' a5' a6' a7'
             (wz (FR + 1072 + base + 24 * K)) (wz (shad FR)) (wz 0) (wz SHB) (wz (FR + 32))
             (wz (8 - K)) (wz 205) (wz tab) (wz (FR + 448)) (wz FR) t3' t4' t5' t6' Fr fc m2 lo (S1 + 72)
             (P + Z.min N 3) (N - Z.min N 3) 65536 (firstn 3 (skipn 3 rest))); rewrite ?UFR;
      first [reflexivity| assumption| lia]. }
  intros ms3 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 &
              -> & MU3 & WM3 & MI3 & ST3 & CUR3).
  rewrite UFR in MU3, ST3.
  rewrite ret_pc_even by first [lia| assumption].
  apply evt_done.
  assert (WL3 : Forall (fun iv => lo <= fst iv) [(FR - 48, FR); (S1 + 72, S1 + 72 + 16)])
    by (repeat constructor; cbn [fst]; lia).
  assert (AC2 : acc psegs m2 (P + Z.min N 3 + Z.min (N - Z.min N 3) 3) (N - Z.min N 3 - Z.min (N - Z.min N 3) 3))
    by (eapply acc_sub; [exact AC12| lia| lia]).
  destruct (pca_cur_xport SP0 S1 FR lo m2 m3 _ (P + Z.min N 3 + Z.min (N - Z.min N 3) 3)
              (N - Z.min N 3 - Z.min (N - Z.min N 3) 3) (skipn 3 (skipn 3 rest)) G WL3 MU3
              DR2 LR2 ltac:(lia) ltac:(lia) ltac:(lia) AC2) as [DR3 AC3c].
  exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m3.
  split; [reflexivity|].
  split; [split; [exact CUR3|]; split; [exact DR3|]; split; [exact LR2|]; split; [lia|]; split; [lia|]; split; [lia|];
          exact AC3c|].
  split; [eapply rw_cells_transport; [exact VIN2| exact MU3| exact WM3| cbn [cells_size csize]; dj]|].
  split; [exact PR1|]. split; [exact PR2|].
  split; [eapply U_rt_plan_chain.munch_step; [exact MU12| exact MU3| sfp]|].
  split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM3]| exact MI3].
Qed.

(** ** 5. The deflate steps' loop head *)

(** Before step [K]'s first rt_piece: the registers as the segments leave them (sp = FR, s2 = &d[K].flush, s7 = 8 - K
    steps left), the cursor and the bytes it points at, the settings and the mode / nd cells from [c]'s prefix,
    steps [0, K) written and equal to the first [K] of [steps_of 8 dflush_of c3], the rest still to read from the
    cursor; the locals at S1; the writes since [m0] in [WRA]. *)
Definition dinvA (gp tp : word) (Fr : bvmap 5 word) (fc : bv 32) (SP0 S1 FR lo : Z) (m0 : mem) (c : list Z)
    (CD CE : Z) (K : nat) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte)
         (st : rt_settings) (mb bd : Z) (c3 : list Z) (done : list rt_step),
    ms = MS (mkR (wz lfa_ret_d1) (wz FR) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7
                 (wz (FR + 1072 + 64 + 24 * Z.of_nat K)) (wz (shad FR)) (wz 0) (wz SHB) (wz (FR + 32))
                 (wz (8 - Z.of_nat K)) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
            Fr (wz rta_piece_entry) fc None m (seg_rom psegs)
    /\ (K <= 7)%nat
    /\ curA m S1 lo P N rest /\ CD <= P /\ P + N = CE
    /\ U_rt_plan_chain.pfx c st mb bd c3
    /\ steps_of RT_STEPS dflush_of c3
       = (done ++ fst (steps_of (8 - K) dflush_of (map (fun b => bv_unsigned b) rest)),
          snd (steps_of (8 - K) dflush_of (map (fun b => bv_unsigned b) rest)))
    /\ length done = K
    /\ rw_cells psegs m (FR + 1072) (U_rt_settings_decode.settings_cells st)
    /\ rw_cells psegs m (FR + 1072 + 28) [C4 (wz (lf_fm mb)); C4 (wz (lf_fl mb)); C4 (wz (lf_n8 bd))]
    /\ (forall k, (0 <= k < K)%nat ->
          rw_cells psegs m (FR + 1072 + 48 + 24 * Z.of_nat k)
            (U_rt_plan_chain.step_cells (nth k done U_rt_plan_chain.dflt_step)))
    /\ rw_cells psegs m (S1 + 8) (locA FR)
    /\ munch (WRA S1 FR) m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

Lemma pca_d0 : forall (gp tp : word) Fr fc SP0 S1 FR lo (m0 : mem) c CD CE
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) P N rest st mb bd c3,
  curA m S1 lo P N rest -> CD <= P -> P + N = CE ->
  U_rt_plan_chain.pfx c st mb bd c3 -> c3 = map (fun b => bv_unsigned b) rest ->
  rw_cells psegs m (FR + 1072) (U_rt_settings_decode.settings_cells st) ->
  rw_cells psegs m (FR + 1072 + 28) [C4 (wz (lf_fm mb)); C4 (wz (lf_fl mb)); C4 (wz (lf_n8 bd))] ->
  rw_cells psegs m (S1 + 8) (locA FR) ->
  munch (WRA S1 FR) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
  dinvA gp tp Fr fc SP0 S1 FR lo m0 c CD CE 0
    (MS (mkR (wz lfa_ret_d1) (wz FR) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz (FR + 1072 + 64)) (wz (shad FR)) (wz 0) (wz SHB) (wz (FR + 32)) (wz 8) (wz 205)
             (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6) Fr (wz rta_piece_entry) fc None m (seg_rom psegs)).
Proof.
  intros until c3. intros CUR CDP CEP PF EC3 SET PL LOC MU WM MI.
  unfold dinvA. exists t0, t1, t2, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m, P, N, rest, st, mb, bd, c3, [].
  split; [cbn [Z.of_nat]; rewrite Z.mul_0_r, Z.add_0_r, Z.sub_0_r; reflexivity|].
  split; [lia|]. split; [exact CUR|]. split; [exact CDP|]. split; [exact CEP|]. split; [exact PF|].
  split; [subst c3; cbn [app Nat.sub]; unfold RT_STEPS; destruct (steps_of 8 dflush_of _); reflexivity|].
  split; [reflexivity|]. split; [exact SET|]. split; [exact PL|].
  split; [intros k Hk; lia|]. split; [exact LOC|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** the words at S1 the frame's set-up leaves: its first 56 bytes, the plan and frame pointers, the cursor, the
    alignment pad and the 192-byte save area *)
Lemma pca_top_split : forall m S1 pad jA l56 l64 l72 l80 jg sv,
  rw_cells psegs m S1 (lfa_top_mid pad jA l56 l64 l72 l80 jg sv) ->
  rw_cells psegs m S1 [CB 56 jA] /\ rw_cells psegs m (S1 + 56) [C8 l56; C8 l64]
  /\ rw_cells psegs m (S1 + 72) [C8 l72; C8 l80] /\ rw_cells psegs m (S1 + 88) (CB (Z.to_nat pad) jg :: sv).
Proof.
  intros m S1 pad jA l56 l64 l72 l80 jg sv H. unfold lfa_top_mid in H.
  change (CB 56 jA :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80 :: CB (Z.to_nat pad) jg :: sv)
    with ([CB 56 jA] ++ [C8 l56; C8 l64] ++ [C8 l72; C8 l80] ++ (CB (Z.to_nat pad) jg :: sv)) in H.
  apply rwc_app in H. destruct H as [H1 H]. apply rwc_app in H. destruct H as [H2 H]. apply rwc_app in H.
  destruct H as [H3 H4]. cbn [cells_size csize] in H2, H3, H4.
  split; [exact H1|]. split; [eapply rwc_eq; [exact H2| lia]|].
  split; [eapply rwc_eq; [exact H3| lia]| eapply rwc_eq; [exact H4| lia]].
Qed.

Lemma pca_stk_4c8 : forall (m : mem) lo hi A, stk psegs m lo hi -> lo <= A -> A + 32 <= hi ->
  exists a b c d : word, rw_cells psegs m A [C8 a; C8 b; C8 c; C8 d].
Proof.
  intros m lo hi A S H1 H2.
  destruct (pca_stk_c8 m lo hi A S ltac:(lia) ltac:(lia)) as [a Ha].
  destruct (pca_stk_c8 m lo hi (A + 8) S ltac:(lia) ltac:(lia)) as [b Hb].
  destruct (pca_stk_c8 m lo hi (A + 8 + 8) S ltac:(lia) ltac:(lia)) as [c Hc].
  destruct (pca_stk_c8 m lo hi (A + 8 + 8 + 8) S ltac:(lia) ltac:(lia)) as [d Hd].
  exists a, b, c, d. apply pca_c8_cons; [exact Ha|]. apply pca_c8_cons; [exact Hb|]. apply pca_c8_cons; [exact Hc|].
  exact Hd.
Qed.

Lemma pca_stk_6c8 : forall (m : mem) lo hi A, stk psegs m lo hi -> lo <= A -> A + 48 <= hi ->
  exists a b c d e f : word, rw_cells psegs m A [C8 a; C8 b; C8 c; C8 d; C8 e; C8 f].
Proof.
  intros m lo hi A S H1 H2.
  destruct (pca_stk_4c8 m lo hi A S ltac:(lia) ltac:(lia)) as (a & b & c & d & H4).
  destruct (pca_stk_c8 m lo hi (A + 32) S ltac:(lia) ltac:(lia)) as [e He].
  destruct (pca_stk_c8 m lo hi (A + 40) S ltac:(lia) ltac:(lia)) as [f Hf].
  exists a, b, c, d, e, f.
  change [C8 a; C8 b; C8 c; C8 d; C8 e; C8 f] with ([C8 a; C8 b; C8 c; C8 d] ++ [C8 e; C8 f]).
  eapply rwc_join; [exact H4| | cbn [cells_size csize]; reflexivity].
  apply pca_c8_cons; [eapply rwc_eq; [exact He| lia]| eapply rwc_eq; [exact Hf| lia]].
Qed.

Lemma pca_stk_3c4 : forall (m : mem) lo hi A, stk psegs m lo hi -> lo <= A -> A + 12 <= hi ->
  exists a b c : word, rw_cells psegs m A [C4 a; C4 b; C4 c].
Proof.
  intros m lo hi A S H1 H2.
  destruct (pca_stk_c4 m lo hi A S ltac:(lia) ltac:(lia)) as [a Ha].
  destruct (pca_stk_c4 m lo hi (A + 4) S ltac:(lia) ltac:(lia)) as [b Hb].
  destruct (pca_stk_c4 m lo hi (A + 4 + 4) S ltac:(lia) ltac:(lia)) as [c Hc].
  exists a, b, c. apply pca_c4_cons; [exact Ha|]. apply pca_c4_cons; [exact Hb|]. exact Hc.
Qed.

(** the ten words at S1 + 8 the mode segments read: six of the frame, the plan and frame pointers, the
    cursor *)
Lemma pca_loc8 : forall (m : mem) S1 x8 x16 x24 x32 x40 x48 l56 l64 cs,
  rw_cells psegs m (S1 + 8) [C8 x8; C8 x16; C8 x24; C8 x32; C8 x40; C8 x48] ->
  rw_cells psegs m (S1 + 56) [C8 l56; C8 l64] -> rw_cells psegs m (S1 + 72) cs ->
  rw_cells psegs m (S1 + 8) ([C8 x8; C8 x16; C8 x24; C8 x32; C8 x40; C8 x48] ++ [C8 l56; C8 l64] ++ cs).
Proof.
  intros m S1 x8 x16 x24 x32 x40 x48 l56 l64 cs H1 H2 H3.
  eapply rwc_join; [exact H1| | cbn [cells_size csize]; reflexivity].
  eapply rwc_join; [eapply rwc_eq; [exact H2| lia]| | cbn [cells_size csize]; reflexivity].
  eapply rwc_eq; [exact H3| lia].
Qed.

(** the locals and the cursor the mode segments leave, apart *)
Lemma pca_loc_split : forall (m : mem) S1 FR (P N : Z),
  rw_cells psegs m (S1 + 8) [C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416));
                             C8 (wz (FR + 480)); C8 (wz (FR + 1072 + 48)); C8 (wz (FR + 1072)); C8 (wz FR);
                             C8 (wz P); C8 (wz N)] ->
  rw_cells psegs m (S1 + 8) (locA FR) /\ rw_cells psegs m (S1 + 72) [C8 (wz P); C8 (wz N)].
Proof.
  intros m S1 FR P N H. change [C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416));
                             C8 (wz (FR + 480)); C8 (wz (FR + 1072 + 48)); C8 (wz (FR + 1072)); C8 (wz FR);
                             C8 (wz P); C8 (wz N)] with (locA FR ++ [C8 (wz P); C8 (wz N)]) in H.
  apply rwc_app in H. destruct H as [H1 H2]. split; [exact H1|]. eapply rwc_eq; [exact H2|].
  unfold locA. cbn [cells_size csize]. lia.
Qed.

(** ** 6. The prefix: rt_settings_decode and the mode / nd bytes, to the deflate steps' loop head *)

Theorem pca_prefix : forall (gp tp t0 t1 t2 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word)
    (fc : bv 32) (SP0 S1 FR lo D SZ : Z) (m : mem) (bs jf jA jg : list byte) (sv : list cell),
  rta_settings_decode_stmt ->
  pgeoA SP0 S1 FR lo -> 0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> acc psegs m D SZ ->
  stk psegs m lo SP0 -> kA m -> zshR psegs m (S1 + 72) 2 -> zshR psegs m (FR + 1072) 54 ->
  rw_cells psegs m FR ([C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)] ++ [CB 1544 jf]) ->
  rw_cells psegs m S1 (lfa_top_mid (SP0 - 192 - S1) jA (wz (FR + 1072)) (wz FR) (wz D) (wz SZ) jg sv) ->
  mem_inv psegs m ->
  evt psegs (dinvA gp tp Fr fc SP0 S1 FR lo m (map (fun b => bv_unsigned b) bs) D (D + SZ) 0)
    (MS (mkR (wz lfa_ret_sd) (wz FR) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz (FR + 1072)) (wz (-13))
             (wz lfa_entry_pc) (wz (-15)) a5 a6 a7 (wz SZ) (wz (shad FR)) (wz 0) (wz SHB) (wz D) s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz rta_settings_decode_entry) fc None m (seg_rom psegs)).
Proof.
  intros until sv. intros SD G HD HSZ HDL DAT LEN AC ST KA ZC ZP FRH TM MI.
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & _).
  pose proof (pca_geo SP0 S1 FR lo G) as (M32 & SR & FM & GEO & SHF).
  pose proof KA as (SC & TB). pose proof TB as (T1 & T2 & T3).
  assert (UFR : bv_unsigned (wz FR) = FR) by (apply unsigned_lit; lia).
  assert (STF : stk psegs m lo FR) by (exact (proj1 (stk_split psegs m lo FR SP0 ST ltac:(lia)))).
  destruct (pca_top_split m S1 _ _ _ _ _ _ _ _ TM) as (T24 & T56 & TC & TR).
  (* the plan's settings slot, from the frame's block *)
  assert (FB : rw_cells psegs m (FR + 24) [CB 1544 jf]).
  { apply rwc_app in FRH. destruct FRH as [_ H]. eapply rwc_eq; [exact H| cbn [cells_size csize]; lia]. }
  pose proof (rwc_cut m (FR + 24) 1544 jf 1048 28 FB ltac:(lia)) as FS.
  replace (FR + 24 + Z.of_nat 1048) with (FR + 1072) in FS by lia.
  (* rt_settings_decode *)
  unfold rta_settings_decode_stmt in SD.
  destruct (pca_roc_split m D bs 6 DAT) as [DAT6 DATR].
  rewrite length_firstn in DATR.
  assert (L6 : length (firstn 6 bs) = Z.to_nat (Z.min SZ 6)) by (rewrite length_firstn; lia).
  assert (AC6 : acc psegs m D (Z.min SZ 6)) by (eapply acc_sub; [exact AC| lia| lia]).
  assert (ACS0 : acc psegs m (FR + 1072) (8 * Z.of_nat 54)).
  { apply acc_zero_run; [Z.div_mod_to_equations; lia| lia| exact ZP]. }
  change (8 * Z.of_nat 54) with 432 in ACS0.
  assert (ACS : acc psegs m (FR + 1072) 28) by (eapply acc_sub; [exact ACS0| lia| lia]).
  assert (C8M : (S1 + 72) mod 8 = 0) by (Z.div_mod_to_equations; lia).
  pose proof (pca_shl SP0 S1 FR lo G (S1 + 72) 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SHC.
  pose proof (pca_shl SP0 S1 FR lo G D 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SHD.
  pose proof (pca_shl SP0 S1 FR lo G (FR + 1072) 4 ltac:(lia) ltac:(lia) ltac:(lia)) as SHS.
  assert (STB : rta_strategy_table + 8 * 3 < SP0).
  { unfold rta_strategy_table. unfold rta_shadow_dyn in DYN. lia. }
  pose proof (pca_shl SP0 S1 FR lo G rta_strategy_table 3 ltac:(unfold rta_strategy_table; lia) ltac:(lia) STB) as SHT.
  eapply evt_cut.
  { apply (SD (wz lfa_ret_sd) (wz FR) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz (FR + 1072)) (wz (-13))
             (wz lfa_entry_pc) (wz (-15)) a5 a6 a7 (wz SZ) (wz (shad FR)) (wz 0) (wz SHB) (wz D) s7 s8 s9 s10 (wz FR) t3 t4 t5 t6
             Fr fc m lo (S1 + 72) (FR + 1072) D SZ (firstn 6 bs) (firstn 28 (skipn 1048 jf)));
      rewrite ?UFR; first [reflexivity| assumption| lia]. }
  intros ms2 (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 &
              -> & MU2 & WM2 & MI2 & ST2 & CUR2 & SET2).
  rewrite UFR in MU2, ST2.
  rewrite ret_pc_even by (unfold lfa_ret_sd; first [lia| reflexivity]).
  destruct (U_rt_plan_chain.sd_cut bs) as [SDF SDS]. rewrite SDF in SET2.
  assert (WL2 : Forall (fun iv => lo <= fst iv) [(FR - 16, FR); (S1 + 72, S1 + 72 + 16); (FR + 1072, FR + 1072 + 28)])
    by (repeat constructor; cbn [fst]; lia).
  assert (ACR : acc psegs m (D + Z.min SZ 6) (SZ - Z.min SZ 6)) by (eapply acc_sub; [exact AC| lia| lia]).
  replace (D + Z.of_nat (Init.Nat.min 6 (length bs))) with (D + Z.min SZ 6) in DATR by lia.
  assert (LBR : length (skipn 6 bs) = Z.to_nat (SZ - Z.min SZ 6)) by (rewrite length_skipn; lia).
  destruct (pca_cur_xport SP0 S1 FR lo m m2 _ (D + Z.min SZ 6) (SZ - Z.min SZ 6) (skipn 6 bs) G WL2 MU2
              DATR LBR ltac:(lia) ltac:(lia) ltac:(lia) ACR) as [DATR2 ACR2].
  destruct (pca_low SP0 S1 FR lo m m2 _ G WL2 MU2 KA ZC) as (KA2 & ZC2).
  pose proof (pca_stk_wmono m m2 lo SP0 ST WM2) as STS2.
  assert (T56b : rw_cells psegs m2 (S1 + 56) [C8 (wz (FR + 1072)); C8 (wz FR)])
    by (eapply rw_cells_transport; [exact T56| exact MU2| exact WM2| cbn [cells_size csize]; dj]).
  destruct (pca_stk_6c8 m2 lo SP0 (S1 + 8) STS2 ltac:(lia) ltac:(lia)) as (x8 & x16 & x24 & x32 & x40 & x48 & X4).
  destruct (pca_stk_3c4 m2 lo SP0 (FR + 1072 + 28) STS2 ltac:(lia) ltac:(lia)) as (x0 & x1 & x2 & XM).
  pose proof (pca_loc8 m2 S1 x8 x16 x24 x32 x40 x48 _ _ _ X4 T56b CUR2) as LOC2.
  set (P1 := D + Z.min SZ 6) in *.
  set (N1 := SZ - Z.min SZ 6) in *.
  assert (EP1 : P1 = D + Z.min SZ 6) by reflexivity.
  assert (EN1 : N1 = SZ - Z.min SZ 6) by reflexivity.
  pose proof (pca_shl SP0 S1 FR lo G P1 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SHP1.
  assert (PF0 : forall c1, snd (settings_decode (map (fun b => bv_unsigned b) bs)) = c1 ->
            settings_decode (map (fun b => bv_unsigned b) bs)
            = (fst (settings_decode (map (fun b => bv_unsigned b) bs)), c1)).
  { intros c1 <-. destruct (settings_decode _); reflexivity. }
  assert (CASES : 2 <= N1 \/ N1 = 1 \/ N1 = 0) by lia.
  destruct CASES as [C2|[C1|C0]].
  - (* two or more bytes left: the mode byte and nd *)
    destruct (skipn 6 bs) as [|b0 [|b1 rest]] eqn:EB1; rewrite ?EB1 in LBR, DATR2, SDS; cbn [length] in LBR; try lia.
    pose proof lfa_s2b_proof as S2. unfold lfa_s2b_stmt in S2.
    destruct (pca_ro_c1 m2 P1 b0 (b1 :: rest) DATR2) as [RB0 DR1].
    destruct (pca_ro_c1 m2 (P1 + 1) b1 rest DR1) as [RB1 DR2'].
    assert (DR2 : ro_cells psegs m2 (P1 + 2) (map C1 rest)) by (eapply roc_eq; [exact DR2'| lia]).
    assert (RB01 : ro_cells psegs m2 P1 [C1 b0; C1 b1]).
    { change [C1 b0; C1 b1] with ([C1 b0] ++ [C1 b1]). apply roc_app. split; [exact RB0| exact RB1]. }
    assert (A2 : acc psegs m2 P1 2) by (eapply acc_sub; [exact ACR2| lia| lia]).
    eapply evt_cut.
    { apply (S2 (wz lfa_ret_sd) (wz FR) gp tp t0' t1' t2' (wz SP0) a0' a1' a2' a3' a4' a5' a6' a7' (wz SZ) (wz 0)
               (wz D) s7 s8 s9 s10 t3' t4' t5' t6' x0 x1 x2 x8 x16 x24 x32 x40 x48 b0 b1 S1 FR P1 N1 Fr fc m2);
        first [exact LOC2| assumption| lia| apart_lo lo]. }
    intros ms3 (a3s & m3 & -> & LOC3 & PL3 & MU3 & WM3 & MI3).
    apply evt_done.
    destruct (pca_loc_split m3 S1 FR (P1 + 2) (N1 - 2) LOC3) as [LOC CUR3].
    assert (WL3 : Forall (fun iv => lo <= fst iv) [(FR + 1072 + 28, FR + 1072 + 40); (S1 + 8, S1 + 88)])
      by (repeat constructor; cbn [fst]; lia).
    destruct (pca_cur_xport SP0 S1 FR lo m2 m3 _ (P1 + 2) (N1 - 2) rest G WL3 MU3 DR2 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(eapply acc_sub; [exact ACR2| lia| lia])) as [DR3 AC3].
    apply pca_d0 with (P := P1 + 2) (N := N1 - 2) (rest := rest) (mb := bv_unsigned b0) (bd := bv_unsigned b1)
                      (st := fst (settings_decode (map (fun b => bv_unsigned b) bs)))
                      (c3 := map (fun b => bv_unsigned b) rest).
    + split; [exact CUR3|]. split; [exact DR3|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia| exact AC3].
    + lia.
    + lia.
    + exists (snd (settings_decode (map (fun b => bv_unsigned b) bs))), (bv_unsigned b1 :: map (fun b => bv_unsigned b) rest).
      split; [apply PF0; reflexivity|]. rewrite SDS. split; reflexivity.
    + reflexivity.
    + eapply rw_cells_transport; [exact SET2| exact MU3| exact WM3| cbn [U_rt_settings_decode.settings_cells cells_size csize]; dj].
    + exact PL3.
    + exact LOC.
    + eapply U_rt_plan_chain.munch_step; [eapply U_rt_plan_chain.munch_step; [exact (munch_refl _ m)| exact MU2| sfpw]|
        exact MU3| sfpw].
    + eapply wmono_trans; eauto.
    + exact MI3.
  - (* one byte left: the mode byte; nd = 1 *)
    destruct (skipn 6 bs) as [|b0 [|b1 rest]] eqn:EB1; rewrite ?EB1 in LBR, DATR2, SDS; cbn [length] in LBR; try lia.
    pose proof lfa_s2a_proof as S2. unfold lfa_s2a_stmt in S2.
    destruct (pca_ro_c1 m2 P1 b0 [] DATR2) as [RB0 _].
    assert (A1 : acc psegs m2 P1 1) by (eapply acc_sub; [exact ACR2| lia| lia]).
    eapply evt_cut.
    { apply (S2 (wz lfa_ret_sd) (wz FR) gp tp t0' t1' t2' (wz SP0) a0' a1' a2' a3' a4' a5' a6' a7' (wz SZ) (wz 0)
               (wz D) s7 s8 s9 s10 t3' t4' t5' t6' x0 x1 x2 x8 x16 x24 x32 x40 x48 b0 S1 FR P1 N1 Fr fc m2);
        first [exact LOC2| assumption| lia| apart_lo lo]. }
    intros ms3 (a3s & m3 & -> & LOC3 & PL3 & MU3 & WM3 & MI3).
    apply evt_done.
    destruct (pca_loc_split m3 S1 FR (P1 + 1) (N1 - 1) LOC3) as [LOC CUR3].
    apply pca_d0 with (P := P1 + 1) (N := 0) (rest := []) (mb := bv_unsigned b0) (bd := 0) (c3 := [])
                      (st := fst (settings_decode (map (fun b => bv_unsigned b) bs))).
    + replace (N1 - 1) with 0 in CUR3 by lia.
      split; [exact CUR3|]. split; [apply pca_roc_nil; lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [lia|]. intros i Hi. lia.
    + lia.
    + lia.
    + exists (snd (settings_decode (map (fun b => bv_unsigned b) bs))), [].
      split; [apply PF0; reflexivity|]. rewrite SDS. split; reflexivity.
    + reflexivity.
    + eapply rw_cells_transport; [exact SET2| exact MU3| exact WM3| cbn [U_rt_settings_decode.settings_cells cells_size csize]; dj].
    + exact PL3.
    + exact LOC.
    + eapply U_rt_plan_chain.munch_step; [eapply U_rt_plan_chain.munch_step; [exact (munch_refl _ m)| exact MU2| sfpw]|
        exact MU3| sfpw].
    + eapply wmono_trans; eauto.
    + exact MI3.
  - (* no byte left: file_mode = finish_last = 0, nd = 1 *)
    destruct (skipn 6 bs) as [|b0 rest] eqn:EB1; rewrite ?EB1 in LBR, DATR2, SDS; cbn [length] in LBR; try lia.
    pose proof lfa_s2z_proof as S2. unfold lfa_s2z_stmt in S2.
    eapply evt_cut.
    { apply (S2 (wz lfa_ret_sd) (wz FR) gp tp t0' t1' t2' (wz SP0) a0' a1' a2' a3' a4' a5' a6' a7' (wz SZ) (wz 0)
               (wz D) s7 s8 s9 s10 t3' t4' t5' t6' x0 x1 x2 x8 x16 x24 x32 x40 x48 S1 FR P1 N1 Fr fc m2);
        first [exact LOC2| assumption| lia]. }
    intros ms3 (m3 & -> & LOC3 & PL3 & MU3 & WM3 & MI3).
    apply evt_done.
    destruct (pca_loc_split m3 S1 FR P1 N1 LOC3) as [LOC CUR3].
    apply pca_d0 with (P := P1) (N := 0) (rest := []) (mb := 0) (bd := 0) (c3 := [])
                      (st := fst (settings_decode (map (fun b => bv_unsigned b) bs))).
    + rewrite C0 in CUR3.
      split; [exact CUR3|]. split; [apply pca_roc_nil; lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [lia|]. intros i Hi. lia.
    + lia.
    + lia.
    + exists (snd (settings_decode (map (fun b => bv_unsigned b) bs))), [].
      split; [apply PF0; reflexivity|]. rewrite SDS. split; reflexivity.
    + reflexivity.
    + eapply rw_cells_transport; [exact SET2| exact MU3| exact WM3| cbn [U_rt_settings_decode.settings_cells cells_size csize]; dj].
    + exact PL3.
    + exact LOC.
    + eapply U_rt_plan_chain.munch_step; [eapply U_rt_plan_chain.munch_step; [exact (munch_refl _ m)| exact MU2| sfpw]|
        exact MU3| sfpw].
    + eapply wmono_trans; eauto.
    + exact MI3.
Qed.

(** ** 7. Round the deflate steps' loop *)

Lemma pca_step_cells : forall (m : mem) A v1 v2 fl,
  rw_cells psegs m A [C8 (wz v1)] -> rw_cells psegs m (A + 8) [C8 (wz v2); C4 (wz fl)] ->
  rw_cells psegs m A (U_rt_plan_chain.step_cells (mkStep v1 v2 fl)).
Proof.
  intros m A v1 v2 fl H1 H2. unfold U_rt_plan_chain.step_cells. cbn [st_in st_out st_flush].
  apply pca_c8_cons; [exact H1| exact H2].
Qed.

Ltac szdj := try unfold U_rt_plan_chain.step_cells; try unfold locA;
  cbn [U_rt_settings_decode.settings_cells cells_size csize]; dj.
Ltac xpt H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| szdj].
Ltac xpt2 H MU WM MU' WM' := eapply rw_cells_transport; [xpt H MU WM| exact MU'| exact WM'| szdj].

Theorem pca_dloop : forall (gp tp : word) Fr fc SP0 S1 FR lo (m0 : mem) c CD CE (K : nat) ms,
  pgeoA SP0 S1 FR lo -> stk psegs m0 lo SP0 -> kA m0 -> zshR psegs m0 (S1 + 72) 2 ->
  (K < 7)%nat ->
  dinvA gp tp Fr fc SP0 S1 FR lo m0 c CD CE K ms ->
  evt psegs (dinvA gp tp Fr fc SP0 S1 FR lo m0 c CD CE (S K)) ms.
Proof.
  intros until ms. intros G ST0 KA0 ZC0 HK INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   done & -> & HK7 & CUR & CDP & CEP & PF & STEPS & LD & SET & PL & DONE & LOC & MU & WM & MI).
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & _).
  pose proof (pca_geo SP0 S1 FR lo G) as (M32 & SR & FM & GEO & SHF).
  destruct (pca_fix SP0 S1 FR lo m0 m G ST0 KA0 ZC0 MU WM) as (ST & KA & ZC).
  pose proof CUR as (CUR0 & DAT & LEN & HP & HN & HPN & AC).
  set (Kz := Z.of_nat K) in *.
  assert (EKz : Kz = Z.of_nat K) by reflexivity.
  destruct (pca_stk_slot m lo SP0 (FR + 1072 + 48 + 24 * Kz) ST ltac:(lia) ltac:(lia)) as (xin & xout & xfl & SIN & SOUT).
  eapply evt_cut.
  { apply (pca_two lfa_ret_d1 lfa_ret_d2 lfa_dtab 64 pca_mid_d ltac:(unfold lfa_ret_d1; lia) ltac:(reflexivity)
             ltac:(unfold lfa_ret_d2; lia) ltac:(reflexivity) ltac:(lia) gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc
             SP0 S1 FR lo Kz P N m rest xin G ltac:(lia) CUR ST KA ZC); [eapply rwc_eq; [exact SIN| lia]| exact MI]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & CUR1 & VIN1 & PR1 & PR2 & MU1 & WM1 & MI1).
  set (V1 := U_rt_piece.piece_val (firstn 3 rest) 65536) in *.
  set (V2 := U_rt_piece.piece_val (firstn 3 (skipn 3 rest)) 65536) in *.
  set (P2 := P + Z.min N 3 + Z.min (N - Z.min N 3) 3) in *.
  set (N2 := N - Z.min N 3 - Z.min (N - Z.min N 3) 3) in *.
  assert (EP2 : P2 = P + Z.min N 3 + Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (EN2 : N2 = N - Z.min N 3 - Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (W1L : Forall (fun iv => lo <= fst iv) [(FR - 48, FR); (S1 + 72, S1 + 88);
                  (FR + 1072 + 64 + 24 * Kz + -16, FR + 1072 + 64 + 24 * Kz + -8)])
    by (repeat constructor; cbn [fst]; lia).
  destruct (pca_low SP0 S1 FR lo m m1 _ G W1L MU1 KA ZC) as ((SC1 & TB1) & ZC1).
  pose proof TB1 as (_ & T2 & _).
  assert (SOUT1 : rw_cells psegs m1 (FR + 1072 + 64 + 24 * Kz + -8) [C8 xout; C4 xfl])
    by (eapply rw_cells_transport; [eapply rwc_eq; [exact SOUT| lia]| exact MU1| exact WM1| cbn [cells_size csize]; dj]).
  pose proof CUR1 as (CURC1 & DAT1 & LEN1 & HP1 & HN1 & HPN1 & AC1).
  replace (8 - K)%nat with (S (7 - K)) in STEPS by lia.
  rewrite U_rt_plan_chain.steps_step in STEPS.
  assert (MUm1 : munch (WRA S1 FR) m0 m1) by (eapply U_rt_plan_chain.munch_step; [exact MU| exact MU1| sfpw]).
  assert (CASES : 1 <= N2 \/ N2 = 0) by lia.
  destruct CASES as [C1|C0].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; [lia|].
    pose proof lfa_s4l_proof as S4. unfold lfa_s4l_stmt in S4.
    destruct (pca_ro_c1 m1 P2 b rest3 DAT1) as [RB DR3].
    pose proof (pca_shl0 SP0 S1 FR lo G P2 ltac:(lia)) as SHP2.
    pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)) as B5.
    pose proof (pca_shl_img SP0 S1 FR lo G (lfa_dtab + 4 * (bv_unsigned b mod 5)) 3 ltac:(unfold lfa_dtab; lia) ltac:(lia)
                  ltac:(unfold lfa_dtab, rta_shadow_dyn; lia)) as SHT.
    eapply evt_cut.
    { apply (S4 (wz lfa_ret_d2) (wz FR) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz 0) t3' t4' t5' t6' xout xfl b
               S1 FR Kz (FR + 1072 + 64 + 24 * Kz) V2 P2 N2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lo lo| (eapply acc_sub; [exact AC1| lia| lia])|
               (eapply acc_sub; [exact T2| unfold lfa_dtab, rta_dflush_tbl; lia| unfold lfa_dtab, rta_dflush_tbl; lia])]. }
    intros ms2 (a2s & a3s & m2 & -> & CUR2 & FL2 & MU2 & WM2 & MI2).
    apply evt_done. unfold dinvA.
    assert (W2L : Forall (fun iv => lo <= fst iv) [(S1 + 72, S1 + 88);
                    (FR + 1072 + 64 + 24 * Kz + -8, FR + 1072 + 64 + 24 * Kz + 4)])
      by (repeat constructor; cbn [fst]; lia).
    destruct (pca_cur_xport SP0 S1 FR lo m1 m2 _ (P2 + 1) (N2 - 1) rest3 G W2L MU2 DR3 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(eapply acc_sub; [exact AC1| lia| lia])) as [DR4 AC4].
    exists t0', t1', t2', a2s, a3s, a4', a5', a6', a7', t3', t4', t5', t6', m2, (P2 + 1), (N2 - 1), rest3, st, mb, bd, c3,
      (done ++ [mkStep V1 V2 (dflush_of (bv_unsigned b))]).
    rewrite Nat2Z.inj_succ. unfold Z.succ. fold Kz.
    split; [replace (FR + 1072 + 64 + 24 * (Kz + 1)) with (FR + 1072 + 64 + 24 * Kz + 24) by lia;
            replace (8 - (Kz + 1)) with (7 - Kz) by lia; reflexivity|].
    split; [lia|].
    split; [split; [exact CUR2|]; split; [exact DR4|]; split; [lia|]; split; [lia|]; split; [lia|]; split; [lia| exact AC4]|].
    split; [lia|]. split; [lia|]. split; [exact PF|].
    split; [rewrite STEPS; cbn [rd8 map fst snd]; rewrite <- app_assoc; reflexivity|].
    split; [rewrite length_app; cbn [length]; lia|].
    split; [xpt2 SET MU1 WM1 MU2 WM2|].
    split; [xpt2 PL MU1 WM1 MU2 WM2|].
    split.
    { intros k Hk. destruct (Nat.eq_dec k K) as [->|NE].
      - rewrite (U_rt_plan_chain.nth_snoc done _ U_rt_plan_chain.dflt_step K LD). fold Kz.
        rewrite U_rt_plan_chain.dflush_lf. apply pca_step_cells.
        + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN1| lia]| exact MU2| exact WM2| cbn [cells_size csize]; dj].
        + eapply rwc_eq; [exact FL2| lia].
      - rewrite app_nth1 by lia. xpt2 (DONE k ltac:(lia)) MU1 WM1 MU2 WM2. }
    split; [xpt2 LOC MU1 WM1 MU2 WM2|].
    split; [eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpw]|].
    split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2]| exact MI2].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; [|lia].
    pose proof lfa_s4lz_proof as S4. unfold lfa_s4lz_stmt in S4.
    rewrite C0 in CURC1.
    pose proof (pca_shl_img SP0 S1 FR lo G lfa_dtab 3 ltac:(unfold lfa_dtab; lia) ltac:(lia) ltac:(unfold lfa_dtab, rta_shadow_dyn; lia))
      as SHT.
    eapply evt_cut.
    { apply (S4 (wz lfa_ret_d2) (wz FR) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz 0) t3' t4' t5' t6' xout xfl
               S1 FR Kz (FR + 1072 + 64 + 24 * Kz) V2 P2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lo lo|
               (eapply acc_sub; [exact T2| unfold lfa_dtab, rta_dflush_tbl; lia| unfold lfa_dtab, rta_dflush_tbl; lia])]. }
    intros ms2 (a2s & m2 & -> & FL2 & MU2 & WM2 & MI2).
    apply evt_done. unfold dinvA.
    exists t0', t1', t2', a2s, (wz (FR + 448)), a4', a5', a6', a7', t3', t4', t5', t6', m2, P2, 0, [], st, mb, bd, c3,
      (done ++ [mkStep V1 V2 (dflush_of 0)]).
    rewrite Nat2Z.inj_succ. unfold Z.succ. fold Kz.
    split; [replace (FR + 1072 + 64 + 24 * (Kz + 1)) with (FR + 1072 + 64 + 24 * Kz + 24) by lia;
            replace (8 - (Kz + 1)) with (7 - Kz) by lia; reflexivity|].
    split; [lia|].
    split; [split; [eapply rw_cells_transport; [exact CURC1| exact MU2| exact WM2| cbn [cells_size csize]; dj]|];
            split; [apply pca_roc_nil; lia|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; split; [lia|];
            intros i Hi; lia|].
    split; [lia|]. split; [lia|]. split; [exact PF|].
    split; [rewrite STEPS; cbn [rd8 map fst snd]; rewrite <- app_assoc; reflexivity|].
    split; [rewrite length_app; cbn [length]; lia|].
    split; [xpt2 SET MU1 WM1 MU2 WM2|].
    split; [xpt2 PL MU1 WM1 MU2 WM2|].
    split.
    { intros k Hk. destruct (Nat.eq_dec k K) as [->|NE].
      - rewrite (U_rt_plan_chain.nth_snoc done _ U_rt_plan_chain.dflt_step K LD). fold Kz.
        change (dflush_of 0) with 0. apply pca_step_cells.
        + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN1| lia]| exact MU2| exact WM2| cbn [cells_size csize]; dj].
        + eapply rwc_eq; [exact FL2| lia].
      - rewrite app_nth1 by lia. xpt2 (DONE k ltac:(lia)) MU1 WM1 MU2 WM2. }
    split; [xpt2 LOC MU1 WM1 MU2 WM2|].
    split; [eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpw]|].
    split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2]| exact MI2].
Qed.

(** ** 8. The inflate steps' loop head *)

Definition iinvA (gp tp : word) (Fr : bvmap 5 word) (fc : bv 32) (SP0 S1 FR lo : Z) (m0 : mem) (c : list Z)
    (CD CE : Z) (J : nat) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte)
         (st : rt_settings) (mb bd : Z) (c3 : list Z) (ds : list rt_step) (c4 : list Z) (bi : Z) (c5 : list Z)
         (done : list rt_step),
    ms = MS (mkR (wz lfa_ret_i1) (wz FR) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7
                 (wz (FR + 1072 + 256 + 24 * Z.of_nat J)) (wz (shad FR)) (wz 0) (wz SHB) (wz (FR + 32))
                 (wz (8 - Z.of_nat J)) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
            Fr (wz rta_piece_entry) fc None m (seg_rom psegs)
    /\ (J <= 7)%nat
    /\ curA m S1 lo P N rest /\ CD <= P /\ P + N = CE
    /\ U_rt_plan_chain.pfx c st mb bd c3
    /\ steps_of RT_STEPS dflush_of c3 = (ds, c4) /\ rd8 c4 = (bi, c5)
    /\ steps_of RT_STEPS iflush_of c5
       = (done ++ fst (steps_of (8 - J) iflush_of (map (fun b => bv_unsigned b) rest)),
          snd (steps_of (8 - J) iflush_of (map (fun b => bv_unsigned b) rest)))
    /\ length done = J
    /\ rw_cells psegs m (FR + 1072) (U_rt_settings_decode.settings_cells st)
    /\ rw_cells psegs m (FR + 1072 + 28) [C4 (wz (lf_fm mb)); C4 (wz (lf_fl mb)); C4 (wz (lf_n8 bd))]
    /\ rw_cells psegs m (FR + 1072 + 40) [C4 (wz (lf_n8 bi))]
    /\ (forall k, (0 <= k < 8)%nat ->
          rw_cells psegs m (FR + 1072 + 48 + 24 * Z.of_nat k)
            (U_rt_plan_chain.step_cells (nth k ds U_rt_plan_chain.dflt_step)))
    /\ (forall k, (0 <= k < J)%nat ->
          rw_cells psegs m (FR + 1072 + 240 + 24 * Z.of_nat k)
            (U_rt_plan_chain.step_cells (nth k done U_rt_plan_chain.dflt_step)))
    /\ rw_cells psegs m (S1 + 8) (locA FR)
    /\ munch (WRA S1 FR) m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

Lemma pca_i0 : forall (gp tp : word) Fr fc SP0 S1 FR lo (m0 : mem) c CD CE
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) P N rest st mb bd c3 ds c4 bi c5,
  curA m S1 lo P N rest -> CD <= P -> P + N = CE ->
  U_rt_plan_chain.pfx c st mb bd c3 -> steps_of RT_STEPS dflush_of c3 = (ds, c4) -> rd8 c4 = (bi, c5) ->
  c5 = map (fun b => bv_unsigned b) rest ->
  rw_cells psegs m (FR + 1072) (U_rt_settings_decode.settings_cells st) ->
  rw_cells psegs m (FR + 1072 + 28) [C4 (wz (lf_fm mb)); C4 (wz (lf_fl mb)); C4 (wz (lf_n8 bd))] ->
  rw_cells psegs m (FR + 1072 + 40) [C4 (wz (lf_n8 bi))] ->
  (forall k, (0 <= k < 8)%nat ->
     rw_cells psegs m (FR + 1072 + 48 + 24 * Z.of_nat k) (U_rt_plan_chain.step_cells (nth k ds U_rt_plan_chain.dflt_step))) ->
  rw_cells psegs m (S1 + 8) (locA FR) ->
  munch (WRA S1 FR) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
  iinvA gp tp Fr fc SP0 S1 FR lo m0 c CD CE 0
    (MS (mkR (wz lfa_ret_i1) (wz FR) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7
             (wz (FR + 1072 + 256)) (wz (shad FR)) (wz 0) (wz SHB) (wz (FR + 32)) (wz 8) (wz 205)
             (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6) Fr (wz rta_piece_entry) fc None m (seg_rom psegs)).
Proof.
  intros until c5. intros CUR CDP CEP PF DS RI EC5 SET PL NI DD LOC MU WM MI.
  unfold iinvA. exists t0, t1, t2, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m, P, N, rest, st, mb, bd, c3, ds, c4, bi, c5, [].
  split; [cbn [Z.of_nat]; rewrite Z.mul_0_r, Z.add_0_r, Z.sub_0_r; reflexivity|].
  split; [lia|]. split; [exact CUR|]. split; [exact CDP|]. split; [exact CEP|]. split; [exact PF|].
  split; [exact DS|]. split; [exact RI|].
  split; [subst c5; cbn [app Nat.sub]; unfold RT_STEPS; destruct (steps_of 8 iflush_of _); reflexivity|].
  split; [reflexivity|]. split; [exact SET|]. split; [exact PL|]. split; [exact NI|]. split; [exact DD|].
  split; [intros k Hk; lia|]. split; [exact LOC|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

Lemma pca_apart_all : forall (R W : list (Z * Z)),
  Forall (fun r => Forall (fun w => fst r + snd r <= fst w \/ fst w + snd w <= fst r) W) R -> lfa_apart R W.
Proof.
  intros R W H r w Hr Hw. rewrite Forall_forall in H. specialize (H r Hr). rewrite Forall_forall in H. exact (H w Hw).
Qed.

Ltac apart_lia :=
  let r := fresh "r" in let w := fresh "w" in let Hr := fresh "Hr" in let Hw := fresh "Hw" in
  intros r w Hr Hw; cbn [In] in Hr, Hw;
  repeat match type of Hr with _ \/ _ => destruct Hr as [Hr|Hr] end;
  repeat match type of Hw with _ \/ _ => destruct Hw as [Hw|Hw] end;
  try contradiction; subst r w; cbn [fst snd]; lia.

(** the plan pointer at S1 + 56, among the locals *)
Lemma pca_loc56 : forall (m : mem) S1 FR, rw_cells psegs m (S1 + 8) (locA FR) ->
  ro_cells psegs m (S1 + 56) [C8 (wz (FR + 1072))].
Proof.
  intros m S1 FR H. unfold locA in H.
  change [C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416)); C8 (wz (FR + 480));
          C8 (wz (FR + 1072 + 48)); C8 (wz (FR + 1072)); C8 (wz FR)]
    with ([C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416)); C8 (wz (FR + 480));
           C8 (wz (FR + 1072 + 48))] ++ [C8 (wz (FR + 1072))] ++ [C8 (wz FR)])
    in H.
  apply rwc_app in H. destruct H as [_ H]. apply rwc_app in H. destruct H as [[H _] _].
  eapply roc_eq; [exact H| cbn [cells_size csize]; lia].
Qed.

(** ** 9. The last deflate step and ni: on to the inflate steps' loop *)

Theorem pca_dlast : forall (gp tp : word) Fr fc SP0 S1 FR lo (m0 : mem) c CD CE ms,
  pgeoA SP0 S1 FR lo -> stk psegs m0 lo SP0 -> kA m0 -> zshR psegs m0 (S1 + 72) 2 ->
  dinvA gp tp Fr fc SP0 S1 FR lo m0 c CD CE 7 ms ->
  evt psegs (iinvA gp tp Fr fc SP0 S1 FR lo m0 c CD CE 0) ms.
Proof.
  intros until ms. intros G ST0 KA0 ZC0 INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   done & -> & HK7 & CUR & CDP & CEP & PF & STEPS & LD & SET & PL & DONE & LOC & MU & WM & MI).
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & _).
  pose proof (pca_geo SP0 S1 FR lo G) as (M32 & SR & FM & GEO & SHF).
  destruct (pca_fix SP0 S1 FR lo m0 m G ST0 KA0 ZC0 MU WM) as (ST & KA & ZC).
  pose proof CUR as (CUR0 & DAT & LEN & HP & HN & HPN & AC).
  change (Z.of_nat 7) with 7 in *.
  destruct (pca_stk_slot m lo SP0 (FR + 1072 + 48 + 24 * 7) ST ltac:(lia) ltac:(lia)) as (xin & xout & xfl & SIN & SOUT).
  eapply evt_cut.
  { apply (pca_two lfa_ret_d1 lfa_ret_d2 lfa_dtab 64 pca_mid_d ltac:(unfold lfa_ret_d1; lia) ltac:(reflexivity)
             ltac:(unfold lfa_ret_d2; lia) ltac:(reflexivity) ltac:(lia) gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc
             SP0 S1 FR lo 7 P N m rest xin G ltac:(lia) CUR ST KA ZC); [eapply rwc_eq; [exact SIN| lia]| exact MI]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & CUR1 & VIN1 & PR1 & PR2 & MU1 & WM1 & MI1).
  set (V1 := U_rt_piece.piece_val (firstn 3 rest) 65536) in *.
  set (V2 := U_rt_piece.piece_val (firstn 3 (skipn 3 rest)) 65536) in *.
  set (P2 := P + Z.min N 3 + Z.min (N - Z.min N 3) 3) in *.
  set (N2 := N - Z.min N 3 - Z.min (N - Z.min N 3) 3) in *.
  assert (EP2 : P2 = P + Z.min N 3 + Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (EN2 : N2 = N - Z.min N 3 - Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (W1L : Forall (fun iv => lo <= fst iv) [(FR - 48, FR); (S1 + 72, S1 + 88);
                  (FR + 1072 + 64 + 24 * 7 + -16, FR + 1072 + 64 + 24 * 7 + -8)])
    by (repeat constructor; cbn [fst]; lia).
  destruct (pca_low SP0 S1 FR lo m m1 _ G W1L MU1 KA ZC) as ((SC1 & TB1) & ZC1).
  pose proof TB1 as (_ & T2 & _).
  pose proof (pca_stk_wmono m m1 lo SP0 ST WM1) as ST1.
  assert (SOUT1 : rw_cells psegs m1 (FR + 1072 + 64 + 24 * 7 + -8) [C8 xout; C4 xfl])
    by (eapply rw_cells_transport; [eapply rwc_eq; [exact SOUT| lia]| exact MU1| exact WM1| cbn [cells_size csize]; dj]).
  destruct (pca_stk_c4 m1 lo SP0 (FR + 1072 + 40) ST1 ltac:(lia) ltac:(lia)) as [xni NI1].
  assert (L56 : ro_cells psegs m1 (S1 + 56) [C8 (wz (FR + 1072))]).
  { pose proof (pca_loc56 m S1 FR LOC) as H. eapply ro_cells_transport; [exact H| exact MU1| cbn [cells_size csize]; dj]. }
  pose proof CUR1 as (CURC1 & DAT1 & LEN1 & HP1 & HN1 & HPN1 & AC1).
  change (8 - 7)%nat with 1%nat in STEPS.
  rewrite U_rt_plan_chain.steps_step in STEPS. cbn [steps_of fst snd] in STEPS.
  assert (MUm1 : munch (WRA S1 FR) m0 m1) by (eapply U_rt_plan_chain.munch_step; [exact MU| exact MU1| sfpw]).
  assert (DD7 : forall (ds : list rt_step) (fl : Z) (m2 : mem),
            ds = done ++ [mkStep V1 V2 fl] ->
            rw_cells psegs m2 (FR + 1072 + 64 + 24 * 7 + -8) [C8 (wz V2); C4 (wz fl)] ->
            munch [(S1 + 72, S1 + 88); (FR + 1072 + 64 + 24 * 7 + -8, FR + 1072 + 64 + 24 * 7 + 4);
                   (FR + 1072 + 40, FR + 1072 + 44)] m1 m2 -> wmono psegs m1 m2 ->
            forall k, (0 <= k < 8)%nat ->
              rw_cells psegs m2 (FR + 1072 + 48 + 24 * Z.of_nat k)
                (U_rt_plan_chain.step_cells (nth k ds U_rt_plan_chain.dflt_step))).
  { intros ds fl m2 -> FL2 MU2 WM2 k Hk. destruct (Nat.eq_dec k 7) as [->|NE].
    - rewrite (U_rt_plan_chain.nth_snoc done _ U_rt_plan_chain.dflt_step 7 LD). change (Z.of_nat 7) with 7.
      apply pca_step_cells.
      + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN1| lia]| exact MU2| exact WM2| cbn [cells_size csize]; dj].
      + eapply rwc_eq; [exact FL2| lia].
    - rewrite app_nth1 by lia. xpt2 (DONE k ltac:(lia)) MU1 WM1 MU2 WM2. }
  assert (CASES : 2 <= N2 \/ N2 = 1 \/ N2 = 0) by lia.
  destruct CASES as [C2|[C1|C0]].
  - (* two or more bytes left: the flush byte and ni *)
    destruct (skipn 3 (skipn 3 rest)) as [|b [|b' rest4]] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; try lia.
    cbn [rd8 map fst snd] in STEPS.
    pose proof lfa_s4i2_proof as S4. unfold lfa_s4i2_stmt in S4.
    destruct (pca_ro_c1 m1 P2 b (b' :: rest4) DAT1) as [RB DR3].
    destruct (pca_ro_c1 m1 (P2 + 1) b' rest4 DR3) as [RB' DR4'].
    assert (RBB : ro_cells psegs m1 P2 [C1 b; C1 b']).
    { change [C1 b; C1 b'] with ([C1 b] ++ [C1 b']). apply roc_app. split; [exact RB| exact RB']. }
    pose proof (pca_shl SP0 S1 FR lo G P2 1 ltac:(lia) ltac:(lia) ltac:(lia)) as SHP2.
    pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)) as B5.
    pose proof (pca_shl_img SP0 S1 FR lo G (lfa_dtab + 4 * (bv_unsigned b mod 5)) 3 ltac:(unfold lfa_dtab; lia) ltac:(lia)
                  ltac:(unfold lfa_dtab, rta_shadow_dyn; lia)) as SHT.
    eapply evt_cut.
    { apply (S4 (wz lfa_ret_d2) (wz FR) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz 0) t3' t4' t5' t6' xout xfl xni
               b b' S1 FR (FR + 1072 + 64 + 24 * 7) V2 P2 N2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lia| (eapply acc_sub; [exact AC1| lia| lia])|
               (eapply acc_sub; [exact T2| unfold lfa_dtab, rta_dflush_tbl; lia| unfold lfa_dtab, rta_dflush_tbl; lia])]. }
    intros ms2 (a2s & a3s & m2 & -> & CUR2 & FL2 & NI2 & MU2 & WM2 & MI2).
    apply evt_done.
    assert (DR4 : ro_cells psegs m1 (P2 + 2) (map C1 rest4)) by (eapply roc_eq; [exact DR4'| lia]).
    assert (W2L : Forall (fun iv => lo <= fst iv) [(S1 + 72, S1 + 88);
                    (FR + 1072 + 64 + 24 * 7 + -8, FR + 1072 + 64 + 24 * 7 + 4); (FR + 1072 + 40, FR + 1072 + 44)])
      by (repeat constructor; cbn [fst]; lia).
    destruct (pca_cur_xport SP0 S1 FR lo m1 m2 _ (P2 + 2) (N2 - 2) rest4 G W2L MU2 DR4 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(eapply acc_sub; [exact AC1| lia| lia])) as [DR5 AC5].
    apply pca_i0 with (P := P2 + 2) (N := N2 - 2) (rest := rest4) (st := st) (mb := mb) (bd := bd) (c3 := c3)
      (ds := done ++ [mkStep V1 V2 (dflush_of (bv_unsigned b))])
      (c4 := bv_unsigned b' :: map (fun b => bv_unsigned b) rest4) (bi := bv_unsigned b')
      (c5 := map (fun b => bv_unsigned b) rest4).
    + split; [exact CUR2|]. split; [exact DR5|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia| exact AC5].
    + lia.
    + lia.
    + exact PF.
    + rewrite STEPS. reflexivity.
    + reflexivity.
    + reflexivity.
    + xpt2 SET MU1 WM1 MU2 WM2.
    + xpt2 PL MU1 WM1 MU2 WM2.
    + eapply rwc_eq; [exact NI2| lia].
    + apply (DD7 _ (dflush_of (bv_unsigned b)) m2 eq_refl); [rewrite U_rt_plan_chain.dflush_lf; exact FL2| exact MU2| exact WM2].
    + xpt2 LOC MU1 WM1 MU2 WM2.
    + eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpw].
    + eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2].
    + exact MI2.
  - (* one byte left: the flush byte; ni = 1 *)
    destruct (skipn 3 (skipn 3 rest)) as [|b [|b' rest4]] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; try lia.
    cbn [rd8 map fst snd] in STEPS.
    pose proof lfa_s4i1_proof as S4. unfold lfa_s4i1_stmt in S4.
    destruct (pca_ro_c1 m1 P2 b [] DAT1) as [RB _].
    rewrite C1 in CURC1.
    pose proof (pca_shl0 SP0 S1 FR lo G P2 ltac:(lia)) as SHP2.
    pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)) as B5.
    pose proof (pca_shl_img SP0 S1 FR lo G (lfa_dtab + 4 * (bv_unsigned b mod 5)) 3 ltac:(unfold lfa_dtab; lia) ltac:(lia)
                  ltac:(unfold lfa_dtab, rta_shadow_dyn; lia)) as SHT.
    eapply evt_cut.
    { apply (S4 (wz lfa_ret_d2) (wz FR) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz 0) t3' t4' t5' t6' xout xfl xni
               b S1 FR (FR + 1072 + 64 + 24 * 7) V2 P2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lia| (eapply acc_sub; [exact AC1| lia| lia])|
               (eapply acc_sub; [exact T2| unfold lfa_dtab, rta_dflush_tbl; lia| unfold lfa_dtab, rta_dflush_tbl; lia])]. }
    intros ms2 (a2s & a3s & m2 & -> & CUR2 & FL2 & NI2 & MU2 & WM2 & MI2).
    apply evt_done.
    apply pca_i0 with (P := P2 + 1) (N := 0) (rest := []) (st := st) (mb := mb) (bd := bd) (c3 := c3)
      (ds := done ++ [mkStep V1 V2 (dflush_of (bv_unsigned b))]) (c4 := []) (bi := 0) (c5 := []).
    + split; [exact CUR2|]. split; [apply pca_roc_nil; lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [lia|]. intros i Hi. lia.
    + lia.
    + lia.
    + exact PF.
    + rewrite STEPS. reflexivity.
    + reflexivity.
    + reflexivity.
    + xpt2 SET MU1 WM1 MU2 WM2.
    + xpt2 PL MU1 WM1 MU2 WM2.
    + eapply rwc_eq; [exact NI2| lia].
    + apply (DD7 _ (dflush_of (bv_unsigned b)) m2 eq_refl); [rewrite U_rt_plan_chain.dflush_lf; exact FL2| exact MU2| exact WM2].
    + xpt2 LOC MU1 WM1 MU2 WM2.
    + eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpw].
    + eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2].
    + exact MI2.
  - (* no byte left: flush 0, ni = 1 *)
    destruct (skipn 3 (skipn 3 rest)) as [|b rest4] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; try lia.
    cbn [rd8 map fst snd] in STEPS.
    pose proof lfa_s4iz_proof as S4. unfold lfa_s4iz_stmt in S4.
    rewrite C0 in CURC1.
    pose proof (pca_shl_img SP0 S1 FR lo G lfa_dtab 3 ltac:(unfold lfa_dtab; lia) ltac:(lia) ltac:(unfold lfa_dtab, rta_shadow_dyn; lia))
      as SHT.
    eapply evt_cut.
    { apply (S4 (wz lfa_ret_d2) (wz FR) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz 0) t3' t4' t5' t6' xout xfl xni
               S1 FR (FR + 1072 + 64 + 24 * 7) V2 P2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lia|
               (eapply acc_sub; [exact T2| unfold lfa_dtab, rta_dflush_tbl; lia| unfold lfa_dtab, rta_dflush_tbl; lia])]. }
    intros ms2 (a2s & m2 & -> & FL2 & NI2 & MU2 & WM2 & MI2).
    apply evt_done.
    apply pca_i0 with (P := P2) (N := 0) (rest := []) (st := st) (mb := mb) (bd := bd) (c3 := c3)
      (ds := done ++ [mkStep V1 V2 (dflush_of 0)]) (c4 := []) (bi := 0) (c5 := []).
    + split; [eapply rw_cells_transport; [exact CURC1| exact MU2| exact WM2| cbn [cells_size csize]; dj]|].
      split; [apply pca_roc_nil; lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [lia|]. intros i Hi. lia.
    + lia.
    + lia.
    + exact PF.
    + rewrite STEPS. reflexivity.
    + reflexivity.
    + reflexivity.
    + xpt2 SET MU1 WM1 MU2 WM2.
    + xpt2 PL MU1 WM1 MU2 WM2.
    + eapply rwc_eq; [exact NI2| lia].
    + apply (DD7 _ 0 m2 eq_refl); [exact FL2| eapply munch_weaken; [| exact MU2]; sfp| exact WM2].
    + xpt2 LOC MU1 WM1 MU2 WM2.
    + eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpw].
    + eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2].
    + exact MI2.
Qed.

(** ** 10. Round the inflate steps' loop *)

Theorem pca_iloop : forall (gp tp : word) Fr fc SP0 S1 FR lo (m0 : mem) c CD CE (J : nat) ms,
  pgeoA SP0 S1 FR lo -> stk psegs m0 lo SP0 -> kA m0 -> zshR psegs m0 (S1 + 72) 2 ->
  (J < 7)%nat ->
  iinvA gp tp Fr fc SP0 S1 FR lo m0 c CD CE J ms ->
  evt psegs (iinvA gp tp Fr fc SP0 S1 FR lo m0 c CD CE (S J)) ms.
Proof.
  intros until ms. intros G ST0 KA0 ZC0 HJ INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   ds & c4 & bi & c5 & done & -> & HJ7 & CUR & CDP & CEP & PF & DS & RI & STEPS & LD & SET & PL & NI &
                   DD & DONE & LOC & MU & WM & MI).
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & _).
  pose proof (pca_geo SP0 S1 FR lo G) as (M32 & SR & FM & GEO & SHF).
  destruct (pca_fix SP0 S1 FR lo m0 m G ST0 KA0 ZC0 MU WM) as (ST & KA & ZC).
  pose proof CUR as (CUR0 & DAT & LEN & HP & HN & HPN & AC).
  set (Jz := Z.of_nat J) in *.
  assert (EJz : Jz = Z.of_nat J) by reflexivity.
  destruct (pca_stk_slot m lo SP0 (FR + 1072 + 240 + 24 * Jz) ST ltac:(lia) ltac:(lia)) as (xin & xout & xfl & SIN & SOUT).
  eapply evt_cut.
  { apply (pca_two lfa_ret_i1 lfa_ret_i2 lfa_itab 256 pca_mid_i ltac:(unfold lfa_ret_i1; lia) ltac:(reflexivity)
             ltac:(unfold lfa_ret_i2; lia) ltac:(reflexivity) ltac:(lia) gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc
             SP0 S1 FR lo Jz P N m rest xin G ltac:(lia) CUR ST KA ZC); [eapply rwc_eq; [exact SIN| lia]| exact MI]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & CUR1 & VIN1 & PR1 & PR2 & MU1 & WM1 & MI1).
  set (V1 := U_rt_piece.piece_val (firstn 3 rest) 65536) in *.
  set (V2 := U_rt_piece.piece_val (firstn 3 (skipn 3 rest)) 65536) in *.
  set (P2 := P + Z.min N 3 + Z.min (N - Z.min N 3) 3) in *.
  set (N2 := N - Z.min N 3 - Z.min (N - Z.min N 3) 3) in *.
  assert (EP2 : P2 = P + Z.min N 3 + Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (EN2 : N2 = N - Z.min N 3 - Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (W1L : Forall (fun iv => lo <= fst iv) [(FR - 48, FR); (S1 + 72, S1 + 88);
                  (FR + 1072 + 256 + 24 * Jz + -16, FR + 1072 + 256 + 24 * Jz + -8)])
    by (repeat constructor; cbn [fst]; lia).
  destruct (pca_low SP0 S1 FR lo m m1 _ G W1L MU1 KA ZC) as ((SC1 & TB1) & ZC1).
  pose proof TB1 as (_ & _ & T3).
  assert (SOUT1 : rw_cells psegs m1 (FR + 1072 + 256 + 24 * Jz + -8) [C8 xout; C4 xfl])
    by (eapply rw_cells_transport; [eapply rwc_eq; [exact SOUT| lia]| exact MU1| exact WM1| cbn [cells_size csize]; dj]).
  pose proof CUR1 as (CURC1 & DAT1 & LEN1 & HP1 & HN1 & HPN1 & AC1).
  replace (8 - J)%nat with (S (7 - J)) in STEPS by lia.
  rewrite U_rt_plan_chain.steps_step in STEPS.
  assert (MUm1 : munch (WRA S1 FR) m0 m1) by (eapply U_rt_plan_chain.munch_step; [exact MU| exact MU1| sfpw]).
  assert (CASES : 1 <= N2 \/ N2 = 0) by lia.
  destruct CASES as [C1|C0].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; [lia|].
    pose proof lfa_s6l_proof as S6. unfold lfa_s6l_stmt in S6.
    destruct (pca_ro_c1 m1 P2 b rest3 DAT1) as [RB DR3].
    pose proof (pca_shl0 SP0 S1 FR lo G P2 ltac:(lia)) as SHP2.
    pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)) as B5.
    pose proof (pca_shl_img SP0 S1 FR lo G (lfa_itab + 4 * (bv_unsigned b mod 5)) 3 ltac:(unfold lfa_itab; lia) ltac:(lia)
                  ltac:(unfold lfa_itab, rta_shadow_dyn; lia)) as SHT.
    eapply evt_cut.
    { apply (S6 (wz lfa_ret_i2) (wz FR) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz 0) t3' t4' t5' t6' xout xfl b
               S1 FR Jz (FR + 1072 + 256 + 24 * Jz) V2 P2 N2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lo lo| (eapply acc_sub; [exact AC1| lia| lia])|
               (eapply acc_sub; [exact T3| unfold lfa_itab, rta_iflush_tbl; lia| unfold lfa_itab, rta_iflush_tbl; lia])]. }
    intros ms2 (a2s & a3s & m2 & -> & CUR2 & FL2 & MU2 & WM2 & MI2).
    apply evt_done. unfold iinvA.
    assert (W2L : Forall (fun iv => lo <= fst iv) [(S1 + 72, S1 + 88);
                    (FR + 1072 + 256 + 24 * Jz + -8, FR + 1072 + 256 + 24 * Jz + 4)])
      by (repeat constructor; cbn [fst]; lia).
    destruct (pca_cur_xport SP0 S1 FR lo m1 m2 _ (P2 + 1) (N2 - 1) rest3 G W2L MU2 DR3 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(eapply acc_sub; [exact AC1| lia| lia])) as [DR4 AC4].
    exists t0', t1', t2', a2s, a3s, a4', a5', a6', a7', t3', t4', t5', t6', m2, (P2 + 1), (N2 - 1), rest3, st, mb, bd, c3,
      ds, c4, bi, c5, (done ++ [mkStep V1 V2 (iflush_of (bv_unsigned b))]).
    rewrite Nat2Z.inj_succ. unfold Z.succ. fold Jz.
    split; [replace (FR + 1072 + 256 + 24 * (Jz + 1)) with (FR + 1072 + 256 + 24 * Jz + 24) by lia;
            replace (8 - (Jz + 1)) with (7 - Jz) by lia; reflexivity|].
    split; [lia|].
    split; [split; [exact CUR2|]; split; [exact DR4|]; split; [lia|]; split; [lia|]; split; [lia|]; split; [lia| exact AC4]|].
    split; [lia|]. split; [lia|]. split; [exact PF|]. split; [exact DS|]. split; [exact RI|].
    split; [rewrite STEPS; cbn [rd8 map fst snd]; rewrite <- app_assoc; reflexivity|].
    split; [rewrite length_app; cbn [length]; lia|].
    split; [xpt2 SET MU1 WM1 MU2 WM2|].
    split; [xpt2 PL MU1 WM1 MU2 WM2|].
    split; [xpt2 NI MU1 WM1 MU2 WM2|].
    split; [intros k Hk; xpt2 (DD k Hk) MU1 WM1 MU2 WM2|].
    split.
    { intros k Hk. destruct (Nat.eq_dec k J) as [->|NE].
      - rewrite (U_rt_plan_chain.nth_snoc done _ U_rt_plan_chain.dflt_step J LD). fold Jz.
        rewrite U_rt_plan_chain.iflush_lf. apply pca_step_cells.
        + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN1| lia]| exact MU2| exact WM2| cbn [cells_size csize]; dj].
        + eapply rwc_eq; [exact FL2| lia].
      - rewrite app_nth1 by lia. xpt2 (DONE k ltac:(lia)) MU1 WM1 MU2 WM2. }
    split; [xpt2 LOC MU1 WM1 MU2 WM2|].
    split; [eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpw]|].
    split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2]| exact MI2].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; [|lia].
    pose proof lfa_s6lz_proof as S6. unfold lfa_s6lz_stmt in S6.
    rewrite C0 in CURC1.
    pose proof (pca_shl_img SP0 S1 FR lo G lfa_itab 3 ltac:(unfold lfa_itab; lia) ltac:(lia) ltac:(unfold lfa_itab, rta_shadow_dyn; lia))
      as SHT.
    eapply evt_cut.
    { apply (S6 (wz lfa_ret_i2) (wz FR) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz 0) t3' t4' t5' t6' xout xfl
               S1 FR Jz (FR + 1072 + 256 + 24 * Jz) V2 P2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lo lo|
               (eapply acc_sub; [exact T3| unfold lfa_itab, rta_iflush_tbl; lia| unfold lfa_itab, rta_iflush_tbl; lia])]. }
    intros ms2 (a2s & m2 & -> & FL2 & MU2 & WM2 & MI2).
    apply evt_done. unfold iinvA.
    exists t0', t1', t2', a2s, a3', a4', a5', a6', a7', t3', t4', t5', t6', m2, P2, 0, [], st, mb, bd, c3,
      ds, c4, bi, c5, (done ++ [mkStep V1 V2 (iflush_of 0)]).
    rewrite Nat2Z.inj_succ. unfold Z.succ. fold Jz.
    split; [replace (FR + 1072 + 256 + 24 * (Jz + 1)) with (FR + 1072 + 256 + 24 * Jz + 24) by lia;
            replace (8 - (Jz + 1)) with (7 - Jz) by lia; reflexivity|].
    split; [lia|].
    split; [split; [eapply rw_cells_transport; [exact CURC1| exact MU2| exact WM2| cbn [cells_size csize]; dj]|];
            split; [apply pca_roc_nil; lia|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; split; [lia|];
            intros i Hi; lia|].
    split; [lia|]. split; [lia|]. split; [exact PF|]. split; [exact DS|]. split; [exact RI|].
    split; [rewrite STEPS; cbn [rd8 map fst snd]; rewrite <- app_assoc; reflexivity|].
    split; [rewrite length_app; cbn [length]; lia|].
    split; [xpt2 SET MU1 WM1 MU2 WM2|].
    split; [xpt2 PL MU1 WM1 MU2 WM2|].
    split; [xpt2 NI MU1 WM1 MU2 WM2|].
    split; [intros k Hk; xpt2 (DD k Hk) MU1 WM1 MU2 WM2|].
    split.
    { intros k Hk. destruct (Nat.eq_dec k J) as [->|NE].
      - rewrite (U_rt_plan_chain.nth_snoc done _ U_rt_plan_chain.dflt_step J LD). fold Jz.
        change (iflush_of 0) with 0. apply pca_step_cells.
        + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN1| lia]| exact MU2| exact WM2| cbn [cells_size csize]; dj].
        + eapply rwc_eq; [exact FL2| lia].
      - rewrite app_nth1 by lia. xpt2 (DONE k ltac:(lia)) MU1 WM1 MU2 WM2. }
    split; [xpt2 LOC MU1 WM1 MU2 WM2|].
    split; [eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpw]|].
    split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2]| exact MI2].
Qed.

(** ** 11. The last inflate step: on to the mode dispatch *)

(** At the mode dispatch (lfa_dispatch        ): the frame holds [plan_decode c]'s plan, the cursor its rest; the
    locals at S1; the writes since [m0] in [WRA] *)
Definition dpostA (gp tp : word) (Fr : bvmap 5 word) (fc : bv 32) (SP0 S1 FR lo : Z) (m0 : mem) (c : list Z)
    (CD CE : Z) (ms : machine_state) : Prop :=
  exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte)
         (pl : rt_plan),
    ms = MS (mkR ra (wz FR) gp tp t0 t1 t2 (wz SP0) (wz S1) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz 0)
                 (wz SHB) (wz (FR + 32)) s7 s8 s9 (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
            Fr (wz lfa_dispatch) fc None m (seg_rom psegs)
    /\ plan_decode c = (pl, map (fun b => bv_unsigned b) rest)
    /\ curA m S1 lo P N rest /\ CD <= P /\ P + N = CE
    /\ plan_cellsA m (FR + 1072) pl
    /\ rw_cells psegs m (S1 + 8) (locA FR)
    /\ munch (WRA S1 FR) m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

Theorem pca_ilast : forall (gp tp : word) Fr fc SP0 S1 FR lo (m0 : mem) c CD CE ms,
  pgeoA SP0 S1 FR lo -> stk psegs m0 lo SP0 -> kA m0 -> zshR psegs m0 (S1 + 72) 2 ->
  iinvA gp tp Fr fc SP0 S1 FR lo m0 c CD CE 7 ms ->
  evt psegs (dpostA gp tp Fr fc SP0 S1 FR lo m0 c CD CE) ms.
Proof.
  intros until ms. intros G ST0 KA0 ZC0 INV.
  destruct INV as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & P & N & rest & st & mb & bd & c3 &
                   ds & c4 & bi & c5 & done & -> & HJ7 & CUR & CDP & CEP & PF & DS & RI & STEPS & LD & SET & PL & NI &
                   DD & DONE & LOC & MU & WM & MI).
  pose proof G as (ES1 & EFR & LO0 & LOS & SPB & DYN & _).
  pose proof (pca_geo SP0 S1 FR lo G) as (M32 & SR & FM & GEO & SHF).
  destruct (pca_fix SP0 S1 FR lo m0 m G ST0 KA0 ZC0 MU WM) as (ST & KA & ZC).
  pose proof CUR as (CUR0 & DAT & LEN & HP & HN & HPN & AC).
  rewrite U_rt_plan_chain.fm_odd, U_rt_plan_chain.fl_odd, U_rt_plan_chain.n8_nat in PL.
  rewrite U_rt_plan_chain.n8_nat in NI.
  change (Z.of_nat 7) with 7 in *.
  destruct (pca_stk_slot m lo SP0 (FR + 1072 + 240 + 24 * 7) ST ltac:(lia) ltac:(lia)) as (xin & xout & xfl & SIN & SOUT).
  eapply evt_cut.
  { apply (pca_two lfa_ret_i1 lfa_ret_i2 lfa_itab 256 pca_mid_i ltac:(unfold lfa_ret_i1; lia) ltac:(reflexivity)
             ltac:(unfold lfa_ret_i2; lia) ltac:(reflexivity) ltac:(lia) gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc
             SP0 S1 FR lo 7 P N m rest xin G ltac:(lia) CUR ST KA ZC); [eapply rwc_eq; [exact SIN| lia]| exact MI]. }
  intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & CUR1 & VIN1 & PR1 & PR2 & MU1 & WM1 & MI1).
  set (V1 := U_rt_piece.piece_val (firstn 3 rest) 65536) in *.
  set (V2 := U_rt_piece.piece_val (firstn 3 (skipn 3 rest)) 65536) in *.
  set (P2 := P + Z.min N 3 + Z.min (N - Z.min N 3) 3) in *.
  set (N2 := N - Z.min N 3 - Z.min (N - Z.min N 3) 3) in *.
  assert (EP2 : P2 = P + Z.min N 3 + Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (EN2 : N2 = N - Z.min N 3 - Z.min (N - Z.min N 3) 3) by reflexivity.
  assert (W1L : Forall (fun iv => lo <= fst iv) [(FR - 48, FR); (S1 + 72, S1 + 88);
                  (FR + 1072 + 256 + 24 * 7 + -16, FR + 1072 + 256 + 24 * 7 + -8)])
    by (repeat constructor; cbn [fst]; lia).
  destruct (pca_low SP0 S1 FR lo m m1 _ G W1L MU1 KA ZC) as ((SC1 & TB1) & ZC1).
  pose proof TB1 as (_ & _ & T3).
  assert (SOUT1 : rw_cells psegs m1 (FR + 1072 + 256 + 24 * 7 + -8) [C8 xout; C4 xfl])
    by (eapply rw_cells_transport; [eapply rwc_eq; [exact SOUT| lia]| exact MU1| exact WM1| cbn [cells_size csize]; dj]).
  pose proof CUR1 as (CURC1 & DAT1 & LEN1 & HP1 & HN1 & HPN1 & AC1).
  change (8 - 7)%nat with 1%nat in STEPS.
  rewrite U_rt_plan_chain.steps_step in STEPS. cbn [steps_of fst snd] in STEPS.
  assert (MUm1 : munch (WRA S1 FR) m0 m1) by (eapply U_rt_plan_chain.munch_step; [exact MU| exact MU1| sfpw]).
  (* the plan's cells after the last step's out / flush store *)
  assert (PC : forall (fl : Z) (m2 : mem),
            rw_cells psegs m2 (FR + 1072 + 256 + 24 * 7 + -8) [C8 (wz V2); C4 (wz fl)] ->
            munch [(S1 + 72, S1 + 88); (FR + 1072 + 256 + 24 * 7 + -8, FR + 1072 + 256 + 24 * 7 + 4)] m1 m2 ->
            wmono psegs m1 m2 ->
            plan_cellsA m2 (FR + 1072)
              (mkPlan st (Z.odd mb) (Z.odd (Z.shiftr mb 1)) (S (Z.to_nat (bd mod 8))) ds (S (Z.to_nat (bi mod 8)))
                      (done ++ [mkStep V1 V2 fl]))).
  { intros fl m2 FL2 MU2 WM2. unfold plan_cellsA. cbn [p_set p_file p_finlast p_nd p_ni p_d p_i].
    split; [xpt2 SET MU1 WM1 MU2 WM2|].
    split; [xpt2 PL MU1 WM1 MU2 WM2|].
    split; [xpt2 NI MU1 WM1 MU2 WM2|].
    split; [intros k Hk; xpt2 (DD k Hk) MU1 WM1 MU2 WM2|].
    intros k Hk. destruct (Nat.eq_dec k 7) as [->|NE].
    - rewrite (U_rt_plan_chain.nth_snoc done _ U_rt_plan_chain.dflt_step 7 LD). change (Z.of_nat 7) with 7.
      apply pca_step_cells.
      + eapply rw_cells_transport; [eapply rwc_eq; [exact VIN1| lia]| exact MU2| exact WM2| cbn [cells_size csize]; dj].
      + eapply rwc_eq; [exact FL2| lia].
    - rewrite app_nth1 by lia. xpt2 (DONE k ltac:(lia)) MU1 WM1 MU2 WM2. }
  assert (CASES : 1 <= N2 \/ N2 = 0) by lia.
  destruct CASES as [C1|C0].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; [lia|].
    cbn [rd8 map fst snd] in STEPS.
    pose proof lfa_s6x_proof as S6. unfold lfa_s6x_stmt in S6.
    destruct (pca_ro_c1 m1 P2 b rest3 DAT1) as [RB DR3].
    pose proof (pca_shl0 SP0 S1 FR lo G P2 ltac:(lia)) as SHP2.
    pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)) as B5.
    pose proof (pca_shl_img SP0 S1 FR lo G (lfa_itab + 4 * (bv_unsigned b mod 5)) 3 ltac:(unfold lfa_itab; lia) ltac:(lia)
                  ltac:(unfold lfa_itab, rta_shadow_dyn; lia)) as SHT.
    eapply evt_cut.
    { apply (S6 (wz lfa_ret_i2) (wz FR) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz 0) t3' t4' t5' t6' xout xfl b
               S1 FR (FR + 1072 + 256 + 24 * 7) V2 P2 N2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lo lo| (eapply acc_sub; [exact AC1| lia| lia])|
               (eapply acc_sub; [exact T3| unfold lfa_itab, rta_iflush_tbl; lia| unfold lfa_itab, rta_iflush_tbl; lia])]. }
    intros ms2 (a0s & a1s & a2s & a3s & m2 & -> & CUR2 & FL2 & MU2 & WM2 & MI2).
    apply evt_done. unfold dpostA.
    assert (W2L : Forall (fun iv => lo <= fst iv) [(S1 + 72, S1 + 88);
                    (FR + 1072 + 256 + 24 * 7 + -8, FR + 1072 + 256 + 24 * 7 + 4)])
      by (repeat constructor; cbn [fst]; lia).
    destruct (pca_cur_xport SP0 S1 FR lo m1 m2 _ (P2 + 1) (N2 - 1) rest3 G W2L MU2 DR3 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(eapply acc_sub; [exact AC1| lia| lia])) as [DR4 AC4].
    exists (wz lfa_ret_i2), t0', t1', t2', a0s, a1s, a2s, a3s, a4', a5', a6', a7', (wz (FR + 1072 + 256 + 24 * 7 + 24)),
      (wz 0), (wz 205), (wz lfa_itab), t3', t4', t5', t6', m2, (P2 + 1), (N2 - 1), rest3,
      (mkPlan st (Z.odd mb) (Z.odd (Z.shiftr mb 1)) (S (Z.to_nat (bd mod 8))) ds (S (Z.to_nat (bi mod 8)))
              (done ++ [mkStep V1 V2 (iflush_of (bv_unsigned b))])).
    split; [reflexivity|].
    split; [eapply U_rt_plan_chain.plan_of; [exact PF| exact DS| exact RI| exact STEPS]|].
    split; [split; [exact CUR2|]; split; [exact DR4|]; split; [lia|]; split; [lia|]; split; [lia|]; split; [lia| exact AC4]|].
    split; [lia|]. split; [lia|].
    split; [apply PC; [rewrite U_rt_plan_chain.iflush_lf; exact FL2| exact MU2| exact WM2]|].
    split; [xpt2 LOC MU1 WM1 MU2 WM2|].
    split; [eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpw]|].
    split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2]| exact MI2].
  - destruct (skipn 3 (skipn 3 rest)) as [|b rest3] eqn:ER2; rewrite ?ER2 in DAT1, LEN1, STEPS, AC1;
      cbn [length] in LEN1; [|lia].
    cbn [rd8 map fst snd] in STEPS.
    pose proof lfa_s6xz_proof as S6. unfold lfa_s6xz_stmt in S6.
    rewrite C0 in CURC1.
    pose proof (pca_shl_img SP0 S1 FR lo G lfa_itab 3 ltac:(unfold lfa_itab; lia) ltac:(lia) ltac:(unfold lfa_itab, rta_shadow_dyn; lia))
      as SHT.
    eapply evt_cut.
    { apply (S6 (wz lfa_ret_i2) (wz FR) gp tp t0' t1' t2' (wz SP0) a1' a2' a3' a4' a5' a6' a7' (wz 0) t3' t4' t5' t6' xout xfl
               S1 FR (FR + 1072 + 256 + 24 * 7) V2 P2 Fr fc m1);
        first [reflexivity| assumption| lia| apart_lo lo|
               (eapply acc_sub; [exact T3| unfold lfa_itab, rta_iflush_tbl; lia| unfold lfa_itab, rta_iflush_tbl; lia])]. }
    intros ms2 (a0s & a1s & a2s & m2 & -> & FL2 & MU2 & WM2 & MI2).
    apply evt_done. unfold dpostA.
    exists (wz lfa_ret_i2), t0', t1', t2', a0s, a1s, a2s, a3', a4', a5', a6', a7', (wz (FR + 1072 + 256 + 24 * 7 + 24)),
      (wz 0), (wz 205), (wz lfa_itab), t3', t4', t5', t6', m2, P2, 0, [],
      (mkPlan st (Z.odd mb) (Z.odd (Z.shiftr mb 1)) (S (Z.to_nat (bd mod 8))) ds (S (Z.to_nat (bi mod 8)))
              (done ++ [mkStep V1 V2 (iflush_of 0)])).
    split; [reflexivity|].
    split; [eapply U_rt_plan_chain.plan_of; [exact PF| exact DS| exact RI| exact STEPS]|].
    split; [split; [eapply rw_cells_transport; [exact CURC1| exact MU2| exact WM2| cbn [cells_size csize]; dj]|];
            split; [apply pca_roc_nil; lia|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; split; [lia|];
            intros i Hi; lia|].
    split; [lia|]. split; [lia|].
    split; [apply PC; [exact FL2| eapply munch_weaken; [| exact MU2]; sfp| exact WM2]|].
    split; [xpt2 LOC MU1 WM1 MU2 WM2|].
    split; [eapply U_rt_plan_chain.munch_step; [exact MUm1| exact MU2| sfpw]|].
    split; [eapply wmono_trans; [eapply wmono_trans; eauto| exact WM2]| exact MI2].
Qed.

(** ** 12. The tail: from rt_settings_decode's call to the mode dispatch *)

Theorem pca_tail : forall (gp tp t0 t1 t2 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word)
    (fc : bv 32) (SP0 S1 FR lo D SZ : Z) (m : mem) (bs jf jA jg : list byte) (sv : list cell),
  rta_settings_decode_stmt ->
  pgeoA SP0 S1 FR lo -> 0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> acc psegs m D SZ ->
  stk psegs m lo SP0 -> kA m -> zshR psegs m (S1 + 72) 2 -> zshR psegs m (FR + 1072) 54 ->
  rw_cells psegs m FR ([C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)] ++ [CB 1544 jf]) ->
  rw_cells psegs m S1 (lfa_top_mid (SP0 - 192 - S1) jA (wz (FR + 1072)) (wz FR) (wz D) (wz SZ) jg sv) ->
  mem_inv psegs m ->
  evt psegs (dpostA gp tp Fr fc SP0 S1 FR lo m (map (fun b => bv_unsigned b) bs) D (D + SZ))
    (MS (mkR (wz lfa_ret_sd) (wz FR) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 72)) (wz (FR + 1072)) (wz (-13))
             (wz lfa_entry_pc) (wz (-15)) a5 a6 a7 (wz SZ) (wz (shad FR)) (wz 0) (wz SHB) (wz D) s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz rta_settings_decode_entry) fc None m (seg_rom psegs)).
Proof.
  intros until sv. intros SD G HD HSZ HDL DAT LEN AC ST KA ZC ZP FRH TM MI.
  set (c := map (fun b => bv_unsigned b) bs).
  assert (DL : forall n ms, (n <= 7)%nat -> dinvA gp tp Fr fc SP0 S1 FR lo m c D (D + SZ) (7 - n) ms ->
                 evt psegs (dinvA gp tp Fr fc SP0 S1 FR lo m c D (D + SZ) 7) ms).
  { induction n as [|n IH]; intros ms Hn H.
    - apply evt_done. exact H.
    - eapply evt_cut; [apply pca_dloop with (K := (7 - S n)%nat); [exact G| exact ST| exact KA| exact ZC| lia| exact H]|].
      intros ms' H'. apply IH; [lia|]. replace (7 - n)%nat with (S (7 - S n)) by lia. exact H'. }
  assert (IL : forall n ms, (n <= 7)%nat -> iinvA gp tp Fr fc SP0 S1 FR lo m c D (D + SZ) (7 - n) ms ->
                 evt psegs (iinvA gp tp Fr fc SP0 S1 FR lo m c D (D + SZ) 7) ms).
  { induction n as [|n IH]; intros ms Hn H.
    - apply evt_done. exact H.
    - eapply evt_cut; [apply pca_iloop with (J := (7 - S n)%nat); [exact G| exact ST| exact KA| exact ZC| lia| exact H]|].
      intros ms' H'. apply IH; [lia|]. replace (7 - n)%nat with (S (7 - S n)) by lia. exact H'. }
  eapply evt_cut; [eapply pca_prefix; eauto|]. intros ms0 H0.
  eapply evt_cut; [apply (DL 7%nat); [lia| exact H0]|]. intros ms1 H1.
  eapply evt_cut; [eapply pca_dlast; [exact G| exact ST| exact KA| exact ZC| exact H1]|]. intros ms2 H2.
  eapply evt_cut; [apply (IL 7%nat); [lia| exact H2]|]. intros ms3 H3.
  eapply pca_ilast; [exact G| exact ST| exact KA| exact ZC| exact H3].
Qed.

(** ** 13. The image's segments, shadow runs, the frame's shadow and words, a store split in two *)

Lemma pca_find_segment_bounds : forall segs a n seg, find_segment segs a n = Some seg ->
  In seg segs /\ Z.of_N (seg_base seg) <= a /\ a + n <= Z.of_N (seg_base seg) + Z.of_N (seg_size seg).
Proof.
  induction segs as [|s0 segs IH]; intros a n seg H; cbn in H; [discriminate|].
  destruct (_ && _) eqn:E.
  - injection H as <-. apply andb_prop in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2.
    split; [left; reflexivity| lia].
  - destruct (IH a n seg H) as (I & B). split; [right; exact I| exact B].
Qed.

Lemma pca_seg_top : forallb (fun seg => Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <=? 0x5fc000) psegs = true.
Proof. vm_compute. reflexivity. Qed.

Lemma pca_find_none : forall x, 0x5fc000 <= x -> find_segment psegs x 1 = None.
Proof.
  intros x H. destruct (find_segment psegs x 1) as [seg|] eqn:F; [| reflexivity].
  destruct (pca_find_segment_bounds _ _ _ _ F) as (I & B1 & B2).
  pose proof pca_seg_top as T. rewrite forallb_forall in T. specialize (T seg I). apply Z.leb_le in T. lia.
Qed.

(** a byte the memory holds above the image is writable *)
Lemma pca_rw_high : forall (m : mem) A bs, 0x5fc000 <= A -> bytes_at psegs m A bs ->
  rw_cells psegs m A [CB (length bs) bs].
Proof.
  intros m A bs HA B. pose proof B as (B0 & B1 & B2).
  split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. specialize (B2 (Z.to_nat i) ltac:(lia)).
    replace (A + Z.of_nat (Z.to_nat i)) with (A + i) in B2 by lia.
    destruct (nth_error bs (Z.to_nat i)) as [b|] eqn:E; [| apply nth_error_None in E; lia].
    unfold wview. destruct (m (wa (A + i))) as [b'|] eqn:EM; [discriminate|].
    exfalso. unfold mrd in B2. rewrite EM in B2.
    unfold seg_rom, memory_read in B2. change (Z.of_N 1) with 1 in B2.
    rewrite wa_unsigned in B2 by lia. rewrite (pca_find_none (A + i) ltac:(lia)) in B2. discriminate.
Qed.

(** a zero shadow run from its granules *)
Lemma pca_zsh_run : forall (m : mem) A (k : nat), A mod 8 = 0 -> 0 <= A -> shad A + Z.of_nat k <= 2 ^ 64 ->
  (forall i, 0 <= i < Z.of_nat k -> zshR psegs m (A + 8 * i) 1) -> zshR psegs m A k.
Proof.
  intros m A k HA HA0 HB H. unfold zshR. split; [unfold shad, SHB; Z.div_mod_to_equations; lia|].
  split; [rewrite repeat_length; exact HB|].
  intros i Hi. rewrite repeat_length in Hi.
  destruct (H (Z.of_nat i) ltac:(lia)) as (_ & _ & Hb). specialize (Hb 0%nat ltac:(cbn; lia)).
  rewrite pca_shad_add8 in Hb. cbn [nth_error] in Hb.
  replace (shad A + Z.of_nat i + Z.of_nat 0) with (shad A + Z.of_nat i) in Hb by lia.
  rewrite Hb. symmetry. apply nth_error_repeat. exact Hi.
Qed.

(** the plan's 54 granules among the frame's 196 shadow bytes *)
Lemma pca_sh_in_split : lfa_sh_in = firstn 134 lfa_sh_in ++ repeat z8 54 ++ skipn 188 lfa_sh_in.
Proof. vm_compute. reflexivity. Qed.

Lemma pca_plan_sh : forall (m : mem) FR, rw_cells psegs m (shad FR) lfa_sh_cells -> zshR psegs m (FR + 1072) 54.
Proof.
  intros m FR [[_ B] _]. unfold lfa_sh_cells in B. rewrite lfa_c1_bytes in B.
  rewrite pca_sh_in_split in B. apply bytes_at_app in B. destruct B as [_ B]. apply bytes_at_app in B.
  destruct B as [B _].
  assert (L : length (firstn 134 lfa_sh_in) = 134%nat) by reflexivity. rewrite L in B.
  unfold zshR. replace (FR + 1072) with (FR + 8 * 134) by lia. rewrite pca_shad_add8. exact B.
Qed.

(** the words at S1 the plan part leaves *)
Lemma pca_top_end : forall (m : mem) S1 pad (jA : list byte) (l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 : word) jg sv,
  rw_cells psegs m S1 [CB 8 jA] ->
  rw_cells psegs m (S1 + 8) [C8 l8; C8 l16; C8 l24; C8 l32; C8 l40; C8 l48; C8 l56; C8 l64] ->
  rw_cells psegs m (S1 + 72) [C8 l72; C8 l80] ->
  rw_cells psegs m (S1 + 88) (CB (Z.to_nat pad) jg :: sv) ->
  rw_cells psegs m S1 (m3a_top_end pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv).
Proof.
  intros m S1 pad jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg sv H1 H2 H3 H4. unfold m3a_top_end.
  change (CB 8 jA :: C8 l8 :: C8 l16 :: C8 l24 :: C8 l32 :: C8 l40 :: C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80
            :: CB (Z.to_nat pad) jg :: sv)
    with ([CB 8 jA] ++ [C8 l8; C8 l16; C8 l24; C8 l32; C8 l40; C8 l48; C8 l56; C8 l64] ++ [C8 l72; C8 l80]
            ++ (CB (Z.to_nat pad) jg :: sv)).
  eapply rwc_join; [exact H1| | cbn [cells_size csize]; reflexivity].
  eapply rwc_join; [eapply rwc_eq; [exact H2| lia]| | cbn [cells_size csize]; reflexivity].
  eapply rwc_join; [eapply rwc_eq; [exact H3| lia]| | cbn [cells_size csize]; reflexivity].
  eapply rwc_eq; [exact H4| lia].
Qed.

Lemma pca_outside_app : forall W1 W2 x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x H1 H2; cbn in *; [exact H2|].
  destruct H1 as [A B]. split; [exact A| exact (IH W2 x B H2)].
Qed.

Fixpoint pca_inb (W : list (Z * Z)) (a : Z) : bool :=
  match W with [] => false | (l, h) :: W' => ((l <=? a) && (a <? h)) || pca_inb W' a end.

Lemma pca_inb_outside : forall W a, pca_inb W a = false -> outside W a.
Proof.
  induction W as [|[l h] W IH]; intros a H; cbn in *; [exact I|].
  apply orb_false_iff in H. destruct H as [H1 H2]. split; [| exact (IH a H2)].
  destruct (Z.leb_spec l a); destruct (Z.ltb_spec a h); cbn in H1; try discriminate; lia.
Qed.

Lemma pca_inb_inside : forall W a, pca_inb W a = true -> ~ outside W a.
Proof.
  induction W as [|[l h] W IH]; intros a H; cbn in *; [discriminate|].
  intros [Ho1 Ho2]. apply orb_true_iff in H. destruct H as [H|H].
  - apply andb_true_iff in H. destruct H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Ho1. lia.
  - exact (IH a H Ho2).
Qed.

Lemma pca_wview_eq : forall (m m' : mem) x, m' x = m x -> wview psegs m' x = wview psegs m x.
Proof. intros m m' x E. unfold wview. rewrite E. reflexivity. Qed.

Lemma pca_mem_ok_eq : forall (m m' : mem) x, m' x = m x -> mem_ok_at psegs m' x = mem_ok_at psegs m x.
Proof. intros m m' x E. unfold mem_ok_at. rewrite E. reflexivity. Qed.

(** a write of [W1 ++ W2] seen as a write of [W1] then one of [W2] *)
Lemma pca_munch_split : forall W1 W2 (m m'' : mem), munch (W1 ++ W2) m m'' -> wmono psegs m m'' ->
  mem_inv psegs m -> mem_inv psegs m'' ->
  exists m' : mem, munch W1 m m' /\ munch W2 m' m'' /\ wmono psegs m m' /\ wmono psegs m' m'' /\ mem_inv psegs m'.
Proof.
  intros W1 W2 m m'' MU WM MI MI''.
  set (m' := fun x : word => if pca_inb W1 (bv_unsigned x) then m'' x else m x).
  assert (EQ1 : forall x, pca_inb W1 (bv_unsigned x) = true -> m' x = m'' x)
    by (intros x E; unfold m'; rewrite E; reflexivity).
  assert (EQ2 : forall x, pca_inb W1 (bv_unsigned x) = false -> m' x = m x)
    by (intros x E; unfold m'; rewrite E; reflexivity).
  exists m'. split; [|split; [|split; [|split]]].
  - intros x Hx. destruct (pca_inb W1 (bv_unsigned x)) eqn:E.
    + exfalso. exact (pca_inb_inside W1 _ E Hx).
    + exact (EQ2 x E).
  - intros x Hx. destruct (pca_inb W1 (bv_unsigned x)) eqn:E.
    + symmetry. exact (EQ1 x E).
    + rewrite (EQ2 x E). apply MU. apply pca_outside_app; [exact (pca_inb_outside W1 _ E)| exact Hx].
  - intros x Hx. destruct (pca_inb W1 (bv_unsigned x)) eqn:E.
    + rewrite (pca_wview_eq m'' m' x (EQ1 x E)). exact (WM x Hx).
    + rewrite (pca_wview_eq m m' x (EQ2 x E)). exact Hx.
  - intros x Hx. destruct (pca_inb W1 (bv_unsigned x)) eqn:E.
    + rewrite <- (pca_wview_eq m'' m' x (EQ1 x E)). exact Hx.
    + rewrite (pca_wview_eq m m' x (EQ2 x E)) in Hx. exact (WM x Hx).
  - intros a. destruct (pca_inb W1 (bv_unsigned a)) eqn:E.
    + rewrite (pca_mem_ok_eq m'' m' a (EQ1 a E)). exact (MI'' a).
    + rewrite (pca_mem_ok_eq m m' a (EQ2 a E)). exact (MI a).
Qed.

(** the bytes and words a frame relation keeps above its stack pointer *)
Lemma pca_rw_agree : forall (m m' : mem) A cs,
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> m' (wa (A + i)) = m (wa (A + i))) ->
  rw_cells psegs m A cs -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs E [[W (B0 & B1 & B2)] (R0 & R1 & R2)].
  pose proof (cells_bytes_length cs W) as L.
  split; [split; [exact W|]|].
  - split; [exact B0|]. split; [exact B1|]. intros i Hi. specialize (B2 i Hi). unfold mrd in *. rewrite E by lia.
    exact B2.
  - split; [exact R0|]. split; [exact R1|]. intros i Hi. rewrite (pca_wview_eq m m' _ (E i Hi)). exact (R2 i Hi).
Qed.

Lemma pca_ro_agree : forall (m m' : mem) A cs,
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> m' (wa (A + i)) = m (wa (A + i))) ->
  ro_cells psegs m A cs -> ro_cells psegs m' A cs.
Proof.
  intros m m' A cs E [W (B0 & B1 & B2)].
  pose proof (cells_bytes_length cs W) as L.
  split; [exact W|]. split; [exact B0|]. split; [exact B1|]. intros i Hi. specialize (B2 i Hi). unfold mrd in *.
  rewrite E by lia. exact B2.
Qed.

Lemma pca_stk_agree : forall (m m' : mem) lo hi,
  (forall a, lo <= a < hi -> m' (wa a) = m (wa a)) -> stk psegs m lo hi -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi E (H0 & H1 & H). split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [Hw (b & Hb)]. split.
  - rewrite (pca_wview_eq m m' _ (E a Ha)). exact Hw.
  - exists b. unfold mrd in *. rewrite (E a Ha). exact Hb.
Qed.

Lemma pca_zshR_agree : forall (m m' : mem) A k,
  (forall i, 0 <= i < Z.of_nat k -> m' (wa (shad A + i)) = m (wa (shad A + i))) ->
  zshR psegs m A k -> zshR psegs m' A k.
Proof.
  intros m m' A k E Z. unfold zshR, bytes_at in *. destruct Z as (B0 & B1 & B2). rewrite repeat_length in *.
  split; [exact B0|]. split; [exact B1|]. intros i Hi. specialize (B2 i Hi). unfold mrd in *.
  rewrite E by lia. exact B2.
Qed.

Lemma pca_acc_agree : forall (m m' : mem) a n,
  (forall x, a <= x < a + n -> m' (wa (shad x)) = m (wa (shad x))) -> acc psegs m a n -> acc psegs m' a n.
Proof.
  intros m m' a n E H i Hi. destruct (H i Hi) as [b [B OK]]. exists b. split; [| exact OK].
  unfold bytes_at in *. destruct B as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|].
  intros j Hj. specialize (B2 j Hj). cbn [length] in Hj. replace j with 0%nat in * by lia.
  unfold mrd in *. replace (shad (a + i) + Z.of_nat 0) with (shad (a + i)) in * by lia.
  rewrite (E (a + i)) by lia. exact B2.
Qed.

(** ** 14. The composition: the entry, segment 1, the fake-stack call, and on the real arm segment 1r and the
    tail, to the plan's post at the dispatch (RtM3DefsA.plan_postA) *)

Section PCA.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable fsstk : Z.
Variable ffr : Cl -> St -> Z -> Prop.
(** r9 (r9-shape-2241): the fresh slot *)
Variable ffresh : Cl -> St -> mem -> Z -> Prop.
(** r11 (G2): the release *)
Variable ffrel : St -> mem -> Prop.
(** r12: the slot's runtime cells and the slot held (RtM2FsA).  FSM's footprint names the cells and its hand-out
    gives ffheld, which pca_fake_obl takes as its last premise; the real arm's post holds no slot (FK = 0) and its
    footprint names no cells (fcellsA c 0 FR = []) *)
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_csub : forall c s sp A n A2 n2, client c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  client c s sp A2 n2.
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Hypothesis LSE : law_sha_env env.
Hypothesis LIMG : law_lo_img env rta_img_hi.
Hypothesis LSF : law_sha_frame frame client.
Hypothesis LSP : law_sha_place env client.
Hypothesis LSA : law_sha_apart env client.
Hypothesis LSFREE : law_sha_free env frame.
Hypothesis LSOWN : law_sha_own env frame ffr.
Hypothesis FSM : rta_fsm_spec env frame client ffr fsstk ffresh ffrel ffcells ffheld.
(** r9: LF4 (a decline's kept footprint drops) and LF5 (free-stack writes keep the slot fresh) *)
Hypothesis L_fkeep : law_frame_keeps frame.
Hypothesis L_fresh : law_ff_fresh env ffresh.
(** rt_settings_decode's walk (UA_rt_settings_decode_pf.rta_settings_decode_proof_h discharges it at M3) *)
Hypothesis SDP : rta_settings_decode_stmt.

Lemma pca_implM_tt : forall {B} (c : @M St B) s Q ms,
  implM psegs (mbind (mret tt) (fun _ => c)) s Q ms -> implM psegs c s Q ms.
Proof. intros B c s Q ms H. exact H. Qed.

(** the shadow of every address below sp lies below lo: the free stack is client memory of a call at lo
    (L_cown), so law_sha_place places its shadow *)
Lemma pca_shl_env : forall c s m (sp tp : word) lo, env c s m [] sp tp lo -> 0 <= lo < bv_unsigned sp ->
  forall x, 0 <= x < bv_unsigned sp -> shad x < lo.
Proof.
  intros c s m sp tp lo E HL x Hx.
  pose proof LAWS as (L_mi & _ & _ & _ & _ & L_push & _).
  pose proof (bv_unsigned_in_range 64 sp) as SR. unfold bv_modulus in SR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SR.
  assert (UL : bv_unsigned (wz lo) = lo) by (apply unsigned_lit; lia).
  assert (EL : env c s m [] (wz lo) tp lo).
  { eapply L_push; [exact E| rewrite UL; lia| apply munch_refl| apply wmono_refl| eapply L_mi; exact E]. }
  assert (CL : client c s (wz lo) lo (bv_unsigned sp - lo)) by (eapply L_cown; [exact E| rewrite UL; lia| lia]).
  destruct (Z_lt_ge_dec x lo) as [Hl|Hl].
  - pose proof (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) lo EL CL ltac:(lia)) as H.
    pose proof (pca_shad_mono x lo ltac:(lia)). lia.
  - exact (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) x EL CL ltac:(lia)).
Qed.

(** The real arm, from the fake-stack call's return with a0 = 0: segment 1r, then the tail, to the plan's post. *)
Theorem pca_real : forall {A : Type} (k : rt_plan -> list Z -> @M St A) (Q : A -> St -> machine_state -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m : mem) (c : Cl) (s : St) (lo D SZ : Z)
    (bs jx : list byte) (m1 : mem) (s' : St) (m2 : mem)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m [] sp tp lo -> bv_unsigned sp < 2 ^ 62 -> 0 <= lo -> lo + 4320 <= bv_unsigned sp ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ -> acc psegs m D SZ ->
  zfree m lo (bv_unsigned sp) ->
  (forall s'' ms' pl rest, plan_decode (map (fun b => bv_unsigned b) bs) = (pl, map (fun b => bv_unsigned b) rest) ->
     plan_postA env frame client ffr ffrel ffcells ffheld c s m sp gp tp lo bs (m3a_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) pl
       rest s'' ms' ->
     implM psegs (k pl (map (fun b => bv_unsigned b) rest)) s'' Q ms') ->
  rw_cells psegs m1 (Z.land (bv_unsigned sp - 192) (-32))
    (lfa_top_in (bv_unsigned sp - 192 - Z.land (bv_unsigned sp - 192) (-32)) jx
       (lfa_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)) ->
  munch [(Z.land (bv_unsigned sp - 192) (-32), bv_unsigned sp)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
  frm0 fc -> env c s' m2 [] (wz (Z.land (bv_unsigned sp - 192) (-32))) tp lo ->
  frame c s s' m1 m2 (wz (Z.land (bv_unsigned sp - 192) (-32))) [] ->
  (* r11: the decline's release *)
  (forall s1 m1, ffrel s1 m1) ->
  implM psegs (let '(pl, rest) := plan_decode (map (fun b => bv_unsigned b) bs) in k pl rest) s' Q
    (MS (mkR (wz lfa_ret_fsm) (wz (Z.land (bv_unsigned sp - 192) (-32))) gp tp t0 t1 t2 sp
             (wz (Z.land (bv_unsigned sp - 192) (-32))) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz SZ) s3 s4 (wz SHB) (wz D)
             s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz lfa_ret_fsm) fc None m2 (seg_rom psegs)).
Proof.
  intros A k Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s lo D SZ bs jx m1 s' m2
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc E0 SPB LO0 LOSP HD HSZ HDL DAT LEN CLI AC ZF K TOPI MU1 WM1 MI1
    FRM E2 FR2 REL.
  set (S1 := Z.land (bv_unsigned sp - 192) (-32)) in *.
  set (FR := S1 - 1568).
  assert (ES1 : S1 = Z.land (bv_unsigned sp - 192) (-32)) by reflexivity.
  assert (EFR : FR = S1 - 1568) by reflexivity.
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof CLAWS as (L_cfr & L_ckeep & L_cstk).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (lfa_land32 (bv_unsigned sp - 192)) as PB. rewrite <- ES1 in PB.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  assert (UFR : bv_unsigned (wz FR) = FR) by (apply unsigned_lit; lia).
  pose proof (pca_shl_env c s m sp tp lo E0 ltac:(lia)) as SHL.
  destruct (LSE _ _ _ _ _ _ _ E2) as (SC2 & DYN).
  assert (G : pgeoA (bv_unsigned sp) S1 FR lo).
  { unfold pgeoA. split; [exact ES1|]. split; [exact EFR|]. split; [exact LO0|]. split; [lia|]. split; [lia|]. split; [exact DYN|].
    exact SHL. }
  pose proof (pca_geo (bv_unsigned sp) S1 FR lo G) as (M32 & SR & FM & GEO & SHF).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  (* segment 1's writes keep env at sp; env at S1 *)
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr []) m m1) by (eapply munch_weaken; [| exact MU1]; sfp).
  destruct (L_own c s m m1 [] sp tp lo E0 MU1' WM1 MI1) as [E1 F01].
  assert (E1S : env c s m1 [] (wz S1) tp lo) by (eapply L_push; [exact E0| rewrite US1; lia| exact MU1'| exact WM1| exact MI1]).
  (* the stack above S1 survives the call *)
  assert (SZT : Z.of_nat (cells_size (lfa_top_in (bv_unsigned sp - 192 - S1) jx
                                        (lfa_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))) = bv_unsigned sp - S1)
    by (unfold lfa_top_in, lfa_saves; cbn [cells_size csize]; lia).
  assert (STU1 : stk psegs m1 S1 (bv_unsigned sp)).
  { pose proof (stk_of_rw_cells psegs m1 S1 _ TOPI) as H. rewrite SZT in H.
    replace (S1 + (bv_unsigned sp - S1)) with (bv_unsigned sp) in H by lia. exact H. }
  assert (AB : forall a, S1 <= a < bv_unsigned sp -> m2 (wa a) = m1 (wa a)).
  { intros a Ha. apply (L_above c s s' m1 m2 (wz S1) [] (wa a) FR2); [rewrite US1, wa_unsigned by lia; lia| exact I]. }
  assert (STU2 : stk psegs m2 S1 (bv_unsigned sp)) by exact (pca_stk_agree m1 m2 S1 (bv_unsigned sp) AB STU1).
  assert (E2' : env c s' m2 [] sp tp lo)
    by (eapply L_pop; [exact E2| exact E0| rewrite US1; lia| rewrite US1; exact STU2]).
  set (XF := [sha_of FR 1568; (FR, FR + 1568)]).
  assert (FRC : frame c s s' m1 m2 sp XF) by (eapply L_fmono; [exact FR2| rewrite US1; lia| intros x _; exact I]).
  (* segment 1r's premises at the call's return *)
  assert (STK2 : stk psegs m2 lo S1) by (pose proof (L_stk _ _ _ _ _ _ _ E2) as H; rewrite US1 in H; exact H).
  destruct (pca_stk_c8 m2 lo S1 (S1 - 4096) STK2 ltac:(lia) ltac:(lia)) as [xp PRB].
  assert (TOP2 : rw_cells psegs m2 S1 (lfa_top_in (bv_unsigned sp - 192 - S1) jx
                                         (lfa_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))).
  { apply (pca_rw_agree m1 m2 S1 _); [| exact TOPI]. intros i Hi. rewrite SZT in Hi. apply AB. lia. }
  assert (ZG : forall i, 0 <= i < Z.of_nat 196 -> zshR psegs m2 (FR + 8 * i) 1).
  { intros i Hi. change (Z.of_nat 196) with 196 in Hi.
    assert (A8 : (FR + 8 * i) mod 8 = 0) by (Z.div_mod_to_equations; lia).
    pose proof (ZF (FR + 8 * i) ltac:(lia) ltac:(lia) A8) as Z0.
    pose proof (SHL (FR + 8 * i) ltac:(lia)) as SHi.
    assert (Z1 : zshR psegs m1 (FR + 8 * i) 1).
    { eapply zshR_munch; [exact Z0| exact MU1|]. cbn [disjoint_from]. split; [|exact I].
      change (Z.of_nat 1) with 1. lia. }
    eapply (LSFREE c s s' m1 m2 [] (wz S1) tp lo [] (FR + 8 * i));
      [exact E1S| exact FR2| lia| rewrite US1; lia| exact A8| exact I| exact Z1]. }
  assert (SHZ : zshR psegs m2 FR 196).
  { apply pca_zsh_run; [exact F8| lia| | exact ZG].
    pose proof (SHL FR ltac:(lia)). change (Z.of_nat 196) with 196. lia. }
  assert (SHRW : rw_cells psegs m2 (shad FR) [CB 196 (repeat z8 196)]).
  { pose proof (pca_rw_high m2 (shad FR) (repeat z8 196) ltac:(unfold shad, SHB; Z.div_mod_to_equations; lia) SHZ)
      as H. rewrite repeat_length in H. exact H. }
  pose proof (L_mi _ _ _ _ _ _ _ E2) as MI2.
  assert (P0 : lfa_p0 D = D) by (unfold lfa_p0; destruct (Z.eqb_spec D 0); [lia| reflexivity]).
  assert (N0 : lf_n0 D SZ = SZ) by (unfold lf_n0; destruct (Z.eqb_spec D 0); [lia| reflexivity]).
  (* segment 1r and the tail, as one evt *)
  eapply (implM_evt psegs _ s' Q (fun ms4 => exists (jf' jA jg : list byte) (m3 : mem),
      rw_cells psegs m3 (shad FR) lfa_sh_cells
      /\ rw_cells psegs m3 FR ([C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)] ++ [CB 1544 jf'])
      /\ rw_cells psegs m3 S1 (lfa_top_mid (bv_unsigned sp - 192 - S1) jA (wz (FR + 1072)) (wz FR) (wz D) (wz SZ) jg
                                (lfa_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
      /\ stk psegs m3 lo FR
      /\ munch [(S1 - 4096, S1 - 4088); (FR, FR + 24); (shad FR, shad FR + 196); (S1 + 56, S1 + 88)] m2 m3
      /\ wmono psegs m2 m3 /\ mem_inv psegs m3
      /\ dpostA gp tp F fc (bv_unsigned sp) S1 FR lo m3 (map (fun b => bv_unsigned b) bs) D (D + SZ) ms4)).
  { eapply evt_cut.
    { eapply evt_eq; [| apply (lfa_arm_s1r_proof (wz lfa_ret_fsm) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9
                                 s10 s11 t3 t4 t5 t6 lo D SZ S1 (bv_unsigned sp) FR F fc m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                                 s9 s10 s11 xp jx (repeat z8 196));
                         first [exact STK2| exact ES1| exact EFR| exact PRB| exact TOP2| exact SHRW| exact MI2| lia]].
      rewrite Z_to_bv_bv_unsigned. reflexivity. }
    intros ms3 (jf' & jA & jg & m3 & -> & PR3 & SH3 & HD3 & TM3 & ST3 & MU3 & WM3 & MI3).
    rewrite P0, N0 in *.
    (* what the tail reads, at m3: the input and its shadow *)
    assert (WL3 : Forall (fun iv => lo <= fst iv) [(S1 - 4096, S1 - 4088); (FR, FR + 24); (S1 + 56, S1 + 88)])
      by (repeat constructor; cbn [fst]; lia).
    assert (EFRe : env c s m [] (wz FR) tp lo)
      by (eapply L_push; [exact E0| rewrite UFR; lia| apply munch_refl| apply wmono_refl| eapply L_mi; exact E0]).
    assert (DSH : SZ = 0 \/ shad FR + 196 <= D \/ D + SZ <= shad FR).
    { destruct (Z.eq_dec SZ 0) as [Z0|Z0]; [left; exact Z0| right].
      assert (CA : client c s (wz FR) FR 1568) by (eapply L_cown; [exact E0| rewrite UFR; lia| lia]).
      assert (CB : client c s (wz FR) D SZ) by (eapply L_cmono; [exact CLI| rewrite UFR; lia]).
      destruct (sha_apart_iv env client c s m [] (wz FR) tp lo FR 1568 D SZ LSA EFRe CA CB ltac:(lia) ltac:(lia))
        as [H|H]; [left| right; exact H].
      replace (FR + 1568 - 1) with (FR + 8 * 195 + 7) in H by lia.
      assert (E7 : shad (FR + 8 * 195 + 7) = shad FR + 195).
      { unfold shad. Z.div_mod_to_equations. lia. }
      lia. }
    assert (DAT3 : ro_cells psegs m3 D (map C1 bs)).
    { destruct DSH as [Z0| DSH].
      - subst SZ. destruct bs; [| cbn in LEN; lia]. apply pca_roc_nil. lia.
      - assert (DAT1 : ro_cells psegs m1 D (map C1 bs))
          by (eapply ro_cells_transport; [exact DAT| exact MU1| rewrite pca_cs_c1; dj]).
        assert (DAT2 : ro_cells psegs m2 D (map C1 bs)).
        { apply (pca_ro_agree m1 m2 D _); [| exact DAT1]. intros i Hi. rewrite pca_cs_c1 in Hi.
          eapply (L_ckeep c s s' m1 m2 (wz S1) [] D SZ (wa (D + i)) FR2);
            [eapply L_cmono; [exact CLI| rewrite US1; lia]| rewrite wa_unsigned by lia; lia| exact I]. }
        eapply ro_cells_transport; [exact DAT2| exact MU3| rewrite pca_cs_c1]. dj. }
    assert (AC3 : acc psegs m3 D SZ).
    { assert (AC1 : acc psegs m1 D SZ).
      { eapply acc_munch_lo; [exact MU1| | | exact AC]; [intros x Hx; apply SHL; lia| repeat constructor; cbn; lia]. }
      assert (AC2 : acc psegs m2 D SZ).
      { apply (pca_acc_agree m1 m2 D SZ); [| exact AC1]. intros x Hx.
        apply (LSF c s s' m1 m2 (wz S1) [] D SZ x FR2); [eapply L_cmono; [exact CLI| rewrite US1; lia]| lia| exact I]. }
      eapply acc_munch; [exact MU3| | exact AC2]. intros i Hi.
      pose proof (SHL (D + i) ltac:(lia)) as H1.
      pose proof (pca_shad_lt (D + i) FR ltac:(lia)) as H2.
      cbn [disjoint_from]. repeat split; lia. }
    (* the free stack, the constants, the cursor's and the plan's shadow *)
    assert (STA : stk psegs m3 lo (bv_unsigned sp)).
    { assert (S2 : stk psegs m3 FR S1) by (apply (pca_stk_of _ _ _ _ HD3); cbn [app cells_size csize]; lia).
      assert (S3 : stk psegs m3 S1 (bv_unsigned sp)).
      { apply (pca_stk_of _ _ _ _ TM3). unfold lfa_top_mid, lfa_saves. cbn [cells_size csize]. lia. }
      eapply stk_merge; [eapply stk_merge; [exact ST3| exact S2| lia]| exact S3| lia]. }
    assert (KA3 : kA m3).
    { destruct SC2 as ((G1 & G2) & _ & (T1 & T2 & T3)).
      assert (DYN' : 0xc7578 + 8 <= lo) by (unfold rta_shadow_dyn in DYN; exact DYN).
      assert (SHB0 : 0x5fc000 <= shad FR) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
      assert (TK : forall tbl, 0 <= tbl -> tbl + 28 <= FR -> acc psegs m2 tbl 20 -> acc psegs m3 tbl 20).
      { intros tbl H0 H1 HA. eapply acc_munch; [exact MU3| | exact HA]. intros i Hi.
        pose proof (SHL (tbl + i) ltac:(lia)) as K1. pose proof (pca_shad_lt (tbl + i) FR ltac:(lia)) as K2.
        cbn [disjoint_from]. repeat split; lia. }
      split; [split|].
      - eapply ro_cells_transport; [exact G1| exact MU3|]. unfold rta_got_shadow. cbn [cells_size csize]. dj.
      - eapply ro_cells_transport; [exact G2| exact MU3|]. unfold rta_shadow_dyn. cbn [cells_size csize]. dj.
      - split; [|split]; apply TK; first [assumption| unfold rta_strategy_tbl, rta_dflush_tbl, rta_iflush_tbl; lia]. }
    assert (ZC3 : zshR psegs m3 (S1 + 72) 2).
    { assert (Z0 : zshR psegs m (S1 + 72) 2).
      { apply pca_zsh_run; [Z.div_mod_to_equations; lia| lia| |].
        - pose proof (SHL (S1 + 72) ltac:(lia)). change (Z.of_nat 2) with 2. lia.
        - intros i Hi. change (Z.of_nat 2) with 2 in Hi. apply ZF; [lia| lia| Z.div_mod_to_equations; lia]. }
      assert (Z1 : zshR psegs m1 (S1 + 72) 2).
      { eapply zshR_munch; [exact Z0| exact MU1|].
        pose proof (pca_shl _ _ _ _ G (S1 + 72) 1 ltac:(lia) ltac:(lia) ltac:(lia)).
        change (Z.of_nat 2) with 2. dj. }
      assert (Z2 : zshR psegs m2 (S1 + 72) 2).
      { apply (pca_zshR_agree m1 m2 (S1 + 72) 2); [| exact Z1]. intros i Hi. change (Z.of_nat 2) with 2 in Hi.
        rewrite <- (pca_shad_add8 (S1 + 72) i).
        apply (LSF c s s' m1 m2 (wz S1) [] (S1 + 72) 16 (S1 + 72 + 8 * i) FR2);
          [eapply L_cown; [exact E0| rewrite US1; lia| lia]| lia| exact I]. }
      eapply zshR_munch; [exact Z2| exact MU3|].
      pose proof (pca_shl _ _ _ _ G (S1 + 72) 1 ltac:(lia) ltac:(lia) ltac:(lia)).
      assert (E185 : shad (S1 + 72) = shad FR + 205) by (rewrite EFR; replace (S1 + 72) with (S1 - 1568 + 8 * 205) by lia;
                                                          apply pca_shad_add8).
      change (Z.of_nat 2) with 2. dj. }
    pose proof (pca_plan_sh m3 FR SH3) as ZP3.
    eapply evt_mono.
    { apply (pca_tail gp tp t0 t1 t2 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 F fc (bv_unsigned sp) S1 FR lo D SZ m3 bs jf'
               jA jg (lfa_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) SDP G HD HSZ HDL DAT3 LEN AC3 STA KA3 ZC3 ZP3 HD3
               TM3 MI3). }
    intros ms4 H4. exists jf', jA, jg, m3.
    split; [exact SH3|]. split; [exact HD3|]. split; [exact TM3|]. split; [exact ST3|]. split; [exact MU3|].
    split; [exact WM3|]. split; [exact MI3| exact H4]. }
  intros ms4 (jf' & jA & jg & m3 & SH3 & HD3 & TM3 & ST3 & MU3 & WM3 & MI3 & DP).
  destruct DP as (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s7' & s8' & s9' & t3' &
                  t4' & t5' & t6' & m4 & P & N & rest & pl & -> & EPD & CUR4 & CDP & CEP & PLC & LOC4 & MU4 & WM4 & MI4).
  (* env and frame across segment 1r (its frame's shadow by LA6, the rest as stack) and the tail (stack) *)
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  assert (MU3s : munch ([(shad FR, shad FR + 196)] ++ [(S1 - 4096, S1 - 4088); (FR, FR + 24); (S1 + 56, S1 + 88)]) m2 m3)
    by (eapply munch_weaken; [| exact MU3]; cbn [app]; sfp).
  destruct (pca_munch_split _ _ m2 m3 MU3s WM3 MI2 MI3) as (mx & MUa & MUb & WMa & WMb & MIx).
  assert (OWNR : (lo <= FR /\ FR + 1568 <= bv_unsigned sp) \/ (ffr c s' FR /\ 1568 = rta_ff_size)) by (left; split; lia).
  destruct (LSOWN c s' m2 mx [] sp tp lo FR 1568 [(shad FR, shad FR + 196)] E2' ltac:(lia) OWNR
              MUa ltac:(rewrite SOF; sfp) WMa MIx) as [Ex Fx].
  destruct (L_own c s' mx m3 [] sp tp lo Ex ltac:(eapply munch_weaken; [| exact MUb]; sfp) WMb MI3) as [E3 F3].
  destruct (L_own c s' m3 m4 [] sp tp lo E3 ltac:(eapply munch_weaken; [| exact MU4]; sfpw) WM4 MI4) as [E4 F4].
  assert (FALL : frame c s s' m m4 sp XF).
  { assert (G01 : frame c s s m m1 sp XF) by (eapply L_fmono; [exact F01| lia| intros x _; exact I]).
    assert (Gx : frame c s' s' m2 mx sp XF).
    { eapply L_fmono; [exact Fx| lia|]. intros x Hx. unfold XF in Hx. rewrite SOF in Hx. cbn [outside] in *.
      split; [exact (proj1 Hx)| exact I]. }
    assert (G3 : frame c s' s' mx m3 sp XF) by (eapply L_fmono; [exact F3| lia| intros x _; exact I]).
    assert (G4 : frame c s' s' m3 m4 sp XF) by (eapply L_fmono; [exact F4| lia| intros x _; exact I]).
    eapply L_ftr; [eapply L_ftr; [eapply L_ftr; [eapply L_ftr; [exact G01| exact FRC]| exact Gx]| exact G3]| exact G4]. }
  (* the free stack's shadow below FR stays zero *)
  assert (ZF4 : zfree m4 lo FR).
  { intros a Ha1 Ha2 Ha3.
    pose proof (SHL a ltac:(lia)) as H1.
    pose proof (pca_shad_lt a FR ltac:(lia)) as H2.
    assert (Z1 : zshR psegs m1 a 1).
    { eapply zshR_munch; [exact (ZF a ltac:(lia) ltac:(lia) Ha3)| exact MU1|]. change (Z.of_nat 1) with 1. dj. }
    assert (Z2 : zshR psegs m2 a 1).
    { eapply (LSFREE c s s' m1 m2 [] (wz S1) tp lo [] a); [exact E1S| exact FR2| lia| rewrite US1; lia| exact Ha3|
                                                          exact I| exact Z1]. }
    assert (Z3 : zshR psegs m3 a 1) by (eapply zshR_munch; [exact Z2| exact MU3| change (Z.of_nat 1) with 1; dj]).
    eapply zshR_munch; [exact Z3| exact MU4|]. unfold WRA. change (Z.of_nat 1) with 1. dj. }
  (* the post at the dispatch *)
  rewrite EPD.
  apply (K s' _ pl rest EPD).
  destruct (pca_top_split m3 S1 _ _ _ _ _ _ _ _ TM3) as (T24 & T56 & TC & TR).
  pose proof (rwc_cut m3 S1 56 jA 0 8 T24 ltac:(lia)) as T24'. replace (S1 + Z.of_nat 0) with S1 in T24' by lia.
  assert (HDs : rw_cells psegs m3 FR [C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)]
                /\ rw_cells psegs m3 (FR + 24) [CB 1544 jf']).
  { apply rwc_app in HD3. destruct HD3 as [H1 H2]. split; [exact H1| eapply rwc_eq; [exact H2| cbn [cells_size csize]; lia]]. }
  destruct HDs as [HH HB].
  pose proof (rwc_cut m3 (FR + 24) 1544 jf' 0 1048 HB ltac:(lia)) as HJF. replace (FR + 24 + Z.of_nat 0) with (FR + 24) in HJF by lia.
  pose proof (rwc_cut m3 (FR + 24) 1544 jf' 1480 56 HB ltac:(lia)) as HJT.
  replace (FR + 24 + Z.of_nat 1480) with (FR + 1504) in HJT by lia.
  pose proof CUR4 as (CUR4c & DAT4 & LEN4 & HP4 & HN4 & HPN4 & AC4).
  assert (WRL : Forall (fun iv => lo <= fst iv) (WRA S1 FR)) by exact (pca_wra_lo _ _ _ _ G).
  assert (T24m : rw_cells psegs m4 S1 [CB 8 (firstn 8 (skipn 0 jA))])
    by (eapply rw_cells_transport; [exact T24'| exact MU4| exact WM4| unfold WRA; cbn [cells_size csize]; dj]).
  assert (TRm : rw_cells psegs m4 (S1 + 88) (CB (Z.to_nat (bv_unsigned sp - 192 - S1)) jg
                                               :: lfa_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { eapply rw_cells_transport; [exact TR| exact MU4| exact WM4|]. unfold WRA, lfa_saves. cbn [cells_size csize]. dj. }
  assert (HHm : rw_cells psegs m4 FR ([C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)] ++ [CB 1048 (firstn 1048 (skipn 0 jf'))])).
  { eapply rwc_join; [| | cbn [cells_size csize]; reflexivity].
    - eapply rw_cells_transport; [exact HH| exact MU4| exact WM4| unfold WRA; cbn [cells_size csize]; dj].
    - eapply rw_cells_transport; [eapply rwc_eq; [exact HJF| lia]| exact MU4| exact WM4|]. unfold WRA. cbn [cells_size csize].
      dj. }
  assert (HTm : rw_cells psegs m4 (FR + 1504) [CB 56 (firstn 56 (skipn 1480 jf'))])
    by (eapply rw_cells_transport; [exact HJT| exact MU4| exact WM4| unfold WRA; cbn [cells_size csize]; dj]).
  assert (SHm : rw_cells psegs m4 (shad FR) lfa_sh_cells).
  { eapply rw_cells_transport; [exact SH3| exact MU4| exact WM4|]. unfold WRA, lfa_sh_cells. rewrite lfa_c1_size.
    change (length lfa_sh_in) with 196%nat. dj. }
  assert (CLI4 : client c s' sp P N).
  { assert (C2 : client c s' sp D SZ) by (eapply L_cfr; [exact FRC| exact CLI]).
    eapply L_csub; [exact C2| lia| lia| lia]. }
  unfold plan_postA.
  exists ra', t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', s2', s7', s8', s9', t3', t4', t5', t6', F, fc, m4,
    S1, FR, 0, P, N, (firstn 8 (skipn 0 jA)), jg, (firstn 1048 (skipn 0 jf')), (firstn 56 (skipn 1480 jf')).
  cbv zeta. replace (if 0 =? 0 then FR else S1) with FR by reflexivity.
  split; [rewrite Z_to_bv_bv_unsigned; reflexivity|].
  split; [exact FRM|]. split; [exact EPD|]. split; [exact ES1|]. split; [lia|]. split; [exact GEO|].
  split; [left; split; [reflexivity| split; [reflexivity| exact REL]]|].
  split; [apply pca_top_end; [exact T24m| exact LOC4| exact CUR4c| exact TRm]|].
  split; [exact HHm|]. split; [exact PLC|]. split; [exact HTm|]. split; [exact SHm|].
  split; [exact DAT4|]. split; [exact LEN4|]. split; [clear - CDP HD; lia|]. split; [exact HN4|]. split; [exact HPN4|].
  split; [exact AC4|]. split; [exact CLI4|]. split; [exact E4|]. split; [exact FALL|]. split; [exact ZF4|].
  split; [exact (pca_stk_wmono m3 m4 lo FR ST3 WM4)|].
  (* r12: the real arm holds no slot *)
  split; [exact MI4| left; reflexivity].
Qed.

(** The fake arm (the runtime handed out a fake frame FF), as an obligation: segment 1f's walk and the tail on the
    fake frame.  It is r6's (the fake frame's apartness,           /       ); the composition takes it as a premise
    until then. *)
Definition pca_fake_obl : Prop :=
  forall (A : Type) (k : rt_plan -> list Z -> @M St A) (Q : A -> St -> machine_state -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m : mem) (c : Cl) (s : St) (lo D SZ : Z)
    (bs jx : list byte) (m1 : mem) (s' : St) (m2 : mem) (FF : Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m [] sp tp lo -> bv_unsigned sp < 2 ^ 62 -> 0 <= lo -> lo + 4320 <= bv_unsigned sp ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ -> acc psegs m D SZ ->
  zfree m lo (bv_unsigned sp) ->
  (forall s'' ms' pl rest, plan_decode (map (fun b => bv_unsigned b) bs) = (pl, map (fun b => bv_unsigned b) rest) ->
     plan_postA env frame client ffr ffrel ffcells ffheld c s m sp gp tp lo bs (m3a_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) pl
       rest s'' ms' ->
     implM psegs (k pl (map (fun b => bv_unsigned b) rest)) s'' Q ms') ->
  rw_cells psegs m1 (Z.land (bv_unsigned sp - 192) (-32))
    (lfa_top_in (bv_unsigned sp - 192 - Z.land (bv_unsigned sp - 192) (-32)) jx
       (lfa_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)) ->
  munch [(Z.land (bv_unsigned sp - 192) (-32), bv_unsigned sp)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
  frm0 fc -> env c s' m2 [] (wz (Z.land (bv_unsigned sp - 192) (-32))) tp lo ->
  (* r9: __asan_stack_malloc's footprint, its writes in the handed-out frame (real_stack) and its shadow; r12: and
     the slot's runtime cells *)
  frame c s s' m1 m2 (wz (Z.land (bv_unsigned sp - 192) (-32)))
    ([(FF + 24, FF + 32); (shad FF, shad FF + rta_ff_sh)] ++ ffcells c FF) ->
  0 < FF -> FF + rta_ff_size <= 2 ^ 64 -> FF mod 32 = 0 -> ffr c s' FF ->
  (exists jf : list byte, rw_cells psegs m2 FF [CB 1568 jf]) ->
  (exists jsh : list byte, rw_cells psegs m2 (shad FF) [CB 196 jsh]) ->
  (D + SZ <= FF \/ FF + rta_ff_size <= D) ->
  (D + SZ <= shad FF \/ shad FF + rta_ff_sh <= D) ->
  (FF + rta_ff_size <= rta_img_lo \/ rta_img_hi <= FF) ->
  (FF + rta_ff_size <= shad 0 \/ shad UTOP <= FF) ->
  (* r12 (appended): the slot is held at the return *)
  ffheld c s' m2 FF ->
  implM psegs (let '(pl, rest) := plan_decode (map (fun b => bv_unsigned b) bs) in k pl rest) s' Q
    (MS (mkR (wz lfa_ret_fsm) (wz (Z.land (bv_unsigned sp - 192) (-32))) gp tp t0 t1 t2 sp
             (wz (Z.land (bv_unsigned sp - 192) (-32))) (wz FF) a1 a2 a3 a4 a5 a6 a7 (wz SZ) s3 s4 (wz SHB) (wz D)
             s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz lfa_ret_fsm) fc None m2 (seg_rom psegs)).

(** The plan part: segment 1, the fake-stack call, then the real arm (proved here) or the fake arm (the obligation) *)
Theorem pca_chain : pca_fake_obl -> plan_chain_stmtA env frame client fsstk ffr ffresh ffrel ffcells ffheld.
Proof.
  intros FAKE. unfold plan_chain_stmtA.
  intros A k Q ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m c s lo
    D SZ bs E0 FRM AL SPB LO0 LOSP [FS0 FS1] HD HSZ HDL DAT LEN CLI AC ZF (FFs & FRESH & SEP1 & SEP2) K.
  pose proof LAWS as (L_mi & L_stk & _ & _ & L_own & L_push & _).
  set (S1 := Z.land (bv_unsigned sp - 192) (-32)).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (lfa_land32 (bv_unsigned sp - 192)) as PB. fold S1 in PB.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  assert (S1A : S1 mod 16 = 0).
  { unfold S1. rewrite pca_land32. Z.div_mod_to_equations. lia. }
  destruct (LSE _ _ _ _ _ _ _ E0) as ((SC & (FA & GFA & FA1 & FAlo & FAhi) & TB) & DYN).
  pose proof (LIMG _ _ _ _ _ _ _ E0) as IMG.
  unfold rta_img_lo, rta_img_hi in FAlo, FAhi, IMG.
  apply pca_implM_tt.
  eapply (implM_bind psegs (mret tt) (fun _ => _) s
            (fun _ s' ms' => implM psegs (let '(pl, rest) := plan_decode (map (fun b => bv_unsigned b) bs) in k pl rest)
                               s' Q ms') Q); [| intros [] s' ms' H; exact H].
  (* segment 1 *)
  eapply implM_evt.
  { apply (lfa_s1_proof ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m
             lo D SZ S1 FA);
      first [exact (L_stk _ _ _ _ _ _ _ E0)| exact (L_mi _ _ _ _ _ _ _ E0)| reflexivity| assumption| lia]. }
  intros ms1 (jx & m1 & -> & TOPI & STK1 & MU1 & WM1 & MI1).
  (* the fake-stack call *)
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr []) m m1) by (eapply munch_weaken; [| exact MU1]; sfp).
  assert (E1S : env c s m1 [] (wz S1) tp lo)
    by (eapply L_push; [exact E0| rewrite US1; lia| exact MU1'| exact WM1| exact MI1]).
  (* r9: segment 1's writes keep the slot fresh *)
  assert (MU1l : munch [(lo, bv_unsigned sp)] m m1).
  { pose proof (Z.mod_pos_bound (bv_unsigned sp - 192) 32 ltac:(lia)) as MB.
    eapply munch_weaken; [| exact MU1]. intros x [Hx _]. split; [| exact I]. intros [H1 H2]. apply Hx. lia. }
  pose proof (L_fresh c s m m1 [] sp tp lo FFs E0 FRESH MU1l WM1 MI1) as FRESH1.
  eapply implM_mono.
  { apply (FSM c [] D SZ FFs m1 (wz lfa_ret_fsm) (wz S1) gp tp t0 t1 t2 sp (wz S1) (wz 1568) (wz rta_shadow_dyn) (wz 1) a3 a4 a5
             a6 a7 (wz SZ) s3 s4 (wz SHB) (wz D) s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m1 c s lo);
      [exact E1S| split; [reflexivity| split; [reflexivity| split; [eapply L_cmono; [exact CLI| rewrite US1; lia]|
         split; [reflexivity| split; [exact FRESH1| split; [exact SEP1| exact SEP2]]]]]]| rewrite US1; lia|
       rewrite US1; exact S1A| exact FRM]. }
  intros [] s' ms2 GP.
  destruct GP as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' &
                  m2 & -> & FRM2 & E2 & FR2 & KP2 & RR).
  cbn beta in RR. destruct RR as (FF & EA0 & FFR & [(FFz & KX & REL)| (FFP & FFB & FFM & FFR2 & FFC & FFS & FFE & FFa & FFd & FFb & FFc & HLD)]);
    subst a0'; rewrite ret_pc_even by (unfold lfa_ret_fsm; first [lia| reflexivity]).
  - subst FF.
    exact (pca_real k Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s lo D SZ bs jx m1 s' m2 t0' t1' t2' a1' a2'
             a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' E0 SPB LO0 LOSP HD HSZ HDL DAT LEN CLI AC ZF K TOPI MU1 WM1 MI1
             FRM2 E2 (L_fkeep _ _ _ _ _ _ _ FR2 KX) REL).
  - subst FFs. exact (FAKE A k Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s lo D SZ bs jx m1 s' m2 FF t0' t1' t2' a1' a2'
             a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' E0 SPB LO0 LOSP HD HSZ HDL DAT LEN CLI AC ZF K TOPI MU1 WM1 MI1
             FRM2 E2 FR2 FFP FFB FFM FFR2 FFC FFS FFa FFd FFb FFc HLD).
Qed.

End PCA.
