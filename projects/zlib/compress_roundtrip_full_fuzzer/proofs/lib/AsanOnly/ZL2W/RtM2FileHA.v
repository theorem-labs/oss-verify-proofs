(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2FileHA — NEW (         , group A8 of               ,           ): the A twin of the B kit
      ZL2W/RtM2FileHB.v.  The image-generic helpers the A file composition (ZL2W/RtM2FileA) reads, copied WORD FOR WORD
      (same statements, same proofs) from UA_rt_plan_chainA section 1 and its munch / agree lemmas, and from
      RtM2WholeA section 1, so that the file composition waits only on green files.  [wa_sh_out] is restated for the
      v6 frame (1568 bytes, 196 shadow bytes), as        's RtM2FileHB has it. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtM2KitA
  AsanOnly.ZL2W.RtM2KitA2 AsanOnly.ZL2W.RtM2KitA3 AsanOnly.ZL2W.UA_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_entry_plan Asan.ZL2W.UA_run_end Asan.ZL2W.UA_rt_piece
  AsanOnly.ZL2W.UA_rt_settings_decode AsanOnly.ZL2W.UA_rt_entry_plan Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.RtM2MemDefsA AsanOnly.ZL2W.RtM2FsA
  AsanOnly.ZL2W.RtM3DefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain Core.ZL2W.U_cells_conv.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** 1. UA_rt_plan_chainA's section 1 (cells, munch, shadow arithmetic), word for word *)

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

(** ** 2. UA_rt_plan_chainA's munch / agree lemmas, word for word *)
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

(** ** 3. RtM2WholeA's generic helpers, word for word; wa_sh_out on the v6 frame *)
(** an 8-aligned frame's granules: a byte outside the frame has its shadow outside the frame's shadow (v6 frame) *)
Lemma wa_sh_out : forall FR x, FR mod 8 = 0 -> (x < FR \/ FR + 1568 <= x) ->
  shad x + 1 <= shad FR \/ shad FR + 196 <= shad x.
Proof. intros FR x H1 H2. unfold shad. Z.div_mod_to_equations. lia. Qed.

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

Lemma ws_c1_join : forall (m : mem) A B l1 l2, rw_cells psegs m A (map C1 l1) -> B = A + Z.of_nat (length l1) ->
  rw_cells psegs m B (map C1 l2) -> rw_cells psegs m A (map C1 (l1 ++ l2)).
Proof.
  intros m A B l1 l2 H1 E H2. rewrite map_app. eapply rwc_join; [exact H1| exact H2| rewrite lfa_c1_size; exact E].
Qed.

Lemma ws_cb_c1 : forall (m : mem) A n bs, rw_cells psegs m A [CB n bs] -> rw_cells psegs m A (map C1 bs).
Proof. intros m A n bs H. exact (proj2 (lfa_cb_to_c1 _ _ _ _ _ H)). Qed.

Lemma ws_cons : forall (m : mem) A B c cs, rw_cells psegs m A [c] -> B = A + Z.of_nat (csize c) ->
  rw_cells psegs m B cs -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A B c cs H1 E H2. change (c :: cs) with ([c] ++ cs).
  eapply rwc_join; [exact H1| exact H2| cbn [cells_size]; lia].
Qed.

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
  intros W K m m' B cs AO H HK D. apply (pca_ro_agree m m' B cs); [| exact H].
  intros i Hi. destruct H as [Hwf (Ha & Hl & _)]. pose proof (cells_bytes_length cs Hwf) as L.
  apply AO; rewrite wa_unsigned by lia; [apply HK; lia| eapply disjoint_outside; [exact D| lia]].
Qed.

Lemma ws_zsh1 : forall (m : mem) A, rw_cells psegs m (shad A) [CB 1 [Z_to_bv 8 0]] -> zshR psegs m A 1.
Proof. intros m A [[_ H] _]. unfold zshR. cbn [cells_bytes cbytes app] in H. exact H. Qed.

