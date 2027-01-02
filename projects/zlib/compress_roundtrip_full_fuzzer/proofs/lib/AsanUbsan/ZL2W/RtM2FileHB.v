(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2FileHB — NEW (       ,           ; the RT-both FileB port,           s2): RtM2FileB's helper lemmas.
      Local B copies of the image-generic A helpers RtM2FileA reads from UA_rt_entry_plan (the C1 cell lemmas, here
      fb_ names), UA_rt_plan_chainA (rwc_* / roc_* / pca_* / pca_munch_split) and RtM2WholeA (ws_* / wa_sh_* /
      wa_plan_xport, wa_sh_out), restated over psegs := RtImageB.rtb_psegs with their A proofs.  The A frame-shadow
      list (RtM3DefsA.fb_sh_in) is UB_rt_entry_plan's lfb_sh1 at B: 196 bytes on the v6 frame (       , G8 of                  the
      old frame had 176; the 176-byte constants below are now 196, the frame 1568 bytes): [fb_sh_in]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.StrFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2KitB
  AsanUbsan.ZL2W.RtM2KitB2 AsanUbsan.ZL2W.RtM2KitB3 AsanUbsan.ZL2W.UB_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_entry_plan AsanUbsan.ZL2W.UB_run_end AsanUbsan.ZL2W.UB_rt_piece
  AsanUbsan.ZL2W.UB_rt_settings_decode AsanUbsan.ZL2W.UB_rt_entry_plan Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB AsanUbsan.ZL2W.RtM2FsB
  AsanUbsan.ZL2W.RtM3DefsPB AsanUbsan.ZL2W.RtM3DefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain Core.ZL2W.U_cells_conv.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** 1. UA_rt_entry_plan's C1 cell lemmas (generic in the segments), as fb_* *)
Definition fb_b (x : Z) : byte := Z_to_bv 8 x.
Lemma fb_c1_bytes : forall bs, cells_bytes (map C1 bs) = bs.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma fb_c1_size : forall bs, cells_size (map C1 bs) = length bs.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma fb_c1_wf : forall bs, cells_wf (map C1 bs).
Proof. induction bs as [|b bs IH]; cbn; [exact I|]. split; [exact I|exact IH]. Qed.
Lemma fb_cb_to_c1 : forall segs m A n bs, rw_cells segs m A [CB n bs] ->
  length bs = n /\ rw_cells segs m A (map C1 bs).
Proof.
  intros segs m A n bs [[Hwf Hb] Hw]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [Hl _].
  cbn [cells_bytes cbytes cells_size csize] in Hb, Hw. rewrite app_nil_r in Hb. rewrite Nat.add_0_r in Hw.
  split; [exact Hl|]. split; [split|].
  - apply fb_c1_wf.
  - rewrite fb_c1_bytes. exact Hb.
  - rewrite fb_c1_size, Hl. exact Hw.
Qed.
Lemma fb_c1_to_cb : forall segs m A bs, rw_cells segs m A (map C1 bs) -> rw_cells segs m A [CB (length bs) bs].
Proof.
  intros segs m A bs [[_ Hb] Hw]. rewrite fb_c1_bytes in Hb. rewrite fb_c1_size in Hw.
  split; [split|].
  - cbn. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hb.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact Hw.
Qed.

Lemma fb_cells_mid : forall segs m A pre mid post, cells_at segs m A (pre ++ mid ++ post) ->
  cells_at segs m (A + Z.of_nat (cells_size pre)) mid.
Proof.
  intros segs m A pre mid post [Hwf Hb].
  apply cells_wf_app in Hwf as [Wp Wr]. apply cells_wf_app in Wr as [Wm Wq].
  split; [exact Wm|].
  unfold bytes_at in Hb |- *. destruct Hb as (H0 & H1 & H2).
  rewrite !cells_bytes_app, !app_length in H1.
  rewrite <- (cells_bytes_length pre Wp).
  split; [lia|]. split; [lia|].
  intros i Hi.
  assert (Hi2 : (length (cells_bytes pre) + i < length (cells_bytes (pre ++ mid ++ post)))%nat)
    by (rewrite !cells_bytes_app, !app_length; lia).
  specialize (H2 _ Hi2).
  rewrite !cells_bytes_app in H2.
  rewrite nth_error_app2 in H2 by lia.
  replace (length (cells_bytes pre) + i - length (cells_bytes pre))%nat with i in H2 by lia.
  rewrite nth_error_app1 in H2 by lia.
  rewrite <- H2. f_equal. f_equal. lia.
Qed.

(** ** 2. UA_rt_plan_chainA's cell and shadow helpers *)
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

Lemma pca_ro_agree : forall (m m' : mem) A cs,
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> m' (wa (A + i)) = m (wa (A + i))) ->
  ro_cells psegs m A cs -> ro_cells psegs m' A cs.
Proof.
  intros m m' A cs E [W (B0 & B1 & B2)].
  pose proof (cells_bytes_length cs W) as L.
  split; [exact W|]. split; [exact B0|]. split; [exact B1|]. intros i Hi. specialize (B2 i Hi). unfold mrd in *.
  rewrite E by lia. exact B2.
Qed.

(** ** 3. RtM2WholeA's helpers; the frame-shadow list at B *)
Definition fb_sh_in : list byte := lfb_sh1.
Definition fb_sh_cells : list cell := map C1 fb_sh_in.
Definition fb_sh_run : list cell :=
  map C1 (firstn 4 fb_sh_in ++ repeat (Z_to_bv 8 0) 40 ++ skipn 44 fb_sh_in).
Lemma wa_sh_split : forall (m : mem) A (l : list byte), (44 <= length l)%nat ->
  rw_cells psegs m A (map C1 l) ->
  rw_cells psegs m A (map C1 (firstn 4 l)) /\ rw_cells psegs m (A + 4) [CB 40 (firstn 40 (skipn 4 l))]
  /\ rw_cells psegs m (A + 44) (map C1 (skipn 44 l)).
Proof.
  intros m A l HL H.
  rewrite <- (firstn_skipn 4 l) in H. rewrite map_app in H. apply rwc_app in H. destruct H as [H1 H].
  rewrite fb_c1_size, length_firstn in H. replace (Init.Nat.min 4 (length l)) with 4%nat in H by lia.
  rewrite <- (firstn_skipn 40 (skipn 4 l)) in H. rewrite map_app in H. apply rwc_app in H. destruct H as [H2 H3].
  rewrite fb_c1_size, length_firstn, length_skipn in H3.
  replace (Init.Nat.min 40 (length l - 4)) with 40%nat in H3 by lia. rewrite skipn_skipn in H3.
  replace (40 + 4)%nat with 44%nat in H3 by lia.
  split; [exact H1|]. split.
  - apply fb_c1_to_cb in H2. rewrite length_firstn, length_skipn in H2.
    replace (Init.Nat.min 40 (length l - 4)) with 40%nat in H2 by lia. eapply rwc_eq; [exact H2| reflexivity].
  - eapply rwc_eq; [exact H3| lia].
Qed.

Lemma wa_sh_join : forall (m : mem) A (l1 l2 l3 : list byte), length l1 = 4%nat -> length l2 = 40%nat ->
  rw_cells psegs m A (map C1 l1) -> rw_cells psegs m (A + 4) (map C1 l2) -> rw_cells psegs m (A + 44) (map C1 l3) ->
  rw_cells psegs m A (map C1 (l1 ++ l2 ++ l3)).
Proof.
  intros m A l1 l2 l3 L1 L2 H1 H2 H3. rewrite !map_app.
  eapply rwc_join; [exact H1| | rewrite fb_c1_size, L1; reflexivity].
  eapply rwc_join; [exact H2| | rewrite fb_c1_size, L2; reflexivity].
  eapply rwc_eq; [exact H3| lia].
Qed.

Lemma wa_sh_in_len : length fb_sh_in = 196%nat. Proof. reflexivity. Qed.

(** ri_preA's shadow (d4): the first 175 bytes, and the last one apart *)
Lemma wa_run_split : forall (m : mem) A, rw_cells psegs m A fb_sh_run ->
  rw_cells psegs m A (firstn 175 fb_sh_run) /\ rw_cells psegs m (A + 175) (skipn 175 fb_sh_run).
Proof.
  intros m A H. rewrite <- (firstn_skipn 175 fb_sh_run) in H. apply rwc_app in H. destruct H as [H1 H2].
  split; [exact H1|]. eapply rwc_eq; [exact H2|].
  assert (E : Z.of_nat (cells_size (firstn 175 fb_sh_run)) = 175) by (vm_compute; reflexivity). lia.
Qed.

(** the words at S1 + 56 the dispatch reads: the plan and frame pointers, the cursor *)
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

Lemma ws_lfs : forall k n, (k + n <= 196)%nat -> length (firstn n (skipn k fb_sh_in)) = n.
Proof. intros k n H. rewrite length_firstn, length_skipn, wa_sh_in_len. lia. Qed.

(** a piece of the frame's 196 shadow bytes as fb_sh_in has them *)
Lemma ws_sh_cut : forall (m : mem) A k n, rw_cells psegs m A fb_sh_cells -> (k + n <= 196)%nat ->
  rw_cells psegs m (A + Z.of_nat k) [CB n (firstn n (skipn k fb_sh_in))].
Proof.
  intros m A k n H Hkn. unfold fb_sh_cells in H. apply fb_c1_to_cb in H. rewrite wa_sh_in_len in H.
  exact (rwc_cut m A 196 fb_sh_in k n H Hkn).
Qed.

Lemma ws_c1_join : forall (m : mem) A B l1 l2, rw_cells psegs m A (map C1 l1) -> B = A + Z.of_nat (length l1) ->
  rw_cells psegs m B (map C1 l2) -> rw_cells psegs m A (map C1 (l1 ++ l2)).
Proof.
  intros m A B l1 l2 H1 E H2. rewrite map_app. eapply rwc_join; [exact H1| exact H2| rewrite fb_c1_size; exact E].
Qed.

Lemma ws_cb_c1 : forall (m : mem) A n bs, rw_cells psegs m A [CB n bs] -> rw_cells psegs m A (map C1 bs).
Proof. intros m A n bs H. exact (proj2 (fb_cb_to_c1 _ _ _ _ _ H)). Qed.

(** ri_preA's 175 shadow bytes after the one-shot pass: fb_sh_in with the run's 40 cleared and destLen's, dlen's
    and slen's bytes (52, 56, 60) poisoned again *)
Lemma ws_run_eq : firstn 175 fb_sh_run =
  map C1 (firstn 4 (skipn 0 fb_sh_in) ++ repeat (Z_to_bv 8 0) 40 ++ firstn 8 (skipn 44 fb_sh_in)
          ++ [nth 52 fb_sh_in z8] ++ firstn 3 (skipn 53 fb_sh_in) ++ [nth 56 fb_sh_in z8]
          ++ firstn 3 (skipn 57 fb_sh_in) ++ [nth 60 fb_sh_in z8] ++ firstn 114 (skipn 61 fb_sh_in)).
Proof. vm_compute. reflexivity. Qed.

Lemma ws_run_last : skipn 175 fb_sh_run = map C1 (firstn 21 (skipn 175 fb_sh_in)).
Proof. vm_compute. reflexivity. Qed.

Lemma ws_cons : forall (m : mem) A B c cs, rw_cells psegs m A [c] -> B = A + Z.of_nat (csize c) ->
  rw_cells psegs m B cs -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A B c cs H1 E H2. change (c :: cs) with ([c] ++ cs).
  eapply rwc_join; [exact H1| exact H2| cbn [cells_size]; lia].
Qed.

Lemma ws_b248 : forall k, (k = 52 \/ k = 56 \/ k = 60)%nat -> Z_to_bv 8 (-8) = nth k fb_sh_in z8.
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
  intros W K m m' B cs AO H HK D. apply (pca_ro_agree m m' B cs); [| exact H].
  intros i Hi. destruct H as [Hwf (Ha & Hl & _)]. pose proof (cells_bytes_length cs Hwf) as L.
  apply AO; rewrite wa_unsigned by lia; [apply HK; lia| eapply disjoint_outside; [exact D| lia]].
Qed.

(** a zero shadow byte written as a one-byte block *)
Lemma ws_zsh1 : forall (m : mem) A, rw_cells psegs m (shad A) [CB 1 [Z_to_bv 8 0]] -> zshR psegs m A 1.
Proof. intros m A [[_ H] _]. unfold zshR. cbn [cells_bytes cbytes app] in H. exact H. Qed.

(** ** 2. The pass *)

