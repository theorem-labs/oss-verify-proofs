(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2AArr.v, SHA-256
   aeb6b9da9cd9e5b823c077ef9725ab9f684edee748c98d322b16d020f9f5d5a0 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/UwAKit.v, SHA-256
   0f72b59aabcae4652fa5233756bcf187a87942b1bf8754adf68326e97900e198 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfAPure.v, SHA-256
   8a892fd2c3f44125a50ab0c92db1362be346c9163ae685e02577244cb2c1be09 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAGlue_w7.v, SHA-256
   862854fdcb13da44e9da719dcdb52b5f48c0a202164ed1d44d63602dc796311c; 4 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2AArrAnd3More.v, SHA-256
   7ac4d9a298c2b2115f1f2d3898fb7e923325613a62929ac597a121381f449c84; with the module paths of this target. *)
(* 4 modules, each named after the file that it was; other files name them U2AArrAnd3More.<module>: U2AArr, UwAKit,
   IfAPure, InfAGlue_w7. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  MachineSteps_MStateAndPropExec MemAnd3More Cells MachineStepsAndNumberGoals RegsEquivAnd2More Arr ZifyLit Tac
  InitMem SysStepAndMonadX MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require
  InflateState.

Module U2AArr.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells MemAnd3More.Exec.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Fixpoint u16s (ws : list word) : list byte :=
  match ws with [] => [] | w :: ws' => le2 w ++ u16s ws' end.

Lemma u16s_length : forall ws, length (u16s ws) = (2 * length ws)%nat.
Proof. induction ws; cbn -[le2]; [reflexivity|]. rewrite app_length, length_le2, IHws. lia. Qed.
Lemma u16s_app : forall a b, u16s (a ++ b) = u16s a ++ u16s b.
Proof. induction a; intros; cbn -[le2]; [reflexivity|]. rewrite IHa, app_assoc. reflexivity. Qed.

Lemma u16s_split : forall ws i w, nth_error ws i = Some w ->
  exists pre post, ws = pre ++ w :: post /\ length pre = i /\
    u16s ws = u16s pre ++ le2 w ++ u16s post /\ length (u16s pre) = (2 * i)%nat.
Proof.
  intros ws i w H. destruct (nth_error_split _ _ _ H) as (pre & post & -> & Hlen).
  exists pre, post. rewrite u16s_app. cbn -[le2]. rewrite u16s_length. repeat split; lia.
Qed.

Lemma u16s_ext : forall l l', length l = length l' ->
  (forall k w w', nth_error l k = Some w -> nth_error l' k = Some w' -> le2 w = le2 w') -> u16s l = u16s l'.
Proof.
  induction l as [|x l IH]; intros [|y l'] HL HE; cbn -[le2] in *; try discriminate; [reflexivity|].
  rewrite (HE 0%nat x y eq_refl eq_refl). f_equal. apply IH; [lia|].
  intros k w w' H1 H2. exact (HE (S k) w w' H1 H2).
Qed.

Section WithSegs.
Variable segs : list Segment.

Definition u16arr (m : word -> option byte) (A : Z) (ws : list word) : Prop :=
  bytes_at segs m A (u16s ws) /\ wr_at segs m A (2 * Z.of_nat (length ws)).

Lemma u16arr_read : forall m A ws (i : Z) w a,
  u16arr m A ws -> nth_error ws (Z.to_nat i) = Some w -> (0 <= i)%Z -> a = wa (A + 2 * i) ->
  ov_read_bytes segs m a 2 = Some (le2 w).
Proof.
  intros m A ws i w a [Hb _] Hn Hi ->.
  destruct (u16s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (2 * i)%Z with (Z.of_nat (2 * Z.to_nat i))%Z by lia.
  rewrite (bytes_at_ov_read segs m A (u16s ws) (2 * Z.to_nat i) 2 Hb).
  2:{ rewrite Eu, !app_length, length_le2, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app, firstn_all2 by (rewrite length_le2; lia).
  rewrite length_le2, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

Lemma u16arr_store_ok : forall m A ws (i : Z) a,
  u16arr m A ws -> (0 <= i < Z.of_nat (length ws))%Z -> a = wa (A + 2 * i) ->
  store_ok segs m a 2 = true.
Proof. intros m A ws i a [_ Hw] Hi ->. eapply wr_at_store_ok; eauto; lia. Qed.

Lemma u16arr_write : forall m A ws (i : Z) (v : word),
  u16arr m A ws -> (0 <= i < Z.of_nat (length ws))%Z ->
  u16arr (write_to_mem m (wa (A + 2 * i)) (le2 v)) A (upd ws (Z.to_nat i) v).
Proof.
  intros m A ws i v [Hb Hw] Hi.
  destruct (upd_app_split ws (Z.to_nat i) v ltac:(lia)) as (pre & y & post & E & Hlen & Hupd).
  split.
  - eapply bytes_at_ext.
    { apply (bytes_at_write_inside segs m A (u16s ws) (2 * i) (le2 v) Hb); [lia|].
      rewrite length_le2, u16s_length. lia. }
    rewrite Hupd, E, !u16s_app. cbn [u16s].
    replace (Z.to_nat (2 * i)) with (length (u16s pre)) by (rewrite u16s_length; lia).
    apply upd_bytes_mid. rewrite !length_le2. reflexivity.
  - rewrite upd_length. apply wr_at_write. exact Hw.
Qed.

Lemma u16arr_frame : forall m A ws a xs,
  u16arr m A ws -> (0 <= a)%Z -> (a + Z.of_nat (length xs) <= 2^64)%Z ->
  (A + 2 * Z.of_nat (length ws) <= a \/ a + Z.of_nat (length xs) <= A)%Z ->
  u16arr (write_to_mem m (wa a) xs) A ws.
Proof.
  intros m A ws a xs [Hb Hw] ? ? ?. split; [|apply wr_at_write; assumption].
  apply bytes_at_write_other; try assumption. rewrite u16s_length. lia.
Qed.

Lemma u16arr_transport : forall W m m' A ws,
  u16arr m A ws -> munch W m m' -> wmono segs m m' ->
  disjoint_from W A (2 * Z.of_nat (length ws)) -> u16arr m' A ws.
Proof.
  intros W m m' A ws [Hb Hw] MU WM Hd. split.
  - eapply bytes_at_transport; eauto. rewrite u16s_length, Nat2Z.inj_mul. exact Hd.
  - eapply wr_at_transport; eauto.
Qed.

Lemma u16arr_ext : forall m A ws ws', u16arr m A ws -> u16s ws = u16s ws' -> length ws = length ws' -> u16arr m A ws'.
Proof. intros m A ws ws' [Hb Hw] E L. split; [rewrite <- E; exact Hb| rewrite <- L; exact Hw]. Qed.

End WithSegs.

Open Scope Z_scope.

Definition fws (f : Z -> Z) (n : nat) : list word := map (fun i => Z_to_bv 64 (f (Z.of_nat i))) (seq 0 n).
Definition fupd (f : Z -> Z) (i v : Z) : Z -> Z := fun j => if Z.eqb j i then v else f j.

Lemma fws_length : forall f n, length (fws f n) = n.
Proof. intros f n. unfold fws. rewrite map_length, seq_length. reflexivity. Qed.

Lemma fws_nth : forall f n k, (k < n)%nat -> nth_error (fws f n) k = Some (Z_to_bv 64 (f (Z.of_nat k))).
Proof.
  intros f n k H. unfold fws. rewrite nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec k n); [|lia]. reflexivity.
Qed.

Lemma fupd_same : forall f i v, fupd f i v i = v.
Proof. intros f i v. unfold fupd. rewrite Z.eqb_refl. reflexivity. Qed.
Lemma fupd_other : forall f i v j, j <> i -> fupd f i v j = f j.
Proof. intros f i v j H. unfold fupd. destruct (Z.eqb_spec j i); [contradiction| reflexivity]. Qed.

Lemma fws_upd_nth : forall f n i (v : word) x k w w',
  (i < n)%nat ->
  nth_error (upd (fws f n) i v) k = Some w -> nth_error (fws (fupd f (Z.of_nat i) x) n) k = Some w' ->
  (k = i -> w = v /\ w' = Z_to_bv 64 x) /\ (k <> i -> w = w').
Proof.
  intros f n i v x k w w' Hi H1 H2.
  assert (Hk : (k < n)%nat).
  { apply nth_error_lt in H2. rewrite fws_length in H2. exact H2. }
  rewrite fws_nth in H2 by exact Hk. inversion H2; subst w'; clear H2.
  split; intros E.
  - subst k. rewrite nth_error_upd_same in H1 by (rewrite fws_length; exact Hi). inversion H1; subst w.
    rewrite fupd_same. split; reflexivity.
  - rewrite nth_error_upd_other in H1 by (intros E'; apply E; symmetry; exact E').
    rewrite fws_nth in H1 by exact Hk. inversion H1; subst w.
    rewrite fupd_other by lia. reflexivity.
Qed.

Section FViews.
Variable segs : list Segment.

Definition f8arr (m : word -> option byte) (A : Z) (n : nat) (f : Z -> Z) : Prop :=
  u8arr segs m A (map (fun i => Z_to_bv 8 (f (Z.of_nat i))) (seq 0 n)).
Definition f16arr (m : word -> option byte) (A : Z) (n : nat) (f : Z -> Z) : Prop := u16arr segs m A (fws f n).
Definition f32arr (m : word -> option byte) (A : Z) (n : nat) (f : Z -> Z) : Prop := u32arr segs m A (fws f n).

Lemma f16arr_read : forall m A n f (i : Z) a,
  f16arr m A n f -> 0 <= i < Z.of_nat n -> a = wa (A + 2 * i) ->
  ov_read_bytes segs m a 2 = Some (le2 (Z_to_bv 64 (f i))).
Proof.
  intros m A n f i a H Hi Ea.
  eapply (u16arr_read segs m A (fws f n) i); [exact H| | lia| exact Ea].
  rewrite fws_nth by lia. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma f16arr_store_ok : forall m A n f (i : Z) a,
  f16arr m A n f -> 0 <= i < Z.of_nat n -> a = wa (A + 2 * i) -> store_ok segs m a 2 = true.
Proof. intros m A n f i a H Hi Ea. eapply u16arr_store_ok; [exact H| rewrite fws_length; exact Hi| exact Ea]. Qed.

Lemma f16arr_write : forall m A n f (i : Z) (v : word) x,
  f16arr m A n f -> 0 <= i < Z.of_nat n -> le2 v = le2 (Z_to_bv 64 x) ->
  f16arr (write_to_mem m (wa (A + 2 * i)) (le2 v)) A n (fupd f i x).
Proof.
  intros m A n f i v x H Hi Ev. unfold f16arr in *.
  pose proof (u16arr_write segs m A (fws f n) i v H ltac:(rewrite fws_length; exact Hi)) as W.
  eapply u16arr_ext; [exact W| | rewrite upd_length, !fws_length; reflexivity].
  apply u16s_ext; [rewrite upd_length, !fws_length; reflexivity|].
  intros k w w' H1 H2.
  replace i with (Z.of_nat (Z.to_nat i)) in H2 by lia.
  destruct (fws_upd_nth f n (Z.to_nat i) v x k w w' ltac:(lia) H1 H2) as [S D].
  destruct (Nat.eq_dec k (Z.to_nat i)) as [E|NE].
  - destruct (S E) as [-> ->]. exact Ev.
  - rewrite (D NE). reflexivity.
Qed.

Lemma f16arr_transport : forall W m m' A n f,
  f16arr m A n f -> munch W m m' -> wmono segs m m' -> disjoint_from W A (2 * Z.of_nat n) -> f16arr m' A n f.
Proof. intros W m m' A n f H MU WM D. eapply u16arr_transport; eauto. rewrite fws_length. exact D. Qed.
Lemma f32arr_transport : forall W m m' A n f,
  f32arr m A n f -> munch W m m' -> wmono segs m m' -> disjoint_from W A (4 * Z.of_nat n) -> f32arr m' A n f.
Proof. intros W m m' A n f H MU WM D. eapply u32arr_transport; eauto. rewrite fws_length. exact D. Qed.

Lemma f16arr_frame : forall m A n f a xs,
  f16arr m A n f -> 0 <= a -> a + Z.of_nat (length xs) <= 2^64 ->
  (A + 2 * Z.of_nat n <= a \/ a + Z.of_nat (length xs) <= A) ->
  f16arr (write_to_mem m (wa a) xs) A n f.
Proof. intros m A n f a xs H Ha Hl Hd. unfold f16arr in *. eapply u16arr_frame; eauto. rewrite fws_length. exact Hd. Qed.
Lemma f32arr_frame : forall m A n f a xs,
  f32arr m A n f -> 0 <= a -> a + Z.of_nat (length xs) <= 2^64 ->
  (A + 4 * Z.of_nat n <= a \/ a + Z.of_nat (length xs) <= A) ->
  f32arr (write_to_mem m (wa a) xs) A n f.
Proof. intros m A n f a xs H Ha Hl Hd. unfold f32arr in *. eapply u32arr_frame; eauto. rewrite fws_length. exact Hd. Qed.
Lemma f8arr_frame : forall m A n f a xs,
  f8arr m A n f -> 0 <= a -> a + Z.of_nat (length xs) <= 2^64 ->
  (A + Z.of_nat n <= a \/ a + Z.of_nat (length xs) <= A) ->
  f8arr (write_to_mem m (wa a) xs) A n f.
Proof. intros m A n f a xs H Ha Hl Hd. unfold f8arr in *. eapply u8arr_frame; eauto. rewrite length_map, length_seq. exact Hd. Qed.
Lemma f8arr_transport : forall W m m' A n f,
  f8arr m A n f -> munch W m m' -> wmono segs m m' -> disjoint_from W A (Z.of_nat n) -> f8arr m' A n f.
Proof. intros W m m' A n f H MU WM D. unfold f8arr in *. eapply u8arr_transport; eauto. rewrite length_map, length_seq. exact D. Qed.

Lemma f8arr_read : forall m A n f (i : Z) a,
  f8arr m A n f -> 0 <= i < Z.of_nat n -> a = wa (A + i) ->
  ov_read_bytes segs m a 1 = Some [Z_to_bv 8 (f i)].
Proof.
  intros m A n f i a H Hi Ea. unfold f8arr in H.
  eapply (u8arr_read segs m A _ i); [exact H| | lia| exact Ea].
  rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec (Z.to_nat i) n) as [_|X]; [| lia].
  cbn. rewrite Z2Nat.id by lia. reflexivity.
Qed.
Lemma f8arr_store_ok : forall m A n f (i : Z) a,
  f8arr m A n f -> 0 <= i < Z.of_nat n -> a = wa (A + i) -> store_ok segs m a 1 = true.
Proof. intros m A n f i a H Hi Ea. unfold f8arr in H. eapply u8arr_store_ok; [exact H| rewrite length_map, length_seq; exact Hi| exact Ea]. Qed.

Lemma f16arr_ext : forall m A n f g, f16arr m A n f -> (forall i, 0 <= i < Z.of_nat n -> f i = g i) -> f16arr m A n g.
Proof.
  intros m A n f g H E. unfold f16arr in *. replace (fws g n) with (fws f n); [exact H|].
  unfold fws. apply map_ext_in. intros k Hk. apply in_seq in Hk. rewrite E by lia. reflexivity.
Qed.
Lemma f32arr_ext : forall m A n f g, f32arr m A n f -> (forall i, 0 <= i < Z.of_nat n -> f i = g i) -> f32arr m A n g.
Proof.
  intros m A n f g H E. unfold f32arr in *. replace (fws g n) with (fws f n); [exact H|].
  unfold fws. apply map_ext_in. intros k Hk. apply in_seq in Hk. rewrite E by lia. reflexivity.
Qed.

End FViews.
End U2AArr.

Module UwAKit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr MemAnd3More.Bytes.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem
  SysStepAndMonadX.SysStep.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma zx32_small : forall e, 0 <= e < 4294967296 -> zx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof. intros e H. unfold zx32. rewrite unsigned_lit by lia. change (2^32) with 4294967296. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma sepI : forall a n b k, (a + n <= b \/ b + k <= a) ->
  0 <= a -> a + n <= 2^47 -> 0 <= b -> b + k <= 2^47 ->
  exists c : Z, 0 <= c <= 1 /\ a + n <= b + c * 2^48 /\ b + k <= a + (1 - c) * 2^48.
Proof. intros a n b k [H|H] ? ? ? ?; [exists 0| exists 1]; lia. Qed.

Section Blob.
Variable segs : list Segment.

Lemma rw_CB_sub : forall m A n bs k j,
  rw_cells segs m A [CB n bs] -> (k + j <= n)%nat ->
  rw_cells segs m (A + Z.of_nat k) [CB j (firstn j (skipn k bs))].
Proof.
  intros m A n bs k j [[Hwf Hb] Hw] Hk. cbn in Hwf. destruct Hwf as [Hl _].
  cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. cbn [cells_size csize] in Hw. rewrite Nat.add_0_r in Hw.
  split; [split|].
  - cbn. split; [| exact I]. rewrite firstn_length, skipn_length. lia.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r.
    rewrite <- (firstn_skipn k bs) in Hb. apply bytes_at_app in Hb. destruct Hb as [_ Hb].
    rewrite firstn_length in Hb. replace (Nat.min k (length bs)) with k in Hb by lia.
    rewrite <- (firstn_skipn j (skipn k bs)) in Hb. apply bytes_at_app in Hb. destruct Hb as [Hb _]. exact Hb.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. destruct Hw as (H0 & H1 & H). split; [lia|]. split; [lia|].
    intros i Hi. replace (A + Z.of_nat k + i) with (A + (Z.of_nat k + i)) by lia. apply H. lia.
Qed.

Lemma rw_CB_join3 : forall m A k j l b1 b2 b3,
  rw_cells segs m A [CB k b1] -> rw_cells segs m (A + Z.of_nat k) [CB j b2] -> rw_cells segs m (A + Z.of_nat k + Z.of_nat j) [CB l b3] ->
  rw_cells segs m A [CB (k + j + l) (b1 ++ b2 ++ b3)].
Proof.
  intros m A k j l b1 b2 b3 [[W1 B1] R1] [[W2 B2] R2] [[W3 B3] R3].
  cbn in W1, W2, W3. destruct W1 as [L1 _]. destruct W2 as [L2 _]. destruct W3 as [L3 _].
  cbn [cells_bytes cbytes] in B1, B2, B3. rewrite app_nil_r in B1, B2, B3.
  cbn [cells_size csize] in R1, R2, R3. rewrite Nat.add_0_r in R1, R2, R3.
  split; [split|].
  - cbn. split; [| exact I]. rewrite !app_length. lia.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply bytes_at_app. split; [exact B1|].
    rewrite L1. apply bytes_at_app. split; [exact B2|]. rewrite L2. exact B3.
  - cbn [cells_size csize]. rewrite Nat.add_0_r.
    destruct R1 as (A0 & A1 & H1). destruct R2 as (_ & A2 & H2). destruct R3 as (_ & A3 & H3).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_ge_dec i (Z.of_nat k)) as [C1|C1]; [apply H1; lia|].
    destruct (Z_lt_ge_dec i (Z.of_nat k + Z.of_nat j)) as [C2|C2].
    + replace (A + i) with (A + Z.of_nat k + (i - Z.of_nat k)) by lia. apply H2. lia.
    + replace (A + i) with (A + Z.of_nat k + Z.of_nat j + (i - Z.of_nat k - Z.of_nat j)) by lia. apply H3. lia.
Qed.

Lemma blob_bytes_at : forall m A n bs k j,
  rw_cells segs m A [CB n bs] -> (k + j <= n)%nat ->
  bytes_at segs m (A + Z.of_nat k) (firstn j (skipn k bs)) /\ length (firstn j (skipn k bs)) = j.
Proof.
  intros m A n bs k j H Hk. pose proof (rw_CB_sub m A n bs k j H Hk) as [[Hwf Hb] _].
  cbn in Hwf. destruct Hwf as [Hl _]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. split; [exact Hb| exact Hl].
Qed.

Lemma blob_split3 : forall m A N bs k j,
  rw_cells segs m A [CB (Z.to_nat N) bs] -> 0 <= k -> 0 <= j -> k + j <= N ->
  exists b1 b2 b3, rw_cells segs m A [CB (Z.to_nat k) b1] /\ rw_cells segs m (A + k) [CB (Z.to_nat j) b2]
                   /\ rw_cells segs m (A + k + j) [CB (Z.to_nat (N - k - j)) b3].
Proof.
  intros m A N bs k j H K0 J0 KJ.
  exists (firstn (Z.to_nat k) (skipn 0 bs)), (firstn (Z.to_nat j) (skipn (Z.to_nat k) bs)),
         (firstn (Z.to_nat (N - k - j)) (skipn (Z.to_nat (k + j)) bs)).
  split; [| split].
  - pose proof (rw_CB_sub m A _ bs 0 (Z.to_nat k) H ltac:(lia)) as X. change (Z.of_nat 0) with 0 in X. rewrite Z.add_0_r in X. exact X.
  - pose proof (rw_CB_sub m A _ bs (Z.to_nat k) (Z.to_nat j) H ltac:(lia)) as X. rewrite Z2Nat.id in X by lia. exact X.
  - pose proof (rw_CB_sub m A _ bs (Z.to_nat (k + j)) (Z.to_nat (N - k - j)) H ltac:(lia)) as X. rewrite Z2Nat.id in X by lia.
    replace (A + (k + j)) with (A + k + j) in X by lia. exact X.
Qed.

Lemma blob_join3 : forall m A N k j b1 b2 b3,
  0 <= k -> 0 <= j -> k + j <= N ->
  rw_cells segs m A [CB (Z.to_nat k) b1] -> rw_cells segs m (A + k) [CB (Z.to_nat j) b2] ->
  rw_cells segs m (A + k + j) [CB (Z.to_nat (N - k - j)) b3] ->
  rw_cells segs m A [CB (Z.to_nat N) (b1 ++ b2 ++ b3)].
Proof.
  intros m A N k j b1 b2 b3 K0 J0 KJ H1 H2 H3.
  pose proof (rw_CB_join3 m A (Z.to_nat k) (Z.to_nat j) (Z.to_nat (N - k - j)) b1 b2 b3 H1) as X.
  rewrite !Z2Nat.id in X by lia. specialize (X H2 H3).
  replace (Z.to_nat k + Z.to_nat j + Z.to_nat (N - k - j))%nat with (Z.to_nat N) in X by lia. exact X.
Qed.

Lemma blob_src : forall m A N bs k j,
  rw_cells segs m A [CB (Z.to_nat N) bs] -> 0 <= k -> 0 <= j -> k + j <= N ->
  exists src, bytes_at segs m (A + k) src /\ length src = Z.to_nat j.
Proof.
  intros m A N bs k j H K0 J0 KJ.
  destruct (blob_bytes_at m A _ bs (Z.to_nat k) (Z.to_nat j) H ltac:(lia)) as [B L].
  rewrite Z2Nat.id in B by lia. eexists. split; [exact B| exact L].
Qed.
End Blob.
End UwAKit.

Module IfAPure.
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem.
Import MachineStepsAndNumberGoals.ZBridge.
Import InflateState.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma pow2_pos : forall k, 0 <= k -> 0 < 2 ^ k.
Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.
Lemma pow2_le : forall a b, 0 <= a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros. apply Z.pow_le_mono_r; lia. Qed.
Lemma pow2_15 : forall k, 0 <= k <= 15 -> 1 <= 2 ^ k <= 32768.
Proof. intros k Hk. split; [pose proof (pow2_pos k ltac:(lia)); lia | change 32768 with (2 ^ 15); apply pow2_le; lia]. Qed.
Lemma pow2_40 : forall b, 0 <= b <= 40 -> 1 <= 2 ^ b <= 1099511627776.
Proof. intros b Hb. split; [pose proof (pow2_pos b ltac:(lia)); lia | change 1099511627776 with (2 ^ 40); apply pow2_le; lia]. Qed.

Lemma mask_sllw : forall k, 0 <= k <= 30 ->
  Z.lxor (bv_swrap 32 (Z.shiftl 18446744073709551615 (k mod 32)) mod 18446744073709551616) 18446744073709551615 = 2 ^ k - 1.
Proof.
  intros k Hk. replace k with (Z.of_nat (Z.to_nat k)) by lia.
  assert (H : (Z.to_nat k <= 30)%nat) by lia. revert H. generalize (Z.to_nat k). clear. intros j H.
  do 31 (destruct j as [|j]; [vm_compute; reflexivity|]). lia.
Qed.
Lemma land_mask_mod : forall h k, 0 <= k -> Z.land h (2 ^ k - 1) = h mod 2 ^ k.
Proof. intros h k Hk. replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; lia). apply Z.land_ones. exact Hk. Qed.
Lemma mod_pow2_bound : forall h k, 0 <= k -> 0 <= h mod 2 ^ k < 2 ^ k.
Proof. intros h k Hk. apply Z.mod_pos_bound. apply pow2_pos; lia. Qed.
Lemma srl_div : forall h k, 0 <= k < 64 -> Z.shiftr h (k mod 64) = h / 2 ^ k.
Proof. intros h k Hk. rewrite Z.mod_small by lia. apply Z.shiftr_div_pow2. lia. Qed.
Lemma drop_bound : forall h b k, 0 <= k <= b -> 0 <= h < 2 ^ b -> 0 <= h / 2 ^ k < 2 ^ (b - k).
Proof.
  intros h b k Hk Hh. pose proof (pow2_pos k ltac:(lia)).
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia. replace (k + (b - k)) with b by lia. lia.
Qed.
Lemma shl_byte : forall c b, 0 <= b < 64 -> Z.shiftl c (b mod 64) = c * 2 ^ b.
Proof. intros c b Hb. rewrite Z.mod_small by lia. apply Z.shiftl_mul_pow2. lia. Qed.
Lemma pull_bound : forall h b c, 0 <= b -> 0 <= h < 2 ^ b -> 0 <= c < 256 -> 0 <= h + c * 2 ^ b < 2 ^ (b + 8).
Proof.
  intros h b c Hb Hh Hc. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. pose proof (pow2_pos b Hb). nia.
Qed.
Lemma pull2_bound : forall h b c0 c1, 0 <= b -> 0 <= h < 2 ^ b -> 0 <= c0 < 256 -> 0 <= c1 < 256 ->
  0 <= h + c0 * 2 ^ b + c1 * 2 ^ (b + 8) < 2 ^ (b + 16).
Proof.
  intros h b c0 c1 Hb Hh H0 H1. pose proof (pull_bound h b c0 Hb Hh H0) as A.
  pose proof (pull_bound (h + c0 * 2 ^ b) (b + 8) c1 ltac:(lia) A H1) as B. replace (b + 8 + 8) with (b + 16) in B by lia. lia.
Qed.
Lemma lor_16 : forall b, 0 <= b < 16 -> Z.lor b 16 = b + 16.
Proof.
  intros b Hb. replace b with (Z.of_nat (Z.to_nat b)) by lia.
  assert (H : (Z.to_nat b <= 15)%nat) by lia. revert H. generalize (Z.to_nat b). clear. intros j H.
  do 16 (destruct j as [|j]; [vm_compute; reflexivity|]). lia.
Qed.
Lemma land_255_id : forall x, 0 <= x < 256 -> Z.land x 255 = x.
Proof. intros x Hx. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma land_7_mod : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x Hx. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma shl2 : forall x, Z.shiftl x 2 = 4 * x.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. lia. Qed.

Lemma zx16_small : forall e, 0 <= e < 65536 -> zx16 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof. intros e H. unfold zx16. rewrite unsigned_lit by lia. change (2 ^ 16) with 65536. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma zx32_small : forall e, 0 <= e < 4294967296 -> zx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof. intros e H. unfold zx32. rewrite unsigned_lit by lia. change (2^32) with 4294967296. rewrite Z.mod_small by lia. reflexivity. Qed.

Definition fupd8 (f : Z -> Z) (i v : Z) : Z -> Z := fun j => if Z.eqb j i then v else f j.
Lemma fupd8_range : forall (f : Z -> Z) i v N, (forall j, 0 <= j < N -> 0 <= f j < 256) -> 0 <= v < 256 ->
  forall j, 0 <= j < N -> 0 <= fupd8 f i v j < 256.
Proof. intros f i v N Hf Hv j Hj. unfold fupd8. destruct (Z.eqb_spec j i); [lia| apply Hf; lia]. Qed.

Lemma code_op_range : forall c, 0 <= code_op c < 256.
Proof. intros c. unfold code_op. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma code_bits_range : forall c, 0 <= code_bits c < 256.
Proof. intros c. unfold code_bits. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma code_val_range : forall c, 0 <= code_val c < 65536.
Proof. intros c. unfold code_val. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma u8_val : forall x, 0 <= x < 256 -> bv_unsigned (Z_to_bv 8 x) = x.
Proof. intros x H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia. Qed.
End IfAPure.

Module InfAGlue_w7.
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem.
Import MachineStepsAndNumberGoals.ZBridge.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma mask_sllw : forall k, 0 <= k <= 30 ->
  Z.lxor (bv_swrap 32 (Z.shiftl 18446744073709551615 (k mod 32)) mod 18446744073709551616) 18446744073709551615 = 2 ^ k - 1.
Proof.
  intros k Hk. replace k with (Z.of_nat (Z.to_nat k)) by lia.
  assert (H : (Z.to_nat k <= 30)%nat) by lia. revert H. generalize (Z.to_nat k). clear. intros j H.
  do 31 (destruct j as [|j]; [vm_compute; reflexivity|]). lia.
Qed.
Lemma land_mask_mod : forall h k, 0 <= k -> Z.land h (2 ^ k - 1) = h mod 2 ^ k.
Proof. intros h k Hk. replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; lia). apply Z.land_ones. exact Hk. Qed.
Lemma land_mask_mod' : forall h k, 0 <= k -> Z.land (2 ^ k - 1) h = h mod 2 ^ k.
Proof. intros h k Hk. rewrite Z.land_comm. apply land_mask_mod. exact Hk. Qed.
Lemma srl_div : forall h k, 0 <= k < 64 -> Z.shiftr h (k mod 64) = h / 2 ^ k.
Proof. intros h k Hk. rewrite Z.mod_small by lia. apply Z.shiftr_div_pow2. lia. Qed.
Lemma drop_bound : forall h b k, 0 <= k <= b -> 0 <= h < 2 ^ b -> 0 <= h / 2 ^ k < 2 ^ (b - k).
Proof.
  intros h b k Hk Hh. assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia. replace (k + (b - k)) with b by lia. lia.
Qed.
Lemma mod_pow2_bound : forall h k, 0 <= k -> 0 <= h mod 2 ^ k < 2 ^ k.
Proof. intros h k Hk. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. Qed.
Lemma pow2_le_15 : forall k, 0 <= k <= 15 -> 1 <= 2 ^ k <= 32768.
Proof. intros k Hk. split; [assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia); lia | change 32768 with (2 ^ 15); apply Z.pow_le_mono_r; lia]. Qed.
Lemma bits_mask_sllw : forall h k, 0 <= k <= 30 ->
  Z.land h (Z.lxor (bv_swrap 32 (Z.shiftl 18446744073709551615 (k mod 32)) mod 18446744073709551616) 18446744073709551615) = h mod 2 ^ k.
Proof. intros h k Hk. rewrite mask_sllw by lia. apply land_mask_mod. lia. Qed.
Lemma pull_bound : forall h b c, 0 <= b -> 0 <= h < 2 ^ b -> 0 <= c < 256 -> 0 <= h + c * 2 ^ b < 2 ^ (b + 8).
Proof.
  intros h b c Hb Hh Hc. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
  assert (0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.
Lemma zx32_small : forall e, 0 <= e < 4294967296 -> zx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof. intros e H. unfold zx32. rewrite unsigned_lit by lia. change (2^32) with 4294967296. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma shl2 : forall x, Z.shiftl x 2 = 4 * x.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. lia. Qed.
Lemma root_idx : forall h k, 0 <= k -> Z.land (2 ^ k - 1) h = h mod 2 ^ k.
Proof. intros. apply land_mask_mod'. assumption. Qed.
Lemma u8_lit : forall x, 0 <= x < 256 -> bv_unsigned (Z_to_bv 8 x) = x.
Proof. intros x H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia. Qed.
Lemma zx16_small : forall e, 0 <= e < 65536 -> zx16 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof. intros e H. unfold zx16. rewrite unsigned_lit by lia. change (2^16) with 65536. rewrite Z.mod_small by lia. reflexivity. Qed.
End InfAGlue_w7.
