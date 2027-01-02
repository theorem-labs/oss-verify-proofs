(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_base.v, SHA-256
   6503ad5cc43832c6a851dffebb5dbcfde486d04cef1bf58a784baa34a7c29f0e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfATables.v, SHA-256
   ad968d9a02fa25c89a75b7001459bc197b060e8127e4b8bd9c1427614831a963; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfATablesAndIfA_base.v, SHA-256
   29f897549251b6368e685474d6b61f0b8205386614f1209dba1e4718305f3e89; one module of it, as a file of its own; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date; comments
   reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfATables.v, SHA-256
   05e51f0df570deddb7d2d39c208e530b5cd5e183d7e77a520bc9c5cff1129bde; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import
  LiaTuning.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  Cells.
Import MemAnd3More.Mem Cells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr
  RegsEquivAnd2More.
Import Arr RegsEquivAnd2More.Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require Import ZIface InflateState Inftrees.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AArrAnd3More.
Import U2AArrAnd3More.U2AArr.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require InfATables_general.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition zw (l : list Z) : list word := map (Z_to_bv 64) l.
Lemma zw_length : forall l, length (zw l) = length l.
Proof. intros. unfold zw. apply length_map. Qed.

Section WithSegs.
Variable segs : list Segment.

Lemma u32s_read_sub : forall m A ws (i : Z) w (k len : nat),
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> (k + len <= 4)%nat ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 4 * i + Z.of_nat k)) len = Some (firstn len (skipn k (le4 w))).
Proof.
  intros m A ws i w k len Hb Hn Hi Hk.
  destruct (u32s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (A + 4 * i + Z.of_nat k) with (A + Z.of_nat (4 * Z.to_nat i + k)) by lia.
  change (Z_to_bv 64 (A + Z.of_nat (4 * Z.to_nat i + k))) with (wa (A + Z.of_nat (4 * Z.to_nat i + k))).
  rewrite (bytes_at_ov_read segs m A (u32s ws) (4 * Z.to_nat i + k) len Hb).
  2:{ rewrite Eu, !length_app, length_le4, Hlu. lia. }
  rewrite Eu. f_equal.
  rewrite skipn_app. rewrite (skipn_all2 (u32s pre)) by lia. rewrite Hlu.
  replace (4 * Z.to_nat i + k - 4 * Z.to_nat i)%nat with k by lia. rewrite app_nil_l.
  rewrite skipn_app, length_le4. replace (k - 4)%nat with 0%nat by lia. rewrite skipn_O.
  rewrite firstn_app, length_skipn, length_le4. replace (len - (4 - k))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

Lemma le4_bytes : forall c, le4 (Z_to_bv 64 c) =
  [Z_to_bv 8 (bv_unsigned (Z_to_bv 64 c)); Z_to_bv 8 (Z.shiftr (bv_unsigned (Z_to_bv 64 c)) 8);
   Z_to_bv 8 (Z.shiftr (Z.shiftr (bv_unsigned (Z_to_bv 64 c)) 8) 8); Z_to_bv 8 (Z.shiftr (Z.shiftr (Z.shiftr (bv_unsigned (Z_to_bv 64 c)) 8) 8) 8)].
Proof. intros c. reflexivity. Qed.

Lemma bv8_land : forall z, Z_to_bv 8 z = Z_to_bv 8 (Z.land z 255).
Proof.
  intros z. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2^8) with 256. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma code_read_op : forall m A ws (i c : Z),
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some (Z_to_bv 64 c) -> 0 <= i -> 0 <= c < 4294967296 ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 4 * i)) 1 = Some [Z_to_bv 8 (code_op c)].
Proof.
  intros m A ws i c Hb Hn Hi Hc. pose proof (u32s_read_sub m A ws i _ 0 1 Hb Hn Hi ltac:(lia)) as R.
  rewrite Z.add_0_r in R. rewrite R, le4_bytes. cbn [firstn skipn]. rewrite unsigned_lit by lia. unfold code_op. rewrite <- bv8_land. reflexivity.
Qed.
Lemma code_read_bits : forall m A ws (i c : Z),
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some (Z_to_bv 64 c) -> 0 <= i -> 0 <= c < 4294967296 ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 4 * i + 1)) 1 = Some [Z_to_bv 8 (code_bits c)].
Proof.
  intros m A ws i c Hb Hn Hi Hc. pose proof (u32s_read_sub m A ws i _ 1 1 Hb Hn Hi ltac:(lia)) as R.
  change (Z.of_nat 1) with 1 in R. rewrite R, le4_bytes. cbn [firstn skipn]. rewrite unsigned_lit by lia. unfold code_bits. rewrite <- bv8_land. reflexivity.
Qed.
Lemma code_read_val : forall m A ws (i c : Z),
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some (Z_to_bv 64 c) -> 0 <= i -> 0 <= c < 4294967296 ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 4 * i + 2)) 2 = Some (le2 (Z_to_bv 64 (code_val c))).
Proof.
  intros m A ws i c Hb Hn Hi Hc. pose proof (u32s_read_sub m A ws i _ 2 2 Hb Hn Hi ltac:(lia)) as R.
  change (Z.of_nat 2) with 2 in R. rewrite R, le4_bytes. cbn [firstn skipn]. rewrite unsigned_lit by lia.
  unfold le2. assert (V : 0 <= code_val c < 65536).
  { unfold code_val. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  rewrite unsigned_lit by lia. cbn [Z_to_le_bytes]. unfold code_val.
  f_equal. f_equal; [| f_equal]; apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 8) with 256;
    change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; rewrite !Z.shiftr_div_pow2 by lia; change (2^8) with 256; change (2^16) with 65536;
    Z.div_mod_to_equations; lia.
Qed.

Lemma f32arr_nth : forall f n (i : Z), 0 <= i < Z.of_nat n -> nth_error (fws f n) (Z.to_nat i) = Some (Z_to_bv 64 (f i)).
Proof. intros f n i Hi. rewrite fws_nth by lia. rewrite Z2Nat.id by lia. reflexivity. Qed.
End WithSegs.

Lemma zw_nth : forall l (i : Z), 0 <= i < Z.of_nat (length l) -> nth_error (zw l) (Z.to_nat i) = Some (Z_to_bv 64 (nth (Z.to_nat i) l 0)).
Proof. intros l i Hi. unfold zw. rewrite nth_error_map. rewrite (nth_error_nth' l 0) by lia. reflexivity. Qed.

Import InfATables_general.InfATables.
Section CANSEC1. Context {rc : runConstT}.

Lemma lenfix_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 0x24860 (u32s (zw lenfix_l)).
Proof. intros m MI. apply ro_bytes_at; [exact MI| lia| rewrite u32s_length, zw_length; cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.
Lemma distfix_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 0x25260 (u32s (zw distfix_l)).
Proof. intros m MI. apply ro_bytes_at; [exact MI| lia| rewrite u32s_length, zw_length; cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.
Lemma order_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 0x22840 (u16s (zw order_l)).
Proof. intros m MI. apply ro_bytes_at; [exact MI| lia| rewrite u16s_length, zw_length; cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma lenfix_nth : forall i, 0 <= i < 512 -> nth (Z.to_nat i) lenfix_l 0 = arr_get lenfix_a i /\ 0 <= arr_get lenfix_a i < 4294967296.
Proof.
  intros i Hi.
  pose proof (allb_spec (fun i => let c := nth (Z.to_nat i) lenfix_l 0 in (c =? arr_get lenfix_a i) && (0 <=? c) && (c <? 4294967296)) 512 0
                ltac:(vm_compute; reflexivity) i ltac:(lia)) as E.
  cbv zeta in E. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.leb_le in E2. apply Z.ltb_lt in E3. lia.
Qed.
Lemma distfix_nth : forall i, 0 <= i < 32 -> nth (Z.to_nat i) distfix_l 0 = arr_get distfix_a i /\ 0 <= arr_get distfix_a i < 4294967296.
Proof.
  intros i Hi.
  pose proof (allb_spec (fun i => let c := nth (Z.to_nat i) distfix_l 0 in (c =? arr_get distfix_a i) && (0 <=? c) && (c <? 4294967296)) 32 0
                ltac:(vm_compute; reflexivity) i ltac:(lia)) as E.
  cbv zeta in E. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.leb_le in E2. apply Z.ltb_lt in E3. lia.
Qed.

Lemma lenfix_read_op : forall m i, mem_inv asegs m -> 0 <= i < 512 ->
  ov_read_bytes asegs m (Z_to_bv 64 (149600 + 4 * i)) 1 = Some [Z_to_bv 8 (code_op (arr_get lenfix_a i))].
Proof.
  intros m i MI Hi. destruct (lenfix_nth i Hi) as [E R]. rewrite <- E in *.
  apply (code_read_op asegs m 149600 (zw lenfix_l) i); [exact (lenfix_bytes m MI)| apply zw_nth; cbn; lia| lia| exact R].
Qed.
Lemma lenfix_read_bits : forall m i, mem_inv asegs m -> 0 <= i < 512 ->
  ov_read_bytes asegs m (Z_to_bv 64 (149600 + 4 * i + 1)) 1 = Some [Z_to_bv 8 (code_bits (arr_get lenfix_a i))].
Proof.
  intros m i MI Hi. destruct (lenfix_nth i Hi) as [E R]. rewrite <- E in *.
  apply (code_read_bits asegs m 149600 (zw lenfix_l) i); [exact (lenfix_bytes m MI)| apply zw_nth; cbn; lia| lia| exact R].
Qed.
Lemma lenfix_read_val : forall m i, mem_inv asegs m -> 0 <= i < 512 ->
  ov_read_bytes asegs m (Z_to_bv 64 (149600 + 4 * i + 2)) 2 = Some (le2 (Z_to_bv 64 (code_val (arr_get lenfix_a i)))).
Proof.
  intros m i MI Hi. destruct (lenfix_nth i Hi) as [E R]. rewrite <- E in *.
  apply (code_read_val asegs m 149600 (zw lenfix_l) i); [exact (lenfix_bytes m MI)| apply zw_nth; cbn; lia| lia| exact R].
Qed.
Lemma distfix_read_op : forall m i, mem_inv asegs m -> 0 <= i < 32 ->
  ov_read_bytes asegs m (Z_to_bv 64 (152160 + 4 * i)) 1 = Some [Z_to_bv 8 (code_op (arr_get distfix_a i))].
Proof.
  intros m i MI Hi. destruct (distfix_nth i Hi) as [E R]. rewrite <- E in *.
  apply (code_read_op asegs m 152160 (zw distfix_l) i); [exact (distfix_bytes m MI)| apply zw_nth; cbn; lia| lia| exact R].
Qed.
Lemma distfix_read_bits : forall m i, mem_inv asegs m -> 0 <= i < 32 ->
  ov_read_bytes asegs m (Z_to_bv 64 (152160 + 4 * i + 1)) 1 = Some [Z_to_bv 8 (code_bits (arr_get distfix_a i))].
Proof.
  intros m i MI Hi. destruct (distfix_nth i Hi) as [E R]. rewrite <- E in *.
  apply (code_read_bits asegs m 152160 (zw distfix_l) i); [exact (distfix_bytes m MI)| apply zw_nth; cbn; lia| lia| exact R].
Qed.
Lemma distfix_read_val : forall m i, mem_inv asegs m -> 0 <= i < 32 ->
  ov_read_bytes asegs m (Z_to_bv 64 (152160 + 4 * i + 2)) 2 = Some (le2 (Z_to_bv 64 (code_val (arr_get distfix_a i)))).
Proof.
  intros m i MI Hi. destruct (distfix_nth i Hi) as [E R]. rewrite <- E in *.
  apply (code_read_val asegs m 152160 (zw distfix_l) i); [exact (distfix_bytes m MI)| apply zw_nth; cbn; lia| lia| exact R].
Qed.

Lemma codes_read_op : forall m A n cf i, f32arr asegs m A n cf -> 0 <= i < Z.of_nat n -> 0 <= cf i < 4294967296 ->
  ov_read_bytes asegs m (Z_to_bv 64 (A + 4 * i)) 1 = Some [Z_to_bv 8 (code_op (cf i))].
Proof. intros m A n cf i [HB _] Hi R. apply (code_read_op asegs m A (fws cf n) i); [exact HB| apply f32arr_nth; exact Hi| lia| exact R]. Qed.
Lemma codes_read_bits : forall m A n cf i, f32arr asegs m A n cf -> 0 <= i < Z.of_nat n -> 0 <= cf i < 4294967296 ->
  ov_read_bytes asegs m (Z_to_bv 64 (A + 4 * i + 1)) 1 = Some [Z_to_bv 8 (code_bits (cf i))].
Proof. intros m A n cf i [HB _] Hi R. apply (code_read_bits asegs m A (fws cf n) i); [exact HB| apply f32arr_nth; exact Hi| lia| exact R]. Qed.
Lemma codes_read_val : forall m A n cf i, f32arr asegs m A n cf -> 0 <= i < Z.of_nat n -> 0 <= cf i < 4294967296 ->
  ov_read_bytes asegs m (Z_to_bv 64 (A + 4 * i + 2)) 2 = Some (le2 (Z_to_bv 64 (code_val (cf i)))).
Proof. intros m A n cf i [HB _] Hi R. apply (code_read_val asegs m A (fws cf n) i); [exact HB| apply f32arr_nth; exact Hi| lia| exact R]. Qed.

End CANSEC1.
