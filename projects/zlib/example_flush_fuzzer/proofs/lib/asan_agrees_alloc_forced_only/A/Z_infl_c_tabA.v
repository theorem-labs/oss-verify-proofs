(* reloc-zl14c 9680ebd89fb918b50c52d38212942552 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Mem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_c_tab.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs RT_iface D_defs D_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import Z_infl_c_tab.

Lemma rod_lenfixA : forall m, mem_inv asegs m -> bytes_at asegs m ZA_LENFIX (u32s (av32 lenfix_a 512)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold ZA_LENFIX; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.
Lemma rod_distfixA : forall m, mem_inv asegs m -> bytes_at asegs m ZA_DISTFIX (u32s (av32 distfix_a 32)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold ZA_DISTFIX; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.

Section Segs.
Variable segs : list Segment.
Lemma u32s_read_subG : forall m A ws (i : Z) w (o n : nat) a,
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> (o + n <= 4)%nat -> a = wa (A + 4 * i + Z.of_nat o) ->
  ov_read_bytes segs m a n = Some (firstn n (skipn o (le4 w))).
Proof.
  intros m A ws i w o n a Hb Hn Hi Hon ->.
  destruct (u32s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (A + 4 * i + Z.of_nat o) with (A + Z.of_nat (4 * Z.to_nat i + o)) by lia.
  rewrite (bytes_at_ov_read segs m A (u32s ws) (4 * Z.to_nat i + o) n Hb).
  2:{ rewrite Eu, !length_app, length_le4, Hlu. lia. }
  f_equal. rewrite Eu, skipn_app, Hlu. rewrite skipn_all2 by (rewrite Hlu; lia). cbn [app].
  replace (4 * Z.to_nat i + o - 4 * Z.to_nat i)%nat with o by lia.
  rewrite skipn_app, firstn_app. rewrite length_skipn, length_le4.
  replace (n - (4 - o))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.
End Segs.

Lemma code_rdA : forall m L s p i (o n : nat) a,
  mem_inv asegs m -> icodes asegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p -> (o + n <= 4)%nat ->
  a = wa (cp_addr haII L p + 4 * i + Z.of_nat o) ->
  ov_read_bytes asegs m a n = Some (firstn n (skipn o (le4 (wz (code_at s p i))))).
Proof.
  intros m L s p i o n a MI GC HP Hi Hon ->. destruct p as [ofs| |]; cbn [cp_addr code_at ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *.
  - destruct GC as [GB _].
    apply (u32s_read_subG asegs m (il_As L + 1384) (av32 (is_codes s) 1444) (ofs + i) _ o n); [exact GB| apply av32_nth; lia| lia| exact Hon| f_equal; lia].
  - apply (u32s_read_subG asegs m ZA_LENFIX (av32 lenfix_a 512) i _ o n); [exact (rod_lenfixA m MI)| apply av32_nth; lia| lia| exact Hon| reflexivity].
  - apply (u32s_read_subG asegs m ZA_DISTFIX (av32 distfix_a 32) i _ o n); [exact (rod_distfixA m MI)| apply av32_nth; lia| lia| exact Hon| reflexivity].
Qed.

Lemma code_rd_bitsA : forall m L s p i a, mem_inv asegs m -> icodes asegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i + 1) -> ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 (code_bits (code_at s p i))].
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_bits. apply (code_rdA m L s p i 1 1); try assumption; [lia| reflexivity]. Qed.
Lemma code_rd_opA : forall m L s p i a, mem_inv asegs m -> icodes asegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i) -> ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 (code_op (code_at s p i))].
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_op. apply (code_rdA m L s p i 0 1); try assumption; [lia| f_equal; cbn; lia]. Qed.
Lemma code_rd_valA : forall m L s p i a, mem_inv asegs m -> icodes asegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i + 2) -> ov_read_bytes asegs m a 2 = Some (le2 (wz (code_val (code_at s p i)))).
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_val. apply (code_rdA m L s p i 2 2); try assumption; [lia| reflexivity]. Qed.

Section G.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma zsh_lenfix : forall Σ (m : mem), ART RT Σ m -> zsh asegs m ZA_LENFIX 256.
Proof.
  intros Σ m HA. pose proof (af_acc_lits RT AF Σ m HA) as L.
  pose proof (proj1 (Forall_forall _ _) L (ZA_LENFIX, 2048) ltac:(unfold ACC_LITS, ZA_LENFIX; cbn; repeat (first [left; reflexivity| right]))) as A1.
  cbn [fst snd] in A1. apply (zsh_of_acc m ZA_LENFIX 256); [reflexivity| unfold ZA_LENFIX; lia| unfold ZA_LENFIX; cbn; lia| exact A1].
Qed.
Lemma zsh_distfix : forall Σ (m : mem), ART RT Σ m -> zsh asegs m ZA_DISTFIX 16.
Proof.
  intros Σ m HA. pose proof (af_acc_lits RT AF Σ m HA) as L.
  pose proof (proj1 (Forall_forall _ _) L (ZA_DISTFIX, 128) ltac:(unfold ACC_LITS, ZA_DISTFIX; cbn; repeat (first [left; reflexivity| right]))) as A1.
  cbn [fst snd] in A1. apply (zsh_of_acc m ZA_DISTFIX 16); [reflexivity| unfold ZA_DISTFIX; lia| unfold ZA_DISTFIX; cbn; lia| exact A1].
Qed.

Lemma code_granule0 : forall Σ (m : mem) L p i (o : Z) E,
  ART RT Σ m -> In (il_As L, ZI_SIZE) (rt_live RT Σ) -> il_As L mod 8 = 0 -> cp_ofs_ok p -> 0 <= i < ctab_size p -> 0 <= o <= 3 ->
  E = cp_addr haII L p + 4 * i + o -> ov_read_bytes asegs m (wz (Z.shiftr E 3 + SHB)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros Σ m L p i o E HA INs HAs HP Hi Ho ->. destruct p as [ofs| |]; cbn [cp_addr ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *.
  - apply (shz_rd RT AF Σ m (il_As L) ZI_SIZE (il_As L + 1384 + 4 * ofs + 4 * i + o)); [exact HA| exact INs| exact HAs| reflexivity| lia| reflexivity].
  - apply (shz_rdS asegs m ZA_LENFIX 256 (ZA_LENFIX + 4 * i + o) _ (zsh_lenfix Σ m HA)); [reflexivity| unfold ZA_LENFIX; lia| unfold ZA_LENFIX; cbn; lia| reflexivity].
  - apply (shz_rdS asegs m ZA_DISTFIX 16 (ZA_DISTFIX + 4 * i + o) _ (zsh_distfix Σ m HA)); [reflexivity| unfold ZA_DISTFIX; lia| unfold ZA_DISTFIX; cbn; lia| reflexivity].
Qed.

Lemma cp_addr_bnd : forall L p i, cp_ofs_ok p -> 0 <= i < ctab_size p -> 0 < il_As L ->
  0 < cp_addr haII L p /\ cp_addr haII L p + 4 * i + 4 <= Z.max (il_As L + 7160) 0x24be0.
Proof.
  intros L p i HP Hi HA. destruct p as [ofs| |]; cbn [cp_addr ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *; unfold ZA_LENFIX, ZA_DISTFIX in *; lia.
Qed.

End G.
