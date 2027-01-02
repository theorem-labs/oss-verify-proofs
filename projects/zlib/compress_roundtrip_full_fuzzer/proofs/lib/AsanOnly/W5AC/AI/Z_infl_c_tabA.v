(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_tabA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_tabA.v, source md5
  , mover md5                                  *)
(* reloc-w5rta 9680ebd89fb918b50c52d38212942552 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_tab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateOkb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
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

Lemma code_rdA {ALLOC : allocator} : forall m L s p i (o n : nat) a,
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

Lemma code_rd_bitsA {ALLOC : allocator} : forall m L s p i a, mem_inv asegs m -> icodes asegs m L s -> cp_ofs_ok p -> 0
  <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i + 1) -> ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 (code_bits (code_at s p i))].
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_bits. apply (code_rdA m L s p i 1 1); try assumption; [lia| reflexivity]. Qed.
Lemma code_rd_opA {ALLOC : allocator} : forall m L s p i a, mem_inv asegs m -> icodes asegs m L s -> cp_ofs_ok p -> 0 <=
  i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i) -> ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 (code_op (code_at s p i))].
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_op. apply (code_rdA m L s p i 0 1); try assumption; [lia| f_equal; cbn; lia]. Qed.
Lemma code_rd_valA {ALLOC : allocator} : forall m L s p i a, mem_inv asegs m -> icodes asegs m L s -> cp_ofs_ok p -> 0
  <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i + 2) -> ov_read_bytes asegs m a 2 = Some (le2 (wz (code_val (code_at s p i)))).
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_val. apply (code_rdA m L s p i 2 2); try assumption; [lia| reflexivity]. Qed.

Section G.
Context {ALLOC : allocator}.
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
  0 < cp_addr haII L p /\ cp_addr haII L p + 4 * i + 4 <= Z.max (il_As L + 7160) 0x24d80.
Proof.
  intros L p i HP Hi HA. destruct p as [ofs| |]; cbn [cp_addr ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *; unfold ZA_LENFIX, ZA_DISTFIX in *; lia.
Qed.

End G.
