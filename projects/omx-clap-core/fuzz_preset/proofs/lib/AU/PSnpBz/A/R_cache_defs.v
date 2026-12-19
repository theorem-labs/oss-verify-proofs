(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/openssl/bndiv/lib/A/R_cache_defs.v, with its module paths changed; 2 of its 91 lines of code are new or changed and 13 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-10: moved from image B (fuzz_preset.asan-ubsan f8f98a95), to the #102 pin B' (fuzz_preset.asan-ubsan d663f82d, unstripped c90d4fa5): 0 address numerals by the frozen alreloc (sha256 c4338d099cfb8025, same-unit move, --assume-source), each by symbol + offset in both images, or for a .rodata string by its unique content in both; GXA keys and history lines kept (report and decisions: the relocation record, the internal file resolve-B-why.tsv). *)
(* Modified by Theorem Labs, 2026-10: relocated onto omx-clap-core/fuzz_preset.asan-ubsan (image B, f8f98a95) from proofs/omx-clap-core/fuzz_manifest/lib/A/Bz/A/R_cache_defs.v: module paths (lib/A/Bz -> lib/AU/PSnpBz), the image binding Asan -> AsanUbsan, and 0 address numerals by alreloc (sha256 c4338d099cfb8025, --build asan-ubsan --from-build asan), each by symbol + offset in both images (per-numeral report: the relocation record, reloc-B). *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Ported by the runtime port from proofs/omx-clap-core/fuzz_manifest/lib/A/Bz/A/R_cache_defs.v, unchanged. *)
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib Require A.PSnpBz.BvWfKernel.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib Require Import A.PSnpBz.Lib.Tac AU.PSnpBz.Lib.ImageA A.PSnpBz.Lib.Arr.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU.PSnpBz.A Require Import R_small R_m2s.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation mem := (word -> option byte).

Definition cacheT (T : Z) : Z := T + 208.                (* [comment removed for export] *)
Definition pc_addr (T c : Z) : Z := T + 208 + 80 * c.    (* [comment removed for export] *)
Definition cstats (T : Z) : Z := T + 2768.               (* [comment removed for export] *)
Definition cstat_alloc (T : Z) : Z := T + 2784.          (* [comment removed for export] *)
Definition cstat_mapped (T : Z) : Z := T + 2792.         (* [comment removed for export] *)
Definition astats (T : Z) : Z := T + 2800.               (* [comment removed for export] *)

(* [comment removed for export] *)
Definition pc_cells (m : mem) (P cnt mc cs : Z) : Prop :=
  rw_cells asegs m P [C4 (Z_to_bv 64 cnt); C4 (Z_to_bv 64 mc); C8 (Z_to_bv 64 cs)].

(* [comment removed for export] *)
Definition cptr (w : word) : Z := bv_unsigned w mod 2^32.
(* [comment removed for export] *)
Definition chunk_addr (SB c : Z) (w : word) : Z := SB + c * 2^32 + 16 * cptr w.

(* [comment removed for export] *)
Definition SB_ok (ACEIL SB : Z) : Prop :=
  kHighShadowEnd < SB /\ SB mod 2^16 = 0 /\ SB + 2^37 + 4096 <= ACEIL /\ ACEIL <= 2^47.

Lemma SB_ok_range : forall ACEIL SB, SB_ok ACEIL SB -> kHighShadowEnd < SB /\ SB + 2^37 + 4096 <= 2^47.
Proof. intros ACEIL SB (H1 & _ & H3 & H4). lia. Qed.

(* [comment removed for export] *)
Lemma cptr_range : forall w, 0 <= cptr w < 2^32.
Proof. intros w. unfold cptr. apply Z.mod_pos_bound. lia. Qed.

Lemma zx32_cptr : forall w, Z.land (bv_unsigned w) (2^32 - 1) = cptr w.
Proof.
  intros w. unfold cptr. rewrite <- Z.land_ones by lia. reflexivity.
Qed.

Lemma nth_error_ex : forall {X} (l : list X) (i : nat), (i < length l)%nat -> exists x, nth_error l i = Some x.
Proof.
  intros X l i Hi. destruct (nth_error l i) as [x|] eqn:E; [exists x; reflexivity|].
  apply nth_error_None in E. lia.
Qed.

(* [comment removed for export] *)
Ltac solve_cond_u := unfold_cond; fold_lit_ux; rewrite ?unsigned_lit by lia; solve_cond_rec.
Ltac ifT :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if ?c then ?a else ?b) ?fc ?rv ?m ?ro) =>
      replace c with true; [cbv iota| symmetry; solve_cond_u]
  end.
Ltac ifF :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if ?c then ?a else ?b) ?fc ?rv ?m ?ro) =>
      replace c with false; [cbv iota| symmetry; solve_cond_u]
  end.

Lemma shl32_shr30 : forall x, (0 <= x < 2^32)%Z -> Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615) 30 = (4 * x)%Z.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia.
  change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite Z.shiftr_div_pow2 by lia. replace (x * 2 ^ 32)%Z with ((4 * x) * 2 ^ 30)%Z by lia. apply Z.div_mul. lia.
Qed.

Lemma shl32_shr32 : forall x, (0 <= x < 2^32)%Z -> Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615) 32 = x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia.
  change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite Z.shiftr_div_pow2 by lia. apply Z.div_mul. lia.
Qed.

Lemma swrap32_small : forall x, (0 <= x < 2^31)%Z -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma wrap32_small : forall x, (0 <= x < 2^32)%Z -> bv_wrap 32 x = x.
Proof. intros x Hx. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. apply Z.mod_small. lia. Qed.

(* [comment removed for export] *)
Lemma srliw1_small : forall x, (0 <= x < 2^31)%Z -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 1) = (x / 2)%Z.
Proof.
  intros x Hx. rewrite wrap32_small by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1)%Z with 2%Z.
  apply swrap32_small. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

(* [comment removed for export] *)
Lemma v_divuw_small : forall x y, (0 <= x < 2^31)%Z -> (0 < y < 2^31)%Z ->
  v_divuw (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x / y).
Proof.
  intros x y Hx Hy. unfold v_divuw. rewrite !unsigned_lit by lia. rewrite !wrap32_small by lia.
  rewrite (proj2 (Z.eqb_neq y 0)) by lia. f_equal. apply swrap32_small.
  split; [apply Z.div_pos; lia| apply (Z.le_lt_trans _ x); [apply Z.div_le_upper_bound; nia| lia]].
Qed.

(* [comment removed for export] *)
Ltac solve_cond_w := unfold_cond; fold_lit_ux; rewrite ?unsigned_lit by lia; rewrite ?Z_to_bv_unsigned;
  unfold bv_wrap, bv_modulus; cbn [Z.of_N]; solve_cond_rec.
Ltac ifTw :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if ?c then ?a else ?b) ?fc ?rv ?m ?ro) =>
      replace c with true; [cbv iota| symmetry; solve_cond_w]
  end.
Ltac ifFw :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if ?c then ?a else ?b) ?fc ?rv ?m ?ro) =>
      replace c with false; [cbv iota| symmetry; solve_cond_w]
  end.

Lemma zx32_small : forall z, (0 <= z < 2^32)%Z -> zx32 (Z_to_bv 64 z) = Z_to_bv 64 z.
Proof. intros z Hz. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.
