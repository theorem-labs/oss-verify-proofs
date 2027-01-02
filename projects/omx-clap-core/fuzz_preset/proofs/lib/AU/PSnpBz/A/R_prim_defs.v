(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/openssl/bndiv/lib/A/R_prim_defs.v, with its module paths changed; 2 of its 97 lines of code are new or changed and 67 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-10: moved from image B (fuzz_preset.asan-ubsan f8f98a95), to the #102 pin B' (fuzz_preset.asan-ubsan d663f82d, unstripped c90d4fa5): 0 address numerals by the frozen alreloc (sha256 c4338d099cfb8025, same-unit move, --assume-source), each by symbol + offset in both images, or for a .rodata string by its unique content in both; GXA keys and history lines kept (report and decisions: the relocation record, the internal file resolve-B-why.tsv). *)
(* Modified by Theorem Labs, 2026-10: relocated onto omx-clap-core/fuzz_preset.asan-ubsan (image B, f8f98a95) from proofs/omx-clap-core/fuzz_manifest/lib/A/Bz/A/R_prim_defs.v: module paths (lib/A/Bz -> lib/AU/PSnpBz), the image binding Asan -> AsanUbsan, and 0 address numerals by alreloc (sha256 c4338d099cfb8025, --build asan-ubsan --from-build asan), each by symbol + offset in both images (per-numeral report: the relocation record, reloc-B). *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Ported by the runtime port from proofs/omx-clap-core/fuzz_manifest/lib/A/Bz/A/R_prim_defs.v, unchanged. *)
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib Require A.PSnpBz.BvWfKernel.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib Require Import A.PSnpBz.Lib.Tac AU.PSnpBz.Lib.ImageA A.PSnpBz.Lib.Arr A.PSnpBz.Lib.Walk.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib Require Import A.PSnpBz.A.Shadow AU.PSnpBz.A.R_small AU.PSnpBz.A.R_m2s AU.PSnpBz.A.R_thread AU.PSnpBz.A.R_cache_defs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation mem := (word -> option byte).

(* [comment removed for export] *)
Definition rb (SB c : Z) : Z := SB + c * 2^32.                  (* [comment removed for export] *)
Definition fa (SB c : Z) : Z := rb SB c + 0xE0000000.           (* [comment removed for export] *)
Definition RIS_of (SB : Z) : Z := SB + 2^37.
Definition rinfo (RIS c : Z) : Z := RIS + 128 * c.
Definition zw (z : Z) : word := Z_to_bv 64 z.
Definition cp_ok (z : Z) : Prop := 0 <= z < 2^28.

(* [comment removed for export] *)
Definition ri_lock (m : mem) (R lk : Z) : Prop := rw_cells asegs m R [C8 (Z_to_bv 64 lk)].
Definition ri_core (m : mem) (R nfree mfa auser muser : Z) : Prop :=
  rw_cells asegs m (R + 16) [C8 (Z_to_bv 64 nfree); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 auser); C8 (Z_to_bv 64 0);
                             C8 (Z_to_bv 64 muser); C8 (Z_to_bv 64 0)].
Definition ri_tail (m : mem) (R : Z) (rand : word) (exh : byte) (pad : list byte) (nalloc nfreed r0 r1 r2 r3 : Z) : Prop :=
  rw_cells asegs m (R + 64) [C4 rand; C1 exh; CB 3 pad; C8 (Z_to_bv 64 nalloc); C8 (Z_to_bv 64 nfreed);
                             C8 (Z_to_bv 64 r0); C8 (Z_to_bv 64 r1); C8 (Z_to_bv 64 r2); C8 (Z_to_bv 64 r3)].
(* [comment removed for export] *)
Definition fl_arr (m : mem) (SB c : Z) (ws : list word) : Prop := u32arr asegs m (fa SB c) ws.

(* [comment removed for export] *)
Definition round_fa (x : Z) : Z := ((x + 0x3ffff) / 0x40000) * 0x40000.

Lemma round_fa_ge : forall x, 0 <= x -> x <= round_fa x < x + 0x40000.
Proof. intros x Hx. unfold round_fa. pose proof (Z.div_mod (x + 0x3ffff) 0x40000 ltac:(lia)). pose proof (Z.mod_pos_bound (x + 0x3ffff) 0x40000 ltac:(lia)). lia. Qed.

Lemma round_fa_aligned : forall x, round_fa x mod 0x40000 = 0.
Proof. intros x. unfold round_fa. apply Z.mod_mul. lia. Qed.



Definition poison_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a n lo : Z) (m : mem) (PC : mem -> Prop) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(shad a, shad a + n / 8); (bv_unsigned sp - 64, bv_unsigned sp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' (shad a) [CB (Z.to_nat (n / 8)) (repeat (Z_to_bv 8 250) (Z.to_nat (n / 8)))]
    /\ stk asegs m' lo (bv_unsigned sp) /\ PC m'.

(* [comment removed for export] *)
Lemma find_segment_above : forall segs a, 0 <= a ->
  forallb (fun seg => Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <=? a) segs = true -> find_segment segs a 1 = None.
Proof.
  induction segs as [|seg segs IH]; intros a Ha H; cbn in *; [reflexivity|].
  apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1.
  rewrite (proj2 (Z.leb_gt (a + 1) (Z.of_N (seg_base seg) + Z.of_N (seg_size seg)))) by lia.
  rewrite Bool.andb_false_r. apply IH; assumption.
Qed.

Lemma forallb_mono_top : forall segs a b, a <= b ->
  forallb (fun seg => Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <=? a) segs = true ->
  forallb (fun seg => Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <=? b) segs = true.
Proof.
  induction segs as [|seg segs IH]; intros a b Hab H; cbn in *; [reflexivity|].
  apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply andb_true_iff. split; [apply Z.leb_le; lia| eapply IH; eauto].
Qed.

(* [comment removed for export] *)
Lemma land_pgmask : forall x, 0 <= x < 2^64 ->
  Z.land x (Z.land (0 + - (4096)) 18446744073709551615) = (x / 4096) * 4096.
Proof.
  intros x Hx. rewrite (Z.land_comm (0 + - (4096)) 18446744073709551615), Z.land_assoc.
  change 18446744073709551615 with (Z.ones 64). rewrite (Z.land_ones x 64) by lia. rewrite Z.mod_small by lia.
  change (0 + - (4096)) with (Z.lnot (Z.ones 12)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma land_pgmask_aligned : forall x, 0 <= x < 2^64 - 4096 -> x mod 4096 = 0 ->
  Z.land x (Z.land (0 + - (4096)) 18446744073709551615) = x /\ Z.land (x + 4095) (Z.land (0 + - (4096)) 18446744073709551615) = x.
Proof.
  intros x Hx Hal. rewrite !land_pgmask by lia.
  assert (E : x = 4096 * (x / 4096)) by (apply Z.div_exact; lia).
  split.
  - rewrite E at 2. lia.
  - replace ((x + 4095) / 4096) with (x / 4096) by (apply Z.div_unique with 4095; lia). lia.
Qed.

(* [comment removed for export] *)
Ltac sp_facts :=
  repeat match goal with
  | |- context [Z_to_bv 64 (bv_unsigned ?sp + ?k)] =>
      lazymatch goal with
      | _ : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + k)) = _ |- _ => fail
      | _ => let E := fresh "Esp" in
             assert (E : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + k)) = bv_unsigned sp + k)
               by (apply unsigned_lit; pose proof (bv_unsigned_in_range 64 sp) as Hr; unfold bv_modulus in Hr; cbn [Z.of_N] in Hr; lia)
      end
  end.

(* [comment removed for export] *)
Definition boxed (P : Prop) : Prop := P.
Lemma box : forall P : Prop, P -> boxed P. Proof. intros P H. exact H. Qed.
Lemma unbox : forall P : Prop, boxed P -> P. Proof. intros P H. exact H. Qed.

(* [comment removed for export] *)
Lemma shad_range : forall a n, 0 <= a -> 0 <= n -> a mod 8 = 0 -> n mod 8 = 0 -> a + n <= 2^47 ->
  0x7fff8000 <= shad a /\ shad a + n / 8 <= kHighShadowEnd + 1 /\ 8 * (n / 8) = n.
Proof.
  intros a n Ha Hn Hal Hnl Hend. unfold shad, SHB, kHighShadowEnd.
  assert (E1 : a = 8 * (a / 8)) by (apply Z.div_exact; lia).
  assert (E2 : n = 8 * (n / 8)) by (apply Z.div_exact; lia).
  lia.
Qed.

(* [comment removed for export] *)
Lemma land_famask : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709289472 = (x / 262144) * 262144.
Proof.
  intros x Hx. change 18446744073709289472 with (Z.land (Z.ones 64) (Z.lnot (Z.ones 18))).
  rewrite Z.land_assoc, (Z.land_ones x 64) by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
