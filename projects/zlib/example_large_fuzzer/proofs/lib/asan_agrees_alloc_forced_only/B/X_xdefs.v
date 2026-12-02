(* reloc_lits: moved to the unpatched link (flush-asan -> flush-both) *)
(* reloc-zl14c 60c0bf10cb8a865cbbfc500e9db30e77 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx FX_Exit I_iodefs X_atexit X_atx.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Record gdesc := mkGD { gd_beg : Z; gd_size : Z; gd_srz : Z; gd_name : Z; gd_mod : Z; gd_dyn : Z; gd_loc : Z; gd_odr : Z }.

Definition gd_cells (g : gdesc) : list cell :=
  [C8 (Z_to_bv 64 (gd_beg g)); C8 (Z_to_bv 64 (gd_size g)); C8 (Z_to_bv 64 (gd_srz g)); C8 (Z_to_bv 64 (gd_name g));
   C8 (Z_to_bv 64 (gd_mod g)); C8 (Z_to_bv 64 (gd_dyn g)); C8 (Z_to_bv 64 (gd_loc g)); C8 (Z_to_bv 64 (gd_odr g))].

Fixpoint gds_at (m : mem) (a : Z) (gs : list gdesc) : Prop :=
  match gs with
  | [] => True
  | g :: gs' => ro_cells bsegs m a (gd_cells g) /\ gds_at m (a + 64) gs'
  end.

Definition ODR_NONE : Z := 0xffffffffffffffff.

Definition asan_gds : list gdesc := [
  mkGD 0x20f60 0x4 0x20 0x1c169 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x20f80 0xe 0x20 0x1e935 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x20fa0 0xc 0x20 0x206d7 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x20fc0 0x10 0x20 0x14842 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x20fe0 0x14 0x40 0x137c8 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21020 0x10 0x20 0x1d147 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21040 0x10 0x20 0x18866 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21060 0x2a 0x60 0x1a5a8 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x210c0 0xb 0x20 0x113ac 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x210e0 0xc 0x20 0x16710 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21100 0xe 0x20 0x1f9fe 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21120 0xb 0x20 0x113b3 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21140 0x18 0x40 0x19f09 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21200 0x10 0x20 0x1c169 0x21360 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21220 0xb 0x20 0x1e935 0x21360 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21240 0x1 0x20 0x206d7 0x21360 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21260 0xb 0x20 0x14842 0x21360 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21280 0xd 0x20 0x137c8 0x21360 0x0 0x0 0xffffffffffffffff;
  mkGD 0x212a0 0xb 0x20 0x1d147 0x21360 0x0 0x0 0xffffffffffffffff;
  mkGD 0x212c0 0x14 0x40 0x18866 0x21360 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21300 0xd 0x20 0x1a5a8 0x21360 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21320 0x15 0x40 0x113ac 0x21360 0x0 0x0 0xffffffffffffffff;
  mkGD 0x213a0 0x400 0x500 0x158f3 0x22ca0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x218a0 0x1000 0x1400 0x1886d 0x22ca0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22ce0 0x200 0x280 0x12dcf 0x23a20 0x0 0x0 0x5f9e41;
  mkGD 0x22f60 0x100 0x140 0x1f16e 0x23a20 0x0 0x0 0x5f9e42;
  mkGD 0x230a0 0x480 0x5a0 0x1d14e 0x23a20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23640 0x78 0xa0 0x1b9c3 0x23a20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x236e0 0x74 0xa0 0x14fd2 0x23a20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23780 0x78 0xa0 0x1e945 0x23a20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23820 0x4c 0x80 0x201e3 0x23a20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x238a0 0x13 0x40 0x197ba 0x23a20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x238e0 0x74 0xa0 0x206de 0x23a20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23980 0x78 0xa0 0x1d860 0x23a20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23ae0 0x26 0x60 0x18e19 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23b40 0x17 0x40 0x1e935 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23b80 0x1b 0x40 0x206d7 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23bc0 0x14 0x40 0x14842 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23c00 0x19 0x40 0x137c8 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23c40 0x14 0x40 0x1d147 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23c80 0x13 0x40 0x18866 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23cc0 0x1d 0x40 0x1a5a8 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23d00 0x24 0x60 0x113ac 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23d60 0x19 0x40 0x16710 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23da0 0x1a 0x40 0x1f9fe 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23de0 0x25 0x60 0x113b3 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23e40 0x1c 0x40 0x19f09 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23e80 0x16 0x40 0x1fa06 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23ec0 0x1c 0x40 0x1deb5 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23f00 0x16 0x40 0x1c17d 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23f40 0x1e 0x40 0x197c3 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23f80 0x15 0x40 0x1b9d0 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23fc0 0x17 0x40 0x11b56 0x24000 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24040 0x3e 0x60 0x11b5e 0x24c60 0x0 0x0 0xffffffffffffffff;
  mkGD 0x240a0 0x3e 0x60 0x1cabe 0x24c60 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24100 0x40 0x60 0x16f64 0x24c60 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24160 0x40 0x60 0x158fd 0x24c60 0x0 0x0 0xffffffffffffffff;
  mkGD 0x241c0 0x800 0xa00 0x14fde 0x24c60 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24bc0 0x80 0xa0 0x11b72 0x24c60 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24ca0 0x1e 0x40 0x1c169 0x24d60 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24ce0 0x16 0x40 0x1e935 0x24d60 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24d20 0x1c 0x40 0x206d7 0x24d60 0x0 0x0 0xffffffffffffffff;
  mkGD 0xbe320 0xa0 0xc0 0x197a6 0x211be 0x0 0x0 0xffffffffffffffff;
  mkGD 0xbe3e0 0x50 0x80 0x1e93c 0x21360 0x0 0x0 0x5f9e40;
  mkGD 0xbe460 0x20 0x40 0x19f11 0x23a20 0x0 0x0 0xffffffffffffffff;
  mkGD 0xbe4a0 0x20 0x40 0x1e951 0x23a20 0x0 0x0 0xffffffffffffffff;
  mkGD 0xbe4e0 0x20 0x40 0x1c16e 0x23a20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x5f9e00 0x4 0x20 0x15fad 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x5f9e20 0x8 0x20 0x1deb0 0x21180 0x0 0x0 0xffffffffffffffff ].

Lemma asan_gds_length : length asan_gds = 69%nat.
Proof. reflexivity. Qed.

Notation XS1_LO := 0x7fffc1ec%Z (only parsing).  Notation XS1_HI := 0x7fffc9ac%Z (only parsing).
Notation XS2_LO := 0x8000fc64%Z (only parsing).  Notation XS2_HI := 0x80010814%Z (only parsing).
Notation XS3_LO := 0x800b73c0%Z (only parsing).  Notation XS3_HI := 0x800b73c8%Z (only parsing).

Definition in_scratchb (d n : Z) : bool :=
  ((XS1_LO <=? d) && (d + n <=? XS1_HI)) || ((XS2_LO <=? d) && (d + n <=? XS2_HI)) || ((XS3_LO <=? d) && (d + n <=? XS3_HI)).

Definition odr_okb (o : Z) : bool := (o =? ODR_NONE) || (o =? 0x5f9e40) || (o =? 0x5f9e41) || (o =? 0x5f9e42).

Definition gd_okb (g : gdesc) : bool :=
  (0 <=? gd_beg g) && (gd_beg g mod 8 =? 0) && (8 <=? gd_srz g) && (gd_srz g mod 8 =? 0)
  && (gd_beg g + gd_srz g <=? SEGTOP_A) && (gd_srz g / 8 <? 0x10000)
  && in_scratchb (SHB + gd_beg g / 8) (gd_srz g / 8) && odr_okb (gd_odr g)
  && (0 <=? gd_size g) && (gd_size g <? 2^64) && (0 <=? gd_name g) && (gd_name g <? 2^64) && (0 <=? gd_mod g) && (gd_mod g <? 2^64)
  && (0 <=? gd_dyn g) && (gd_dyn g <? 2^64) && (0 <=? gd_loc g) && (gd_loc g <? 2^64).

Lemma asan_gds_ok : Forall (fun g => gd_okb g = true) asan_gds.
Proof.
  assert (H : forallb gd_okb asan_gds = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. apply Forall_forall. exact H.
Qed.

Lemma gd_okb_spec : forall g, gd_okb g = true ->
  0 <= gd_beg g /\ gd_beg g mod 8 = 0 /\ 8 <= gd_srz g /\ gd_srz g mod 8 = 0 /\ gd_beg g + gd_srz g <= SEGTOP_A
  /\ gd_srz g / 8 < 0x10000
  /\ ((XS1_LO <= SHB + gd_beg g / 8 /\ SHB + gd_beg g / 8 + gd_srz g / 8 <= XS1_HI)
      \/ (XS2_LO <= SHB + gd_beg g / 8 /\ SHB + gd_beg g / 8 + gd_srz g / 8 <= XS2_HI)
      \/ (XS3_LO <= SHB + gd_beg g / 8 /\ SHB + gd_beg g / 8 + gd_srz g / 8 <= XS3_HI))
  /\ (gd_odr g = ODR_NONE \/ gd_odr g = 0x5f9e40 \/ gd_odr g = 0x5f9e41 \/ gd_odr g = 0x5f9e42)
  /\ 0 <= gd_size g < 2^64 /\ 0 <= gd_name g < 2^64 /\ 0 <= gd_mod g < 2^64 /\ 0 <= gd_dyn g < 2^64 /\ 0 <= gd_loc g < 2^64.
Proof.
  intros g H. unfold gd_okb, in_scratchb, odr_okb in H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H end.
  repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H
                       | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
                       | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end.
  repeat split; try assumption; lia.
Qed.

Definition XREST_FPA : list (Z * Z) :=
  [(0x61a8c8, 0x61a8d0); (0x61a9c8, 0x61a9cc); (0x61a9e8, 0x61a9f0); (0x61ae50, 0x61ae58); (0xc2d50, 0xc2d58); (0xc2e40, 0xc2e48); (0xc2e48, 0xc40c8); (0xc4110, 0xc4111); (0x5f9e40, 0x5f9e41); (0x5f9e41, 0x5f9e43)].
Definition XENV_FPA : list (Z * Z) :=
  [(0x5f9dd0, 0x5f9dd1); (0x5f9dd4, 0x5f9dd5); (0x61a7d0, 0x61a7d8); (0x61a8d0, 0x61a8d8); (0x5fa6b0, 0x5fa6b4); (0x61a7a8, 0x61a7d0)] ++ XREST_FPA.

Definition XRESTA (m : mem) : Prop :=
  rw_cells bsegs m 0x61a8c8 [C8 (Z_to_bv 64 0x742c0)]
  /\ rw_cells bsegs m 0x61a9c8 [C4 (Z_to_bv 64 0)]
  /\ (exists (cdt thr sec : byte) (tm1 : word),
        rw_cells bsegs m 0x61a9e8 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1])
  /\ rw_cells bsegs m 0x61ae50 [C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m 0xc2d50 [C8 (Z_to_bv 64 0xc2c68)]
  /\ rw_cells bsegs m 0xc2e40 [C8 (Z_to_bv 64 0xc2d58)]
  /\ stdin_file m /\ rw_cells bsegs m 0xc2f30 [C8 (Z_to_bv 64 0xc2e48)]
  /\ gds_at m 0xc2f60 asan_gds
  /\ (exists v : word, bv_unsigned v <> 0 /\ rw_cells bsegs m 0xc40c0 [C8 v])
  /\ rw_cells bsegs m 0xc4110 [C1 (Z_to_bv 8 0)]
  /\ (exists o1 o2 o3 : byte, rw_cells bsegs m 0x5f9e40 [C1 o1] /\ rw_cells bsegs m 0x5f9e41 [C1 o2]
                              /\ rw_cells bsegs m 0x5f9e42 [C1 o3]).

Definition XCOREA (m : mem) : Prop :=
  (exists tid : Z, 1 <= tid < 2^31 /\ rw_cells bsegs m 0x5fa6b0 [C4 (Z_to_bv 64 tid)])
  /\ (exists (fin : byte) (p1 p2 : list byte), atx_ph m fin p1 p2)
  /\ XRESTA m.

Definition XENVA (m : mem) : Prop := XCOREA m /\ rw_cells bsegs m IN_CB [C1 (Z_to_bv 8 0)].

Lemma gds_at_agree : forall gs m m' a, gds_at m a gs ->
  agree_on (fun x => a <= x < a + 64 * Z.of_nat (length gs)) m m' -> gds_at m' a gs.
Proof.
  induction gs as [|g gs IH]; intros m m' a H AG; [exact I|]. destruct H as [H1 H2]. split.
  - apply (ro_cells_agree bsegs m m' _ _ H1). apply (agree_sub _ _ _ _ AG). intros x Hx. unfold gd_cells in Hx.
    cbn [cells_size csize Nat.add] in Hx. cbn [length]. lia.
  - apply (IH m m' (a + 64) H2). apply (agree_sub _ _ _ _ AG). intros x Hx. cbn [length]. lia.
Qed.

Lemma XREST_locA : fp_local XREST_FPA XRESTA.
Proof.
  intros m m' (ATA & EXL & LIBC & OFL & SEU & SOU & SIN & SINU & GDS & FLG & CPL & ODR) AG.
  assert (R : forall lo hi cs A, In (lo, hi) XREST_FPA -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
            rw_cells bsegs m A cs -> rw_cells bsegs m' A cs).
  { intros lo hi cs A Hin H1 H2 H. apply (rw_cells_agree_nw bsegs m m' _ _ H).
    intros a Ha. apply AG. exists lo, hi; split; [exact Hin| lia]. }
  split; [apply (R 0x61a8c8 0x61a8d0); [cbn; tauto| lia| cbn; lia| exact ATA]|].
  split; [apply (R 0x61a9c8 0x61a9cc); [cbn; tauto| lia| cbn; lia| exact EXL]|].
  split; [destruct LIBC as (c1 & c2 & c3 & t & C); exists c1, c2, c3, t; apply (R 0x61a9e8 0x61a9f0); [cbn; tauto| lia| cbn; lia| exact C]|].
  split; [apply (R 0x61ae50 0x61ae58); [cbn; tauto| lia| cbn; lia| exact OFL]|].
  split; [apply (R 0xc2d50 0xc2d58); [cbn; tauto| lia| cbn; lia| exact SEU]|].
  split; [apply (R 0xc2e40 0xc2e48); [cbn; tauto| lia| cbn; lia| exact SOU]|].
  split; [destruct SIN as (j0 & j1 & j2 & j3 & j4 & C); exists j0, j1, j2, j3, j4; apply (R 0xc2e48 0xc40c8); [cbn; tauto| lia| | exact C];
          destruct C as [[Hw _] _]; cbn in Hw; cbn [cells_size csize]; lia|].
  split; [apply (R 0xc2e48 0xc40c8); [cbn; tauto| lia| cbn; lia| exact SINU]|].
  split; [apply (gds_at_agree _ m m' _ GDS); intros a Ha; apply AG; exists 0xc2e48, 0xc40c8; split; [cbn; tauto|];
          rewrite asan_gds_length in Ha; cbn in Ha; lia|].
  split; [destruct FLG as (v & Hv & C); exists v; split; [exact Hv| apply (R 0xc2e48 0xc40c8); [cbn; tauto| lia| cbn; lia| exact C]]|].
  split; [apply (R 0xc4110 0xc4111); [cbn; tauto| lia| cbn; lia| exact CPL]|].
  destruct ODR as (o1 & o2 & o3 & C1 & C2 & C3). exists o1, o2, o3. split; [| split].
  - apply (R 0x5f9e40 0x5f9e41); [cbn; tauto| lia| cbn; lia| exact C1].
  - apply (R 0x5f9e41 0x5f9e43); [cbn; tauto| lia| cbn; lia| exact C2].
  - apply (R 0x5f9e41 0x5f9e43); [cbn; tauto| lia| cbn; lia| exact C3].
Qed.

Lemma XREST_FP_sub : forall r, In r XREST_FPA -> In r XENV_FPA.
Proof. intros r H. unfold XENV_FPA. apply in_or_app. right. exact H. Qed.

Lemma ATX_FP_sub : forall r, In r ATX_FP -> In r XENV_FPA.
Proof.
  intros r H. unfold ATX_FP in H. unfold XENV_FPA. apply in_or_app. left. cbn in H. cbn.
  decompose [or] H; subst; tauto.
Qed.

Lemma XREST_FP_incb : forall lo hi, In (lo, hi) XREST_FPA -> hi <= IN_CB \/ IN_CB + 1 <= lo.
Proof.
  intros lo hi Hin. unfold XREST_FPA in Hin. unfold IN_CB. cbn in Hin.
  repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.
Lemma ATX_FP_incb : forall lo hi, In (lo, hi) ATX_FP -> hi <= IN_CB \/ IN_CB + 1 <= lo.
Proof.
  intros lo hi Hin. unfold ATX_FP in Hin. unfold IN_CB. cbn in Hin.
  repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.

Lemma XENVA_resume : forall m m', XENVA m -> agree_on (fun x => in_ranges XENV_FPA x /\ x <> IN_CB) m m' ->
  rw_cells bsegs m' IN_CB [C1 (Z_to_bv 8 0)] -> XENVA m'.
Proof.
  intros m m' ((TID & (f & p1 & p2 & ATX) & REST) & IC) AG IC'.
  split; [| exact IC']. split; [| split].
  - destruct TID as (t & Ht & C). exists t. split; [exact Ht|]. apply (rw_cells_agree_nw bsegs m m' _ _ C).
    intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG. split; [| unfold IN_CB; lia].
    exists 0x5fa6b0, 0x5fa6b4. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| lia].
  - exists f, p1, p2. apply (atx_ph_agree m m' f p1 p2 ATX). intros lo hi a Hin Ha. apply AG. split.
    + exists lo, hi. split; [exact (ATX_FP_sub _ Hin)| exact Ha].
    + pose proof (ATX_FP_incb lo hi Hin). lia.
  - apply (XREST_locA m m' REST). intros a (lo & hi & Hin & Ha). apply AG. split.
    + exists lo, hi. split; [exact (XREST_FP_sub _ Hin)| exact Ha].
    + pose proof (XREST_FP_incb lo hi Hin). lia.
Qed.

Lemma XENVA_incb : forall m, XENVA m -> rw_cells bsegs m IN_CB [C1 (Z_to_bv 8 0)].
Proof. intros m [_ IC]. exact IC. Qed.

Lemma INCB_fpA : in_ranges XENV_FPA IN_CB.
Proof. exists 0x5f9dd4, 0x5f9dd5. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB; lia]. Qed.

Lemma XENV_locA : fp_local XENV_FPA XENVA.
Proof.
  intros m m' X AG. apply (XENVA_resume m m' X).
  - intros a (Ha & _). exact (AG a Ha).
  - apply (rw_cells_agree_nw bsegs m m' _ _ (XENVA_incb m X)). intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG.
    exists 0x5f9dd4, 0x5f9dd5. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB in Ha; lia].
Qed.

Lemma XENV_imgA : forall x, in_ranges XENV_FPA x -> client_static x /\ ~ drv_cell x /\ outside IO_FPA x /\ outside LIB_FP x.
Proof.
  intros x (lo & hi & Hin & Hx). cbn in Hin.
  split; [| split; [| split]].
  - apply client_static_intro.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
  - unfold drv_cell, ERRNO_A, TP_A, SSP_GUARD, TR_INIT, g_read_stage.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
  - unfold IO_FPA. cbn.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; (split; [lia| split; [lia| split; [lia| exact I]]])|]). destruct Hin.
  - unfold LIB_FP. cbn.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; (repeat (split; [lia|])); try exact I|]). destruct Hin.
Qed.

Definition xit_rt (m : mem) : Prop :=
  ro_cells bsegs m 0xbdf10 [C8 (Z_to_bv 64 0x85768); C8 (Z_to_bv 64 0x34af4)]
  /\ ro_cells bsegs m 0xbf370 [C8 (Z_to_bv 64 0xbdf20); C8 (Z_to_bv 64 0xbdf10)]
  /\ ro_cells bsegs m 0xbe680 [C8 (Z_to_bv 64 0xade88); C8 (Z_to_bv 64 0)]
  /\ (exists d : word, ro_cells bsegs m 0xc03b0 [C8 d])
  /\ ro_cells bsegs m 0xbf330 [C8 (Z_to_bv 64 0xc2f60); C8 (Z_to_bv 64 0xc40a0)]
  /\ ro_cells bsegs m 0xbe690 [C8 (Z_to_bv 64 0x157220)]
  /\ ro_cells bsegs m 0xbe6a0 [C8 (Z_to_bv 64 0x1592a8); C8 (Z_to_bv 64 0xc4f78); C8 (Z_to_bv 64 0xc7778);
                               C8 (Z_to_bv 64 0xc8468); C8 (Z_to_bv 64 0xc8470); C8 (Z_to_bv 64 0xc8460);
                               C8 (Z_to_bv 64 0xc0518)]
  /\ ro_cells bsegs m 0xc4f90 [C4 (Z_to_bv 64 1)]
  /\ rw_cells bsegs m 0xc5030 [C8 (Z_to_bv 64 0)]
  /\ ro_cells bsegs m 0xc7778 [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells bsegs m 0xc8458 [C1 (Z_to_bv 8 1)]
  /\ ro_cells bsegs m 0xc6fdc [C1 (Z_to_bv 8 1)]
  /\ ro_cells bsegs m 0x159320 [C8 (Z_to_bv 64 0xffffffffffffffff)]
  /\ ro_cells bsegs m 0xc0518 [C8 (Z_to_bv 64 0xb7bbc)]
  /\ ro_cells bsegs m 0x159620 [C1 (Z_to_bv 8 0)]
  /\ stk bsegs m XS1_LO XS1_HI /\ stk bsegs m XS2_LO XS2_HI /\ stk bsegs m XS3_LO XS3_HI.
