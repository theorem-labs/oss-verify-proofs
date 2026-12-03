(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_implementations/proofs/lib/A/X_xdefs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 65 of its 263 lines of code are new or changed and 68 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/X_xdefs.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_iface D_defs D_kit D_libiface D_clx FX_Exit I_iodefs X_atexit X_atx.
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
  | g :: gs' => ro_cells asegs m a (gd_cells g) /\ gds_at m (a + 64) gs'
  end.

Definition ODR_NONE : Z := 0xffffffffffffffff.

Definition asan_gds : list gdesc := [
  mkGD 0x21000 0xc 0x20 0x166a5 0x21080 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21020 0x14 0x40 0x1caa4 0x21080 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21060 0x10 0x20 0x19ecf 0x21080 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21200 0xe 0x20 0x1e93d 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21220 0x1 0x20 0x2070d 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21240 0x7 0x20 0x147d4 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21260 0x3 0x20 0x1375a 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21280 0x3 0x20 0x1d154 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x212e0 0x21 0x60 0x1e93d 0x21480 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21340 0x22 0x60 0x2070d 0x21480 0x0 0x0 0xffffffffffffffff;
  mkGD 0x213a0 0x1a 0x40 0x147d4 0x21480 0x0 0x0 0xffffffffffffffff;
  mkGD 0x213e0 0xe 0x20 0x1375a 0x21480 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21400 0x4 0x20 0x1d154 0x21480 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21420 0x27 0x60 0x1882c 0x21480 0x0 0x0 0xffffffffffffffff;
  mkGD 0x214e0 0x10 0x20 0x1c15f 0x21660 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21500 0xb 0x20 0x1e93d 0x21660 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21520 0x1 0x20 0x2070d 0x21660 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21540 0xb 0x20 0x147d4 0x21660 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21560 0xd 0x20 0x1375a 0x21660 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21580 0xb 0x20 0x1d154 0x21660 0x0 0x0 0xffffffffffffffff;
  mkGD 0x215a0 0x14 0x40 0x1882c 0x21660 0x0 0x0 0xffffffffffffffff;
  mkGD 0x215e0 0xd 0x20 0x1a58d 0x21660 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21600 0x15 0x40 0x113bc 0x21660 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21640 0x4 0x20 0x166db 0x21660 0x0 0x0 0xffffffffffffffff;
  mkGD 0x216a0 0x400 0x500 0x1588d 0x22fa0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21ba0 0x1000 0x1400 0x18833 0x22fa0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22fe0 0x200 0x280 0x12dc7 0x23d20 0x0 0x0 0x601b01;
  mkGD 0x23260 0x100 0x140 0x1f19c 0x23d20 0x0 0x0 0x601b02;
  mkGD 0x233a0 0x480 0x5a0 0x1d15b 0x23d20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23940 0x78 0xa0 0x1b9b9 0x23d20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x239e0 0x74 0xa0 0x14f6c 0x23d20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23a80 0x78 0xa0 0x1e94d 0x23d20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23b20 0x4c 0x80 0x20211 0x23d20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23ba0 0x13 0x40 0x19780 0x23d20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23be0 0x74 0xa0 0x20714 0x23d20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23c80 0x78 0xa0 0x1d86d 0x23d20 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23d60 0x1f 0x40 0x1c15f 0x23f80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23da0 0x21 0x60 0x1e93d 0x23f80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23e00 0x1f 0x40 0x2070d 0x23f80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23e40 0x17 0x40 0x147d4 0x23f80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23e80 0x27 0x60 0x1375a 0x23f80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23ee0 0xe 0x20 0x1d154 0x23f80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23f00 0x16 0x40 0x1882c 0x23f80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23f40 0x4 0x20 0x1a58d 0x23f80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23f60 0xe 0x20 0x113bc 0x23f80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24020 0x26 0x60 0x18ddf 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24080 0x17 0x40 0x1e93d 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x240c0 0x1b 0x40 0x2070d 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24100 0x14 0x40 0x147d4 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24140 0x19 0x40 0x1375a 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24180 0x14 0x40 0x1d154 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x241c0 0x13 0x40 0x1882c 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24200 0x1d 0x40 0x1a58d 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24240 0x24 0x60 0x113bc 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x242a0 0x19 0x40 0x166db 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x242e0 0x1a 0x40 0x1fa2c 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24320 0x25 0x60 0x113c3 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24380 0x1c 0x40 0x19efc 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x243c0 0x16 0x40 0x1fa34 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24400 0x1c 0x40 0x1debd 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24440 0x16 0x40 0x1c173 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24480 0x1e 0x40 0x19789 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x244c0 0x15 0x40 0x1b9c6 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24500 0x17 0x40 0x11b66 0x24540 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24580 0x3e 0x60 0x11b6e 0x251a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x245e0 0x3e 0x60 0x1cacb 0x251a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24640 0x40 0x60 0x16f2a 0x251a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x246a0 0x40 0x60 0x15897 0x251a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24700 0x800 0xa00 0x14f78 0x251a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x25100 0x80 0xa0 0x11b82 0x251a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x251e0 0x1e 0x40 0x1c15f 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x25220 0x16 0x40 0x1e93d 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x25260 0x1c 0x40 0x2070d 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0xc5dc0 0xa0 0xc0 0x1976c 0x214a4 0x0 0x0 0xffffffffffffffff;
  mkGD 0xc5e80 0x50 0x80 0x1e944 0x21660 0x0 0x0 0x601b00;
  mkGD 0xc5f00 0x20 0x40 0x19eee 0x23d20 0x0 0x0 0xffffffffffffffff;
  mkGD 0xc5f40 0x20 0x40 0x1e959 0x23d20 0x0 0x0 0xffffffffffffffff;
  mkGD 0xc5f80 0x20 0x40 0x1c164 0x23d20 0x0 0x0 0xffffffffffffffff ].

Lemma asan_gds_length : length asan_gds = 78%nat.
Proof. reflexivity. Qed.

Notation XS1_LO := 0x7fffc200%Z (only parsing).  Notation XS1_HI := 0x7fffca54%Z (only parsing).
Notation XS2_LO := 0x80010bb8%Z (only parsing).  Notation XS2_HI := 0x800117b2%Z (only parsing).
Notation XS3_LO := 0x800117b8%Z (only parsing).  Notation XS3_HI := 0x800117b8%Z (only parsing).

Definition in_scratchb (d n : Z) : bool :=
  ((XS1_LO <=? d) && (d + n <=? XS1_HI)) || ((XS2_LO <=? d) && (d + n <=? XS2_HI)) || ((XS3_LO <=? d) && (d + n <=? XS3_HI)).

Definition odr_okb (o : Z) : bool := (o =? ODR_NONE) || (o =? 0x601b00) || (o =? 0x601b01) || (o =? 0x601b02).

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
  /\ (gd_odr g = ODR_NONE \/ gd_odr g = 0x601b00 \/ gd_odr g = 0x601b01 \/ gd_odr g = 0x601b02)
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
  [(0x622588, 0x622590); (0x622688, 0x62268c); (0x6226a8, 0x6226b0); (0x622b10, 0x622b18); (0xca800, 0xca808); (0xca8f0, 0xca8f8); (0xca8f8, 0xcbdc8); (0xcbe10, 0xcbe11); (0x601b00, 0x601b01); (0x601b01, 0x601b03)].
Definition XENV_FPA : list (Z * Z) :=
  [(0x601ad0, 0x601ad1); (0x601ad4, 0x601ad5); (0x622490, 0x622498); (0x622590, 0x622598); (0x602370, 0x602374); (0x622468, 0x622490)] ++ XREST_FPA.

Definition XRESTA (m : mem) : Prop :=
  rw_cells asegs m 0x622588 [C8 (Z_to_bv 64 0x7598c)]
  /\ rw_cells asegs m 0x622688 [C4 (Z_to_bv 64 0)]
  /\ (exists (cdt thr sec : byte) (tm1 : word),
        rw_cells asegs m 0x6226a8 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1])
  /\ rw_cells asegs m 0x622b10 [C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m 0xca800 [C8 (Z_to_bv 64 0xca718)]
  /\ rw_cells asegs m 0xca8f0 [C8 (Z_to_bv 64 0xca808)]
  /\ stdin_file m /\ rw_cells asegs m 0xca9e0 [C8 (Z_to_bv 64 0xca8f8)]
  /\ gds_at m 0xcaa10 asan_gds
  /\ (exists v : word, bv_unsigned v <> 0 /\ rw_cells asegs m 0xcbdc0 [C8 v])
  /\ rw_cells asegs m 0xcbe10 [C1 (Z_to_bv 8 0)]
  /\ (exists o1 o2 o3 : byte, rw_cells asegs m 0x601b00 [C1 o1] /\ rw_cells asegs m 0x601b01 [C1 o2]
                              /\ rw_cells asegs m 0x601b02 [C1 o3]).

Definition XCOREA (m : mem) : Prop :=
  (exists tid : Z, 1 <= tid < 2^31 /\ rw_cells asegs m 0x602370 [C4 (Z_to_bv 64 tid)])
  /\ (exists (fin : byte) (p1 p2 : list byte), atx_ph m fin p1 p2)
  /\ XRESTA m.

Definition XENVA (m : mem) : Prop := XCOREA m /\ rw_cells asegs m IN_CB [C1 (Z_to_bv 8 0)].

Lemma gds_at_agree : forall gs m m' a, gds_at m a gs ->
  agree_on (fun x => a <= x < a + 64 * Z.of_nat (length gs)) m m' -> gds_at m' a gs.
Proof.
  induction gs as [|g gs IH]; intros m m' a H AG; [exact I|]. destruct H as [H1 H2]. split.
  - apply (ro_cells_agree asegs m m' _ _ H1). apply (agree_sub _ _ _ _ AG). intros x Hx. unfold gd_cells in Hx.
    cbn [cells_size csize Nat.add] in Hx. cbn [length]. lia.
  - apply (IH m m' (a + 64) H2). apply (agree_sub _ _ _ _ AG). intros x Hx. cbn [length]. lia.
Qed.

Lemma XREST_locA : fp_local XREST_FPA XRESTA.
Proof.
  intros m m' (ATA & EXL & LIBC & OFL & SEU & SOU & SIN & SINU & GDS & FLG & CPL & ODR) AG.
  assert (R : forall lo hi cs A, In (lo, hi) XREST_FPA -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
            rw_cells asegs m A cs -> rw_cells asegs m' A cs).
  { intros lo hi cs A Hin H1 H2 H. apply (rw_cells_agree_nw asegs m m' _ _ H).
    intros a Ha. apply AG. exists lo, hi; split; [exact Hin| lia]. }
  split; [apply (R 0x622588 0x622590); [cbn; tauto| lia| cbn; lia| exact ATA]|].
  split; [apply (R 0x622688 0x62268c); [cbn; tauto| lia| cbn; lia| exact EXL]|].
  split; [destruct LIBC as (c1 & c2 & c3 & t & C); exists c1, c2, c3, t; apply (R 0x6226a8 0x6226b0); [cbn; tauto| lia| cbn; lia| exact C]|].
  split; [apply (R 0x622b10 0x622b18); [cbn; tauto| lia| cbn; lia| exact OFL]|].
  split; [apply (R 0xca800 0xca808); [cbn; tauto| lia| cbn; lia| exact SEU]|].
  split; [apply (R 0xca8f0 0xca8f8); [cbn; tauto| lia| cbn; lia| exact SOU]|].
  split; [destruct SIN as (j0 & j1 & j2 & j3 & j4 & C); exists j0, j1, j2, j3, j4; apply (R 0xca8f8 0xcbdc8); [cbn; tauto| lia| | exact C];
          destruct C as [[Hw _] _]; cbn in Hw; cbn [cells_size csize]; lia|].
  split; [apply (R 0xca8f8 0xcbdc8); [cbn; tauto| lia| cbn; lia| exact SINU]|].
  split; [apply (gds_at_agree _ m m' _ GDS); intros a Ha; apply AG; exists 0xca8f8, 0xcbdc8; split; [cbn; tauto|];
          rewrite asan_gds_length in Ha; cbn in Ha; lia|].
  split; [destruct FLG as (v & Hv & C); exists v; split; [exact Hv| apply (R 0xca8f8 0xcbdc8); [cbn; tauto| lia| cbn; lia| exact C]]|].
  split; [apply (R 0xcbe10 0xcbe11); [cbn; tauto| lia| cbn; lia| exact CPL]|].
  destruct ODR as (o1 & o2 & o3 & C1 & C2 & C3). exists o1, o2, o3. split; [| split].
  - apply (R 0x601b00 0x601b01); [cbn; tauto| lia| cbn; lia| exact C1].
  - apply (R 0x601b01 0x601b03); [cbn; tauto| lia| cbn; lia| exact C2].
  - apply (R 0x601b01 0x601b03); [cbn; tauto| lia| cbn; lia| exact C3].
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
  rw_cells asegs m' IN_CB [C1 (Z_to_bv 8 0)] -> XENVA m'.
Proof.
  intros m m' ((TID & (f & p1 & p2 & ATX) & REST) & IC) AG IC'.
  split; [| exact IC']. split; [| split].
  - destruct TID as (t & Ht & C). exists t. split; [exact Ht|]. apply (rw_cells_agree_nw asegs m m' _ _ C).
    intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG. split; [| unfold IN_CB; lia].
    exists 0x602370, 0x602374. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| lia].
  - exists f, p1, p2. apply (atx_ph_agree m m' f p1 p2 ATX). intros lo hi a Hin Ha. apply AG. split.
    + exists lo, hi. split; [exact (ATX_FP_sub _ Hin)| exact Ha].
    + pose proof (ATX_FP_incb lo hi Hin). lia.
  - apply (XREST_locA m m' REST). intros a (lo & hi & Hin & Ha). apply AG. split.
    + exists lo, hi. split; [exact (XREST_FP_sub _ Hin)| exact Ha].
    + pose proof (XREST_FP_incb lo hi Hin). lia.
Qed.

Lemma XENVA_incb : forall m, XENVA m -> rw_cells asegs m IN_CB [C1 (Z_to_bv 8 0)].
Proof. intros m [_ IC]. exact IC. Qed.

Lemma INCB_fpA : in_ranges XENV_FPA IN_CB.
Proof. exists 0x601ad4, 0x601ad5. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB; lia]. Qed.

Lemma XENV_locA : fp_local XENV_FPA XENVA.
Proof.
  intros m m' X AG. apply (XENVA_resume m m' X).
  - intros a (Ha & _). exact (AG a Ha).
  - apply (rw_cells_agree_nw asegs m m' _ _ (XENVA_incb m X)). intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG.
    exists 0x601ad4, 0x601ad5. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB in Ha; lia].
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
  ro_cells asegs m 0xc59c8 [C8 (Z_to_bv 64 0x87584); C8 (Z_to_bv 64 0x3592c)]
  /\ ro_cells asegs m 0xc6e10 [C8 (Z_to_bv 64 0xc59d8); C8 (Z_to_bv 64 0xc59c8)]
  /\ ro_cells asegs m 0xc6120 [C8 (Z_to_bv 64 0xb5850); C8 (Z_to_bv 64 0)]
  /\ (exists d : word, ro_cells asegs m 0xc7e50 [C8 d])
  /\ ro_cells asegs m 0xc6dd0 [C8 (Z_to_bv 64 0xcaa10); C8 (Z_to_bv 64 0xcbd90)]
  /\ ro_cells asegs m 0xc6130 [C8 (Z_to_bv 64 0x15ef20)]
  /\ ro_cells asegs m 0xc6140 [C8 (Z_to_bv 64 0x160fa8); C8 (Z_to_bv 64 0xccc78); C8 (Z_to_bv 64 0xcf478);
                               C8 (Z_to_bv 64 0xd0168); C8 (Z_to_bv 64 0xd0170); C8 (Z_to_bv 64 0xd0160);
                               C8 (Z_to_bv 64 0xc7fc8)]
  /\ ro_cells asegs m 0xccc90 [C4 (Z_to_bv 64 1)]
  /\ rw_cells asegs m 0xccd30 [C8 (Z_to_bv 64 0)]
  /\ ro_cells asegs m 0xcf478 [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells asegs m 0xd0158 [C1 (Z_to_bv 8 1)]
  /\ ro_cells asegs m 0xcecdc [C1 (Z_to_bv 8 1)]
  /\ ro_cells asegs m 0x161020 [C8 (Z_to_bv 64 0xffffffffffffffff)]
  /\ ro_cells asegs m 0xc7fc8 [C8 (Z_to_bv 64 0xbf604)]
  /\ ro_cells asegs m 0x161320 [C1 (Z_to_bv 8 0)]
  /\ stk asegs m XS1_LO XS1_HI /\ stk asegs m XS2_LO XS2_HI /\ stk asegs m XS3_LO XS3_HI.
