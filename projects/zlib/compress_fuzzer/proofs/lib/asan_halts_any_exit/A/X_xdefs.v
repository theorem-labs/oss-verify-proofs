                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_iface D_defs D_kit D_libiface D_clx FX_Exit I_iodefs X_atexit X_atx.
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
  mkGD 0x20fe0 0x16 0x40 0x1c1a0 0x21120 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21020 0x34 0x60 0x1e981 0x21120 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21080 0x15 0x40 0x20738 0x21120 0x0 0x0 0xffffffffffffffff;
  mkGD 0x210c0 0x24 0x60 0x20756 0x21120 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21160 0x4 0x20 0x1c1a0 0x21180 0x0 0x0 0xffffffffffffffff;
  mkGD 0x211e0 0x10 0x20 0x1c1a0 0x21340 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21200 0xb 0x20 0x1e981 0x21340 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21220 0x1 0x20 0x20756 0x21340 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21240 0xb 0x20 0x14889 0x21340 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21260 0xd 0x20 0x1380f 0x21340 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21280 0xb 0x20 0x1d193 0x21340 0x0 0x0 0xffffffffffffffff;
  mkGD 0x212a0 0x14 0x40 0x18895 0x21340 0x0 0x0 0xffffffffffffffff;
  mkGD 0x212e0 0xd 0x20 0x1a5df 0x21340 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21300 0x15 0x40 0x1140b 0x21340 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21380 0x400 0x500 0x1593f 0x22c80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21880 0x1000 0x1400 0x1889c 0x22c80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22cc0 0x200 0x280 0x12e16 0x23a00 0x0 0x0 0x5f6fc1;
  mkGD 0x22f40 0x100 0x140 0x1f1ba 0x23a00 0x0 0x0 0x5f6fc2;
  mkGD 0x23080 0x480 0x5a0 0x1d19a 0x23a00 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23620 0x78 0xa0 0x1b9fa 0x23a00 0x0 0x0 0xffffffffffffffff;
  mkGD 0x236c0 0x74 0xa0 0x15019 0x23a00 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23760 0x78 0xa0 0x1e991 0x23a00 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23800 0x4c 0x80 0x20244 0x23a00 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23880 0x13 0x40 0x197f1 0x23a00 0x0 0x0 0xffffffffffffffff;
  mkGD 0x238c0 0x74 0xa0 0x2075d 0x23a00 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23960 0x78 0xa0 0x1d8ac 0x23a00 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23a40 0x4 0x20 0x1c1a0 0x23a60 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23b20 0x26 0x60 0x18e50 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23b80 0x17 0x40 0x1e981 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23bc0 0x1b 0x40 0x20756 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23c00 0x14 0x40 0x14889 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23c40 0x19 0x40 0x1380f 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23c80 0x14 0x40 0x1d193 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23cc0 0x13 0x40 0x18895 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23d00 0x1d 0x40 0x1a5df 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23d40 0x24 0x60 0x1140b 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23da0 0x19 0x40 0x16757 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23de0 0x1a 0x40 0x1fa4a 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23e20 0x25 0x60 0x11412 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23e80 0x1c 0x40 0x19f4e 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23ec0 0x16 0x40 0x1fa52 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23f00 0x1c 0x40 0x1df01 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23f40 0x16 0x40 0x1c1c9 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23f80 0x1e 0x40 0x197fa 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23fc0 0x15 0x40 0x1ba07 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24000 0x17 0x40 0x11bb5 0x24040 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24080 0x3e 0x60 0x11bbd 0x24ca0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x240e0 0x3e 0x60 0x1cb0a 0x24ca0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24140 0x40 0x60 0x16f93 0x24ca0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x241a0 0x40 0x60 0x15949 0x24ca0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24200 0x800 0xa00 0x15025 0x24ca0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24c00 0x80 0xa0 0x11bd1 0x24ca0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24ce0 0x1e 0x40 0x1c1a0 0x24da0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24d20 0x16 0x40 0x1e981 0x24da0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24d60 0x1c 0x40 0x20756 0x24da0 0x0 0x0 0xffffffffffffffff;
  mkGD 0xbb640 0xa0 0xc0 0x197dd 0x211a9 0x0 0x0 0xffffffffffffffff;
  mkGD 0xbb700 0x50 0x80 0x1e988 0x21340 0x0 0x0 0x5f6fc0;
  mkGD 0xbb780 0x20 0x40 0x19f40 0x23a00 0x0 0x0 0xffffffffffffffff;
  mkGD 0xbb7c0 0x20 0x40 0x1e99d 0x23a00 0x0 0x0 0xffffffffffffffff;
  mkGD 0xbb800 0x20 0x40 0x1c1a5 0x23a00 0x0 0x0 0xffffffffffffffff;
  mkGD 0x5f6f80 0x8 0x20 0x1defc 0x21120 0x0 0x0 0xffffffffffffffff;
  mkGD 0x5f6fa0 0x8 0x20 0x18e48 0x21120 0x0 0x0 0xffffffffffffffff ].

Lemma asan_gds_length : length asan_gds = 62%nat.
Proof. reflexivity. Qed.

Notation XS1_LO := 0x7fffc1fc%Z (only parsing).  Notation XS1_HI := 0x7fffc9b4%Z (only parsing).
Notation XS2_LO := 0x8000f6c8%Z (only parsing).  Notation XS2_HI := 0x80010242%Z (only parsing).
Notation XS3_LO := 0x800b6df0%Z (only parsing).  Notation XS3_HI := 0x800b6df8%Z (only parsing).

Definition in_scratchb (d n : Z) : bool :=
  ((XS1_LO <=? d) && (d + n <=? XS1_HI)) || ((XS2_LO <=? d) && (d + n <=? XS2_HI)) || ((XS3_LO <=? d) && (d + n <=? XS3_HI)).

Definition odr_okb (o : Z) : bool := (o =? ODR_NONE) || (o =? 0x5f6fc0) || (o =? 0x5f6fc1) || (o =? 0x5f6fc2).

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
  /\ (gd_odr g = ODR_NONE \/ gd_odr g = 0x5f6fc0 \/ gd_odr g = 0x5f6fc1 \/ gd_odr g = 0x5f6fc2)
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
  [(0x617a48, 0x617a50); (0x617b48, 0x617b4c); (0x617b68, 0x617b70); (0x617fd0, 0x617fd8); (0xc0078, 0xc0080); (0xc0168, 0xc0170); (0xc0170, 0xc1248); (0xc1290, 0xc1291); (0x5f6fc0, 0x5f6fc1); (0x5f6fc1, 0x5f6fc3)].
Definition XENV_FPA : list (Z * Z) :=
  [(0x5f6f50, 0x5f6f51); (0x5f6f54, 0x5f6f55); (0x617950, 0x617958); (0x617a50, 0x617a58); (0x5f7830, 0x5f7834); (0x617928, 0x617950)] ++ XREST_FPA.

Definition XRESTA (m : mem) : Prop :=
  rw_cells asegs m 0x617a48 [C8 (Z_to_bv 64 0x742b8)]
  /\ rw_cells asegs m 0x617b48 [C4 (Z_to_bv 64 0)]
  /\ (exists (cdt thr sec : byte) (tm1 : word),
        rw_cells asegs m 0x617b68 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1])
  /\ rw_cells asegs m 0x617fd0 [C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m 0xc0078 [C8 (Z_to_bv 64 0xbff90)]
  /\ rw_cells asegs m 0xc0168 [C8 (Z_to_bv 64 0xc0080)]
  /\ stdin_file m /\ rw_cells asegs m 0xc0258 [C8 (Z_to_bv 64 0xc0170)]
  /\ gds_at m 0xc0290 asan_gds
  /\ (exists v : word, bv_unsigned v <> 0 /\ rw_cells asegs m 0xc1240 [C8 v])
  /\ rw_cells asegs m 0xc1290 [C1 (Z_to_bv 8 0)]
  /\ (exists o1 o2 o3 : byte, rw_cells asegs m 0x5f6fc0 [C1 o1] /\ rw_cells asegs m 0x5f6fc1 [C1 o2]
                              /\ rw_cells asegs m 0x5f6fc2 [C1 o3]).

Definition XCOREA (m : mem) : Prop :=
  (exists tid : Z, 1 <= tid < 2^31 /\ rw_cells asegs m 0x5f7830 [C4 (Z_to_bv 64 tid)])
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
  split; [apply (R 0x617a48 0x617a50); [cbn; tauto| lia| cbn; lia| exact ATA]|].
  split; [apply (R 0x617b48 0x617b4c); [cbn; tauto| lia| cbn; lia| exact EXL]|].
  split; [destruct LIBC as (c1 & c2 & c3 & t & C); exists c1, c2, c3, t; apply (R 0x617b68 0x617b70); [cbn; tauto| lia| cbn; lia| exact C]|].
  split; [apply (R 0x617fd0 0x617fd8); [cbn; tauto| lia| cbn; lia| exact OFL]|].
  split; [apply (R 0xc0078 0xc0080); [cbn; tauto| lia| cbn; lia| exact SEU]|].
  split; [apply (R 0xc0168 0xc0170); [cbn; tauto| lia| cbn; lia| exact SOU]|].
  split; [destruct SIN as (j0 & j1 & j2 & j3 & j4 & C); exists j0, j1, j2, j3, j4; apply (R 0xc0170 0xc1248); [cbn; tauto| lia| | exact C];
          destruct C as [[Hw _] _]; cbn in Hw; cbn [cells_size csize]; lia|].
  split; [apply (R 0xc0170 0xc1248); [cbn; tauto| lia| cbn; lia| exact SINU]|].
  split; [apply (gds_at_agree _ m m' _ GDS); intros a Ha; apply AG; exists 0xc0170, 0xc1248; split; [cbn; tauto|];
          rewrite asan_gds_length in Ha; cbn in Ha; lia|].
  split; [destruct FLG as (v & Hv & C); exists v; split; [exact Hv| apply (R 0xc0170 0xc1248); [cbn; tauto| lia| cbn; lia| exact C]]|].
  split; [apply (R 0xc1290 0xc1291); [cbn; tauto| lia| cbn; lia| exact CPL]|].
  destruct ODR as (o1 & o2 & o3 & C1 & C2 & C3). exists o1, o2, o3. split; [| split].
  - apply (R 0x5f6fc0 0x5f6fc1); [cbn; tauto| lia| cbn; lia| exact C1].
  - apply (R 0x5f6fc1 0x5f6fc3); [cbn; tauto| lia| cbn; lia| exact C2].
  - apply (R 0x5f6fc1 0x5f6fc3); [cbn; tauto| lia| cbn; lia| exact C3].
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
    exists 0x5f7830, 0x5f7834. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| lia].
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
Proof. exists 0x5f6f54, 0x5f6f55. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB; lia]. Qed.

Lemma XENV_locA : fp_local XENV_FPA XENVA.
Proof.
  intros m m' X AG. apply (XENVA_resume m m' X).
  - intros a (Ha & _). exact (AG a Ha).
  - apply (rw_cells_agree_nw asegs m m' _ _ (XENVA_incb m X)). intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG.
    exists 0x5f6f54, 0x5f6f55. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB in Ha; lia].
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
  ro_cells asegs m 0xbb238 [C8 (Z_to_bv 64 0x85228); C8 (Z_to_bv 64 0x34a2c)]
  /\ ro_cells asegs m 0xbc690 [C8 (Z_to_bv 64 0xbb248); C8 (Z_to_bv 64 0xbb238)]
  /\ ro_cells asegs m 0xbb9a0 [C8 (Z_to_bv 64 0xab1a8); C8 (Z_to_bv 64 0)]
  /\ (exists d : word, ro_cells asegs m 0xbd6d0 [C8 d])
  /\ ro_cells asegs m 0xbc650 [C8 (Z_to_bv 64 0xc0290); C8 (Z_to_bv 64 0xc1210)]
  /\ ro_cells asegs m 0xbb9b0 [C8 (Z_to_bv 64 0x1543a0)]
  /\ ro_cells asegs m 0xbb9c0 [C8 (Z_to_bv 64 0x156428); C8 (Z_to_bv 64 0xc20f8); C8 (Z_to_bv 64 0xc48f8);
                               C8 (Z_to_bv 64 0xc55e8); C8 (Z_to_bv 64 0xc55f0); C8 (Z_to_bv 64 0xc55e0);
                               C8 (Z_to_bv 64 0xbd840)]
  /\ ro_cells asegs m 0xc2110 [C4 (Z_to_bv 64 1)]
  /\ rw_cells asegs m 0xc21b0 [C8 (Z_to_bv 64 0)]
  /\ ro_cells asegs m 0xc48f8 [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells asegs m 0xc55d8 [C1 (Z_to_bv 8 1)]
  /\ ro_cells asegs m 0xc415c [C1 (Z_to_bv 8 1)]
  /\ ro_cells asegs m 0x1564a0 [C8 (Z_to_bv 64 0xffffffffffffffff)]
  /\ ro_cells asegs m 0xbd840 [C8 (Z_to_bv 64 0xb4ee0)]
  /\ ro_cells asegs m 0x1567a0 [C1 (Z_to_bv 8 0)]
  /\ stk asegs m XS1_LO XS1_HI /\ stk asegs m XS2_LO XS2_HI /\ stk asegs m XS3_LO XS3_HI.
