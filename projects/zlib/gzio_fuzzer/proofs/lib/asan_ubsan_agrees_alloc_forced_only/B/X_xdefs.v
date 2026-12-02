(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/B/X_xdefs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 64 of its 263 lines of code are new or changed and 85 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/X_xdefs.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx FX_Exit I_iodefs X_atexit X_atx.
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
  mkGD 0x21000 0xc 0x20 0x166a5 0x21080 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21020 0x14 0x40 0x1cacc 0x21080 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21060 0x10 0x20 0x19ef7 0x21080 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21200 0xe 0x20 0x1e965 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21220 0x1 0x20 0x2070f 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21240 0x7 0x20 0x147d4 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21260 0x3 0x20 0x1375a 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21280 0x3 0x20 0x1d17c 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x212e0 0x400 0x500 0x1588d 0x22be0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x217e0 0x1000 0x1400 0x18854 0x22be0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22c20 0x1f 0x40 0x1c187 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22c60 0x21 0x60 0x1e965 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22cc0 0x1f 0x40 0x2070f 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22d00 0x17 0x40 0x147d4 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22d40 0x27 0x60 0x1375a 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22da0 0xe 0x20 0x1d17c 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22dc0 0x16 0x40 0x18864 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22e00 0x4 0x20 0x1a5b5 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22e20 0xe 0x20 0x113ac 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22ee0 0x26 0x60 0x18e07 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22f40 0x17 0x40 0x1e965 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22f80 0x1b 0x40 0x2070f 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22fc0 0x14 0x40 0x147d4 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23000 0x19 0x40 0x1375a 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23040 0x14 0x40 0x1d17c 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23080 0x13 0x40 0x18864 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x230c0 0x1d 0x40 0x1a5b5 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23100 0x24 0x60 0x113ac 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23160 0x19 0x40 0x166ca 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x231a0 0x1a 0x40 0x1fa2e 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x231e0 0x25 0x60 0x113b3 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23240 0x1c 0x40 0x19f16 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23280 0x16 0x40 0x1fa36 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x232c0 0x1c 0x40 0x1dee5 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23300 0x16 0x40 0x1c18c 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23340 0x1e 0x40 0x19794 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23380 0x15 0x40 0x1b9e1 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x233c0 0x17 0x40 0x11b66 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23440 0x10 0x20 0x1c187 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23460 0xb 0x20 0x1e965 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23480 0x1 0x20 0x2070f 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x234a0 0xb 0x20 0x147d4 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x234c0 0xd 0x20 0x1375a 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x234e0 0xb 0x20 0x1d17c 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23500 0x14 0x40 0x18864 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23540 0xd 0x20 0x1a5b5 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23560 0x15 0x40 0x113ac 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x235a0 0x4 0x20 0x166ca 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23600 0x3e 0x60 0x11b6e 0x24220 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23660 0x3e 0x60 0x1caf3 0x24220 0x0 0x0 0xffffffffffffffff;
  mkGD 0x236c0 0x40 0x60 0x16f17 0x24220 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23720 0x40 0x60 0x15897 0x24220 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23780 0x800 0xa00 0x14f6c 0x24220 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24180 0x80 0xa0 0x11b82 0x24220 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24260 0x1e 0x40 0x1c187 0x24320 0x0 0x0 0xffffffffffffffff;
  mkGD 0x242a0 0x16 0x40 0x1e965 0x24320 0x0 0x0 0xffffffffffffffff;
  mkGD 0x242e0 0x1c 0x40 0x2070f 0x24320 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24360 0x21 0x60 0x1e965 0x24500 0x0 0x0 0xffffffffffffffff;
  mkGD 0x243c0 0x22 0x60 0x2070f 0x24500 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24420 0x1a 0x40 0x147d4 0x24500 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24460 0xe 0x20 0x1375a 0x24500 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24480 0x4 0x20 0x1d17c 0x24500 0x0 0x0 0xffffffffffffffff;
  mkGD 0x244a0 0x27 0x60 0x18864 0x24500 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24560 0x200 0x280 0x12dc7 0x252a0 0x0 0x0 0x604401;
  mkGD 0x247e0 0x100 0x140 0x1f19e 0x252a0 0x0 0x0 0x604402;
  mkGD 0x24920 0x480 0x5a0 0x1d1a6 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24ec0 0x78 0xa0 0x1b9e9 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24f60 0x74 0xa0 0x14f73 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x25000 0x78 0xa0 0x1e975 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x250a0 0x4c 0x80 0x20213 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x25120 0x13 0x40 0x197b0 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x25160 0x74 0xa0 0x20716 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x25200 0x78 0xa0 0x1d895 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0xc86e0 0x50 0x80 0x1e96c 0x235c0 0x0 0x0 0x604400;
  mkGD 0xc8760 0xa0 0xc0 0x1979c 0x24524 0x0 0x0 0xffffffffffffffff;
  mkGD 0xc8820 0x20 0x40 0x19f1e 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0xc8860 0x20 0x40 0x1e981 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0xc88a0 0x20 0x40 0x1c194 0x252a0 0x0 0x0 0xffffffffffffffff ].

Lemma asan_gds_length : length asan_gds = 78%nat.
Proof. reflexivity. Qed.

Notation XS1_LO := 0x7fffc200%Z (only parsing).  Notation XS1_HI := 0x7fffca54%Z (only parsing).
Notation XS2_LO := 0x800110dc%Z (only parsing).  Notation XS2_HI := 0x80011cd6%Z (only parsing).
Notation XS3_LO := 0x80011cd8%Z (only parsing).  Notation XS3_HI := 0x80011cd8%Z (only parsing).

Definition in_scratchb (d n : Z) : bool :=
  ((XS1_LO <=? d) && (d + n <=? XS1_HI)) || ((XS2_LO <=? d) && (d + n <=? XS2_HI)) || ((XS3_LO <=? d) && (d + n <=? XS3_HI)).

Definition odr_okb (o : Z) : bool := (o =? ODR_NONE) || (o =? 0x604400) || (o =? 0x604401) || (o =? 0x604402).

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
  /\ (gd_odr g = ODR_NONE \/ gd_odr g = 0x604400 \/ gd_odr g = 0x604401 \/ gd_odr g = 0x604402)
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
  [(0x624e88, 0x624e90); (0x624f88, 0x624f8c); (0x624fa8, 0x624fb0); (0x625410, 0x625418); (0xcd120, 0xcd128); (0xcd210, 0xcd218); (0xcd218, 0xce6c8); (0xce710, 0xce711); (0x604400, 0x604401); (0x604401, 0x604403)].
Definition XENV_FPA : list (Z * Z) :=
  [(0x6043d0, 0x6043d1); (0x6043d4, 0x6043d5); (0x624d90, 0x624d98); (0x624e90, 0x624e98); (0x604c70, 0x604c74); (0x624d68, 0x624d90)] ++ XREST_FPA.

Definition XRESTA (m : mem) : Prop :=
  rw_cells bsegs m 0x624e88 [C8 (Z_to_bv 64 0x75b90)]
  /\ rw_cells bsegs m 0x624f88 [C4 (Z_to_bv 64 0)]
  /\ (exists (cdt thr sec : byte) (tm1 : word),
        rw_cells bsegs m 0x624fa8 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1])
  /\ rw_cells bsegs m 0x625410 [C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m 0xcd120 [C8 (Z_to_bv 64 0xcd038)]
  /\ rw_cells bsegs m 0xcd210 [C8 (Z_to_bv 64 0xcd128)]
  /\ stdin_file m /\ rw_cells bsegs m 0xcd300 [C8 (Z_to_bv 64 0xcd218)]
  /\ gds_at m 0xcd330 asan_gds
  /\ (exists v : word, bv_unsigned v <> 0 /\ rw_cells bsegs m 0xce6c0 [C8 v])
  /\ rw_cells bsegs m 0xce710 [C1 (Z_to_bv 8 0)]
  /\ (exists o1 o2 o3 : byte, rw_cells bsegs m 0x604400 [C1 o1] /\ rw_cells bsegs m 0x604401 [C1 o2]
                              /\ rw_cells bsegs m 0x604402 [C1 o3]).

Definition XCOREA (m : mem) : Prop :=
  (exists tid : Z, 1 <= tid < 2^31 /\ rw_cells bsegs m 0x604c70 [C4 (Z_to_bv 64 tid)])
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
  split; [apply (R 0x624e88 0x624e90); [cbn; tauto| lia| cbn; lia| exact ATA]|].
  split; [apply (R 0x624f88 0x624f8c); [cbn; tauto| lia| cbn; lia| exact EXL]|].
  split; [destruct LIBC as (c1 & c2 & c3 & t & C); exists c1, c2, c3, t; apply (R 0x624fa8 0x624fb0); [cbn; tauto| lia| cbn; lia| exact C]|].
  split; [apply (R 0x625410 0x625418); [cbn; tauto| lia| cbn; lia| exact OFL]|].
  split; [apply (R 0xcd120 0xcd128); [cbn; tauto| lia| cbn; lia| exact SEU]|].
  split; [apply (R 0xcd210 0xcd218); [cbn; tauto| lia| cbn; lia| exact SOU]|].
  split; [destruct SIN as (j0 & j1 & j2 & j3 & j4 & C); exists j0, j1, j2, j3, j4; apply (R 0xcd218 0xce6c8); [cbn; tauto| lia| | exact C];
          destruct C as [[Hw _] _]; cbn in Hw; cbn [cells_size csize]; lia|].
  split; [apply (R 0xcd218 0xce6c8); [cbn; tauto| lia| cbn; lia| exact SINU]|].
  split; [apply (gds_at_agree _ m m' _ GDS); intros a Ha; apply AG; exists 0xcd218, 0xce6c8; split; [cbn; tauto|];
          rewrite asan_gds_length in Ha; cbn in Ha; lia|].
  split; [destruct FLG as (v & Hv & C); exists v; split; [exact Hv| apply (R 0xcd218 0xce6c8); [cbn; tauto| lia| cbn; lia| exact C]]|].
  split; [apply (R 0xce710 0xce711); [cbn; tauto| lia| cbn; lia| exact CPL]|].
  destruct ODR as (o1 & o2 & o3 & C1 & C2 & C3). exists o1, o2, o3. split; [| split].
  - apply (R 0x604400 0x604401); [cbn; tauto| lia| cbn; lia| exact C1].
  - apply (R 0x604401 0x604403); [cbn; tauto| lia| cbn; lia| exact C2].
  - apply (R 0x604401 0x604403); [cbn; tauto| lia| cbn; lia| exact C3].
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
    exists 0x604c70, 0x604c74. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| lia].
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
Proof. exists 0x6043d4, 0x6043d5. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB; lia]. Qed.

Lemma XENV_locA : fp_local XENV_FPA XENVA.
Proof.
  intros m m' X AG. apply (XENVA_resume m m' X).
  - intros a (Ha & _). exact (AG a Ha).
  - apply (rw_cells_agree_nw bsegs m m' _ _ (XENVA_incb m X)). intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG.
    exists 0x6043d4, 0x6043d5. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB in Ha; lia].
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
  ro_cells bsegs m 0xc82d0 [C8 (Z_to_bv 64 0x87904); C8 (Z_to_bv 64 0x35b30)]
  /\ ro_cells bsegs m 0xc9730 [C8 (Z_to_bv 64 0xc82e0); C8 (Z_to_bv 64 0xc82d0)]
  /\ ro_cells bsegs m 0xc8a40 [C8 (Z_to_bv 64 0xb8158); C8 (Z_to_bv 64 0)]
  /\ (exists d : word, ro_cells bsegs m 0xca770 [C8 d])
  /\ ro_cells bsegs m 0xc96f0 [C8 (Z_to_bv 64 0xcd330); C8 (Z_to_bv 64 0xce6b0)]
  /\ ro_cells bsegs m 0xc8a50 [C8 (Z_to_bv 64 0x161820)]
  /\ ro_cells bsegs m 0xc8a60 [C8 (Z_to_bv 64 0x1638a8); C8 (Z_to_bv 64 0xcf578); C8 (Z_to_bv 64 0xd1d78);
                               C8 (Z_to_bv 64 0xd2a68); C8 (Z_to_bv 64 0xd2a70); C8 (Z_to_bv 64 0xd2a60);
                               C8 (Z_to_bv 64 0xca8e8)]
  /\ ro_cells bsegs m 0xcf590 [C4 (Z_to_bv 64 1)]
  /\ rw_cells bsegs m 0xcf630 [C8 (Z_to_bv 64 0)]
  /\ ro_cells bsegs m 0xd1d78 [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells bsegs m 0xd2a58 [C1 (Z_to_bv 8 1)]
  /\ ro_cells bsegs m 0xd15dc [C1 (Z_to_bv 8 1)]
  /\ ro_cells bsegs m 0x163920 [C8 (Z_to_bv 64 0xffffffffffffffff)]
  /\ ro_cells bsegs m 0xca8e8 [C8 (Z_to_bv 64 0xc1f0c)]
  /\ ro_cells bsegs m 0x163c20 [C1 (Z_to_bv 8 0)]
  /\ stk bsegs m XS1_LO XS1_HI /\ stk bsegs m XS2_LO XS2_HI /\ stk bsegs m XS3_LO XS3_HI.
