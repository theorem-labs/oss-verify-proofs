(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/X_xdefs.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta d483684530dde4a17d8fb6bc64017739 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.FX_Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_iodefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA. Local Notation symaddr x :=
  ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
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
  mkGD (symaddr (RtSymsA.sec_rodata + 0x10d00)) 0x14 0x40 (symaddr (RtSymsA.sec_rodata + 0xce0d)) (symaddr (RtSymsA.sec_rodata + 0x10e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x10d40)) 0x14 0x40 (symaddr (RtSymsA.sec_rodata + 0x44ec)) (symaddr (RtSymsA.sec_rodata + 0x10e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x10d80)) 0x1 0x20 (symaddr (RtSymsA.sec_rodata + 0xff51)) (symaddr (RtSymsA.sec_rodata + 0x10e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x10da0)) 0x14 0x40 (symaddr (RtSymsA.sec_rodata + 0x8512)) (symaddr (RtSymsA.sec_rodata + 0x10e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x10de0)) 0x5 0x20 (symaddr (RtSymsA.sec_rodata + 0xbe2a)) (symaddr (RtSymsA.sec_rodata + 0x10e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x10e00)) 0x4 0x20 (symaddr (RtSymsA.sec_rodata + 0xe609)) (symaddr (RtSymsA.sec_rodata + 0x10e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x10e20)) 0x4 0x20 (symaddr (RtSymsA.sec_rodata + 0x10477)) (symaddr (RtSymsA.sec_rodata + 0x10e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x10ea0)) 0x4 0x20 (symaddr (RtSymsA.sec_rodata + 0xbe2a)) (symaddr (RtSymsA.sec_rodata + 0x10ec0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x10f60)) 0x10 0x20 (symaddr (RtSymsA.sec_rodata + 0xbe2a)) (symaddr (RtSymsA.sec_rodata + 0x110c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x10f80)) 0xb 0x20 (symaddr (RtSymsA.sec_rodata + 0xe609)) (symaddr (RtSymsA.sec_rodata + 0x110c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x10fa0)) 0x1 0x20 (symaddr (RtSymsA.sec_rodata + 0x10477)) (symaddr (RtSymsA.sec_rodata + 0x110c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x10fc0)) 0xb 0x20 (symaddr (RtSymsA.sec_rodata + 0x44ff)) (symaddr (RtSymsA.sec_rodata + 0x110c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x10fe0)) 0xd 0x20 (symaddr (RtSymsA.sec_rodata + 0x3472)) (symaddr (RtSymsA.sec_rodata + 0x110c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x11000)) 0xb 0x20 (symaddr (RtSymsA.sec_rodata + 0xce20)) (symaddr (RtSymsA.sec_rodata + 0x110c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x11020)) 0x14 0x40 (symaddr (RtSymsA.sec_rodata + 0x8520)) (symaddr (RtSymsA.sec_rodata + 0x110c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x11060)) 0xd 0x20 (symaddr (RtSymsA.sec_rodata + 0xa262)) (symaddr (RtSymsA.sec_rodata + 0x110c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x11080)) 0x15 0x40 (symaddr (RtSymsA.sec_rodata + 0x10d4)) (symaddr (RtSymsA.sec_rodata + 0x110c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x11120)) 0x400 0x500 (symaddr (RtSymsA.sec_rodata + 0x55b5)) (symaddr (RtSymsA.sec_rodata + 0x12a20)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x11620)) 0x1000 0x1400 (symaddr (RtSymsA.sec_rodata + 0x8527)) (symaddr (RtSymsA.sec_rodata + 0x12a20)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x12a80)) 0x200 0x280 (symaddr (RtSymsA.sec_rodata + 0x2adf)) (symaddr (RtSymsA.sec_rodata + 0x137c0)) 0x0 0x0 (symaddr (RtSymsA.sec_bss + 0x535d41));
  mkGD (symaddr (RtSymsA.sec_rodata + 0x12d00)) 0x100 0x140 (symaddr (RtSymsA.sec_rodata + 0xee42)) (symaddr (RtSymsA.sec_rodata + 0x137c0)) 0x0 0x0 (symaddr (RtSymsA.sec_bss + 0x535d42));
  mkGD (symaddr (RtSymsA.sec_rodata + 0x12e40)) 0x480 0x5a0 (symaddr (RtSymsA.sec_rodata + 0xce27)) (symaddr (RtSymsA.sec_rodata + 0x137c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x133e0)) 0x78 0xa0 (symaddr (RtSymsA.sec_rodata + 0xb67d)) (symaddr (RtSymsA.sec_rodata + 0x137c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13480)) 0x74 0xa0 (symaddr (RtSymsA.sec_rodata + 0x4c8f)) (symaddr (RtSymsA.sec_rodata + 0x137c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13520)) 0x78 0xa0 (symaddr (RtSymsA.sec_rodata + 0xe619)) (symaddr (RtSymsA.sec_rodata + 0x137c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x135c0)) 0x4c 0x80 (symaddr (RtSymsA.sec_rodata + 0xff83)) (symaddr (RtSymsA.sec_rodata + 0x137c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13640)) 0x13 0x40 (symaddr (RtSymsA.sec_rodata + 0x9474)) (symaddr (RtSymsA.sec_rodata + 0x137c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13680)) 0x74 0xa0 (symaddr (RtSymsA.sec_rodata + 0x1047e)) (symaddr (RtSymsA.sec_rodata + 0x137c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13720)) 0x78 0xa0 (symaddr (RtSymsA.sec_rodata + 0xd539)) (symaddr (RtSymsA.sec_rodata + 0x137c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13820)) 0x4 0x20 (symaddr (RtSymsA.sec_rodata + 0xbe2a)) (symaddr (RtSymsA.sec_rodata + 0x13840)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13920)) 0x26 0x60 (symaddr (RtSymsA.sec_rodata + 0x8ad3)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13980)) 0x17 0x40 (symaddr (RtSymsA.sec_rodata + 0xe609)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x139c0)) 0x1b 0x40 (symaddr (RtSymsA.sec_rodata + 0x10477)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13a00)) 0x14 0x40 (symaddr (RtSymsA.sec_rodata + 0x44ff)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13a40)) 0x19 0x40 (symaddr (RtSymsA.sec_rodata + 0x3472)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13a80)) 0x14 0x40 (symaddr (RtSymsA.sec_rodata + 0xce20)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13ac0)) 0x13 0x40 (symaddr (RtSymsA.sec_rodata + 0x8520)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13b00)) 0x1d 0x40 (symaddr (RtSymsA.sec_rodata + 0xa262)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13b40)) 0x24 0x60 (symaddr (RtSymsA.sec_rodata + 0x10d4)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13ba0)) 0x19 0x40 (symaddr (RtSymsA.sec_rodata + 0x63cd)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13be0)) 0x1a 0x40 (symaddr (RtSymsA.sec_rodata + 0xf76c)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13c20)) 0x25 0x60 (symaddr (RtSymsA.sec_rodata + 0x10db)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13c80)) 0x1c 0x40 (symaddr (RtSymsA.sec_rodata + 0x9bd1)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13cc0)) 0x16 0x40 (symaddr (RtSymsA.sec_rodata + 0xf774)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13d00)) 0x1c 0x40 (symaddr (RtSymsA.sec_rodata + 0xdb89)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13d40)) 0x16 0x40 (symaddr (RtSymsA.sec_rodata + 0xbe53)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13d80)) 0x1e 0x40 (symaddr (RtSymsA.sec_rodata + 0x947d)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13dc0)) 0x15 0x40 (symaddr (RtSymsA.sec_rodata + 0xb68a)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13e00)) 0x17 0x40 (symaddr (RtSymsA.sec_rodata + 0x187e)) (symaddr (RtSymsA.sec_rodata + 0x13e40)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13ea0)) 0x3e 0x60 (symaddr (RtSymsA.sec_rodata + 0x1886)) (symaddr (RtSymsA.sec_rodata + 0x14ac0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13f00)) 0x3e 0x60 (symaddr (RtSymsA.sec_rodata + 0xc784)) (symaddr (RtSymsA.sec_rodata + 0x14ac0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13f60)) 0x40 0x60 (symaddr (RtSymsA.sec_rodata + 0x6c09)) (symaddr (RtSymsA.sec_rodata + 0x14ac0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x13fc0)) 0x40 0x60 (symaddr (RtSymsA.sec_rodata + 0x55bf)) (symaddr (RtSymsA.sec_rodata + 0x14ac0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x14020)) 0x800 0xa00 (symaddr (RtSymsA.sec_rodata + 0x4c9b)) (symaddr (RtSymsA.sec_rodata + 0x14ac0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x14a20)) 0x80 0xa0 (symaddr (RtSymsA.sec_rodata + 0x189a)) (symaddr (RtSymsA.sec_rodata + 0x14ac0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x14b20)) 0x1e 0x40 (symaddr (RtSymsA.sec_rodata + 0xbe2a)) (symaddr (RtSymsA.sec_rodata + 0x14be0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x14b60)) 0x16 0x40 (symaddr (RtSymsA.sec_rodata + 0xe609)) (symaddr (RtSymsA.sec_rodata + 0x14be0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_rodata + 0x14ba0)) 0x1c 0x40 (symaddr (RtSymsA.sec_rodata + 0x10477)) (symaddr (RtSymsA.sec_rodata + 0x14be0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_data_rel_ro + 0x3e0)) 0xa0 0xc0 (symaddr (RtSymsA.sec_rodata + 0x9460)) (symaddr (RtSymsA.sec_rodata + 0x10f08)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_data_rel_ro + 0x4a0)) 0x50 0x80 (symaddr (RtSymsA.sec_rodata + 0xe610)) (symaddr (RtSymsA.sec_rodata + 0x110c0)) 0x0 0x0 (symaddr (RtSymsA.sec_bss + 0x535d40));
  mkGD (symaddr (RtSymsA.sec_data_rel_ro + 0x520)) 0x20 0x40 (symaddr (RtSymsA.sec_rodata + 0x9bc3)) (symaddr (RtSymsA.sec_rodata + 0x137c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_data_rel_ro + 0x560)) 0x20 0x40 (symaddr (RtSymsA.sec_rodata + 0xe625)) (symaddr (RtSymsA.sec_rodata + 0x137c0)) 0x0 0x0 0xffffffffffffffff;
  mkGD (symaddr (RtSymsA.sec_data_rel_ro + 0x5a0)) 0x20 0x40 (symaddr (RtSymsA.sec_rodata + 0xbe2f)) (symaddr (RtSymsA.sec_rodata + 0x137c0)) 0x0 0x0 0xffffffffffffffff ].

Lemma asan_gds_length : length asan_gds = 63%nat.
Proof. reflexivity. Qed.

Notation XS1_LO := 0x7fffc1f4%Z (only parsing).  Notation XS1_HI := (symaddr (shad (RtSymsA.sec_rodata + 0x14be0)))%Z (only parsing).
Notation XS2_LO := 0x8000fc54%Z (only parsing).  Notation XS2_HI := (symaddr (shad (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals)))%Z (only parsing).
Notation XS3_LO := 0x800107d8%Z (only parsing).  Notation XS3_HI := 0x800107d8%Z (only parsing).

Definition in_scratchb (d n : Z) : bool :=
  ((XS1_LO <=? d) && (d + n <=? XS1_HI)) || ((XS2_LO <=? d) && (d + n <=? XS2_HI)) || ((XS3_LO <=? d) && (d + n <=? XS3_HI)).

Definition odr_okb (o : Z) : bool := (o =? ODR_NONE) || (o =? 0x5f9c00) || (o =? 0x5f9c01) || (o =? (symaddr Symbols.Asan.s___odr_asan_gen__length_code)).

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
  /\ (gd_odr g = ODR_NONE \/ gd_odr g = 0x5f9c00 \/ gd_odr g = 0x5f9c01 \/ gd_odr g = (symaddr Symbols.Asan.s___odr_asan_gen__length_code))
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
  [((symaddr (Symbols.Asan.s_builtin + 0x108)%Z), (symaddr (Symbols.Asan.s_builtin + 0x110)%Z)); (0x5fa808, 0x5fa80c); (0x5fa828, (symaddr (Symbols.Asan.s___libc + 0x8)%Z)); (0x5fac90, (symaddr (Symbols.Asan.Sec.s_bss + 0x536dd8)%Z)); (0xc2ce0, (symaddr Symbols.Asan.s___stdout_FILE)); (0xc2dd0, (symaddr Symbols.Asan.s___stdin_FILE)); ((symaddr Symbols.Asan.s___stdin_FILE), 0xc3ec8); (0xc3f10, 0xc3f11); (0x5f9c00, 0x5f9c01); (0x5f9c01, 0x5f9c03)].
Definition XENV_FPA : list (Z * Z) :=
  [((symaddr Symbols.Asan.s_target_run_initialized), 0x5f9bd1); ((symaddr Symbols.Asan.s_oft_in_callback), (symaddr (Symbols.Asan.Sec.s_bss + 0x535d15)%Z)); ((symaddr (Symbols.Asan.s_builtin + 0x10)%Z), (symaddr (Symbols.Asan.s_builtin + 0x18)%Z)); ((symaddr (Symbols.Asan.s_builtin + 0x110)%Z), (symaddr (Symbols.Asan.s_builtin + 0x118)%Z)); ((symaddr (Symbols.Asan.s_builtin_tls + 0x20)%Z), 0x5fa4ac); (0x5fa5e8, (symaddr (Symbols.Asan.s_builtin + 0x10)%Z))] ++ XREST_FPA.

Definition XRESTA (m : mem) : Prop :=
  rw_cells asegs m (symaddr (Symbols.Asan.s_builtin + 0x108)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___sanitizer_cov_dump))]
  /\ rw_cells asegs m 0x5fa808 [C4 (Z_to_bv 64 0)]
  /\ (exists (cdt thr sec : byte) (tm1 : word),
        rw_cells asegs m 0x5fa828 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1])
  /\ rw_cells asegs m 0x5fac90 [C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m 0xc2ce0 [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___stderr_FILE))]
  /\ rw_cells asegs m 0xc2dd0 [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___stdout_FILE))]
  /\ stdin_file m /\ rw_cells asegs m 0xc2ec0 [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___stdin_FILE))]
  /\ gds_at m (symaddr RtSymsA.sec_asan_globals) asan_gds
  /\ (exists v : word, bv_unsigned v <> 0 /\ rw_cells asegs m 0xc3ec0 [C8 v])
  /\ rw_cells asegs m 0xc3f10 [C1 (Z_to_bv 8 0)]
  /\ (exists o1 o2 o3 : byte, rw_cells asegs m 0x5f9c00 [C1 o1] /\ rw_cells asegs m 0x5f9c01 [C1 o2]
                              /\ rw_cells asegs m (symaddr Symbols.Asan.s___odr_asan_gen__length_code) [C1 o3]).

Definition XCOREA (m : mem) : Prop :=
  (exists tid : Z, 1 <= tid < 2^31 /\ rw_cells asegs m (symaddr (Symbols.Asan.s_builtin_tls + 0x20)%Z) [C4 (Z_to_bv 64 tid)])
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
  split; [apply (R (symaddr (Symbols.Asan.s_builtin + 0x108)%Z) (symaddr (Symbols.Asan.s_builtin + 0x110)%Z)); [cbn; tauto| lia| cbn; lia| exact ATA]|].
  split; [apply (R 0x5fa808 0x5fa80c); [cbn; tauto| lia| cbn; lia| exact EXL]|].
  split; [destruct LIBC as (c1 & c2 & c3 & t & C); exists c1, c2, c3, t; apply (R 0x5fa828 (symaddr (Symbols.Asan.s___libc + 0x8)%Z)); [cbn; tauto| lia| cbn; lia| exact C]|].
  split; [apply (R 0x5fac90 (symaddr (Symbols.Asan.Sec.s_bss + 0x536dd8)%Z)); [cbn; tauto| lia| cbn; lia| exact OFL]|].
  split; [apply (R 0xc2ce0 (symaddr Symbols.Asan.s___stdout_FILE)); [cbn; tauto| lia| cbn; lia| exact SEU]|].
  split; [apply (R 0xc2dd0 (symaddr Symbols.Asan.s___stdin_FILE)); [cbn; tauto| lia| cbn; lia| exact SOU]|].
  split; [destruct SIN as (j0 & j1 & j2 & j3 & j4 & C); exists j0, j1, j2, j3, j4; apply (R (symaddr Symbols.Asan.s___stdin_FILE) 0xc3ec8); [cbn; tauto| lia| | exact C];
          destruct C as [[Hw _] _]; cbn in Hw; cbn [cells_size csize]; lia|].
  split; [apply (R (symaddr Symbols.Asan.s___stdin_FILE) 0xc3ec8); [cbn; tauto| lia| cbn; lia| exact SINU]|].
  split; [apply (gds_at_agree _ m m' _ GDS); intros a Ha; apply AG; exists (symaddr Symbols.Asan.s___stdin_FILE), 0xc3ec8; split; [cbn; tauto|];
          rewrite asan_gds_length in Ha; cbn in Ha; lia|].
  split; [destruct FLG as (v & Hv & C); exists v; split; [exact Hv| apply (R (symaddr Symbols.Asan.s___stdin_FILE) 0xc3ec8); [cbn; tauto| lia| cbn; lia| exact C]]|].
  split; [apply (R 0xc3f10 0xc3f11); [cbn; tauto| lia| cbn; lia| exact CPL]|].
  destruct ODR as (o1 & o2 & o3 & C1 & C2 & C3). exists o1, o2, o3. split; [| split].
  - apply (R 0x5f9c00 0x5f9c01); [cbn; tauto| lia| cbn; lia| exact C1].
  - apply (R 0x5f9c01 0x5f9c03); [cbn; tauto| lia| cbn; lia| exact C2].
  - apply (R 0x5f9c01 0x5f9c03); [cbn; tauto| lia| cbn; lia| exact C3].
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
    exists (symaddr (Symbols.Asan.s_builtin_tls + 0x20)%Z), 0x5fa4ac. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| lia].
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
Proof. exists (symaddr Symbols.Asan.s_oft_in_callback), (symaddr (Symbols.Asan.Sec.s_bss + 0x535d15)%Z). split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB; lia]. Qed.

Lemma XENV_locA : fp_local XENV_FPA XENVA.
Proof.
  intros m m' X AG. apply (XENVA_resume m m' X).
  - intros a (Ha & _). exact (AG a Ha).
  - apply (rw_cells_agree_nw asegs m m' _ _ (XENVA_incb m X)). intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG.
    exists (symaddr Symbols.Asan.s_oft_in_callback), (symaddr (Symbols.Asan.Sec.s_bss + 0x535d15)%Z). split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB in Ha; lia].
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
  ro_cells asegs m 0xbdea0 [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_asan_module_dtor)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___do_fini))]
  /\ ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0xd20)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZL7preinit)); C8 (Z_to_bv 64 0xbdea0)]
  /\ ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0x30)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___cxa_finalize)); C8 (Z_to_bv 64 0)]
  /\ (exists d : word, ro_cells asegs m (symaddr Symbols.Asan.s___dso_handle) [C8 d])
  /\ ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0xce0)%Z) [C8 (Z_to_bv 64 (symaddr RtSymsA.sec_asan_globals)); C8 (Z_to_bv 64 (symaddr (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals)))]
  /\ ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0x40)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN11__sanitizer14PageSizeCachedE))]
  /\ ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0x50)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE)); C8 (Z_to_bv 64 0xc7578);
                               C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan10kMidMemBegE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan10kMidMemEndE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan11kHighMemEndE));
                               C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN14__interception11real_memsetE))]
  /\ ro_cells asegs m (symaddr (Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE + 0x18)%Z) [C4 (Z_to_bv 64 1)]
  /\ rw_cells asegs m 0xc4e30 [C8 (Z_to_bv 64 0)]
  /\ ro_cells asegs m 0xc7578 [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells asegs m (symaddr Symbols.Asan.s__ZN6__asanL11asan_initedE) [C1 (Z_to_bv 8 1)]
  /\ ro_cells asegs m (symaddr Symbols.Asan.s__ZN6__asanL17can_poison_memoryE) [C1 (Z_to_bv 8 1)]
  /\ ro_cells asegs m (symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0x78)%Z) [C8 (Z_to_bv 64 0xffffffffffffffff)]
  /\ ro_cells asegs m (symaddr Symbols.Asan.s__ZN14__interception11real_memsetE) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_memset))]
  /\ ro_cells asegs m (symaddr Symbols.Asan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE) [C1 (Z_to_bv 8 0)]
  /\ stk asegs m XS1_LO XS1_HI /\ stk asegs m XS2_LO XS2_HI /\ stk asegs m XS3_LO XS3_HI.
