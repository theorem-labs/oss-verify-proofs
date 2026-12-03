(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_adler32_loops.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 284 of its 329 lines of code are new or changed and 303 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_adler32_loopsA.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZChecksum ZChkArith ZChkAdl AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_adler32 Zg_adler32_loops Zg_adler32.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit Z_adler32 Zg_adler32_ifaceA Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

Definition PA_AZ_EPI : Z := 0x9a1b0.
Definition PA_AZ_FIN : Z := 0x9a1a8.
Definition PA_AZ_MOD : Z := 0x9a160.
Definition PA_AZ_TAIL : Z := 0x9a15c.
Definition PA_AZ_TAIL1 : Z := 0x9a1f4.
Definition PA_AZ_BYTES : Z := 0x9a1f8.
Definition PA_AZ_DO16 : Z := 0x99e8c.
Definition PA_AZ_DO16T : Z := 0x9a090.
Definition PA_AZ_IN16 : Z := 0x99b44.
Definition PA_AZ_IN16T : Z := 0x99d48.
Definition PA_AZ_NBODY : Z := 0x99ac0.

Lemma az_iblk16A : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (x1 sp' gp tp x5 x6 x7 x10 x12 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (B ofs a b c : Z),
  bytes_at asegs m (B + ofs) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  acc asegs m (B + ofs) 16 ->
  0 <= B + ofs -> B + ofs + 16 < 2^47 -> - 2^31 <= c < 2^31 - 1 -> mem_inv asegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt asegs (fun ms' => exists x1' x5' x6' x7' x10' x13' x14' x19' x20' x21' x22' x23' x24' x25' x26' x27' x28' x29' x30',
      ms' = MS (mkR x1' sp' gp tp x5' x6' x7' (wz (SHB + (B + ofs) / 8 + 2)) (wz (c + 1)) x10' (wz B) x12 x13' x14' (wz (snd ab)) (wz SHB) (wz (fst ab))
                   (wz (ofs + 16)) x19' x20' x21' x22' x23' x24' x25' x26' x27' x28' x29' x30' x31)
               F (wz PA_AZ_IN16T) fc None m (seg_rom asegs))
    (MS (mkR x1 sp' gp tp x5 x6 x7 (wz (SHB + (B + ofs) / 8)) (wz c) x10 (wz B) x12 x13 x14 (wz b) (wz SHB) (wz a) (wz ofs)
             x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_IN16) fc None m (seg_rom asegs)).
Proof.
  intros until c; intros BY ACC Hp Hl Hc MI. cbv zeta. unfold PA_AZ_IN16, PA_AZ_IN16T, SHB in *.

  az_sh0 ACC (B + ofs) RS0 OK0 BB0.
  zs. clear RS0. rewrite (sxb_small _) by lia. zs. join 5 0x99b50; [zs; sh_cases OK0; clear OK0 BB0|clear OK0 BB0].

  az_grp BY ACC (B + ofs) 1 6 0x99b68. az_grp BY ACC (B + ofs) 2 6 0x99b80. az_grp BY ACC (B + ofs) 3 6 0x99b98.
  az_grp BY ACC (B + ofs) 4 6 0x99bb0. az_grp BY ACC (B + ofs) 5 6 0x99bc8. az_grp BY ACC (B + ofs) 6 6 0x99be0.
  az_grp BY ACC (B + ofs) 7 6 0x99bf8. az_grp BY ACC (B + ofs) 8 6 0x99c10. az_grp BY ACC (B + ofs) 9 6 0x99c28.
  az_grp BY ACC (B + ofs) 10 6 0x99c40. az_grp BY ACC (B + ofs) 11 6 0x99c58. az_grp BY ACC (B + ofs) 12 6 0x99c70.
  az_grp BY ACC (B + ofs) 13 6 0x99c88. az_grp BY ACC (B + ofs) 14 6 0x99ca0. az_grp BY ACC (B + ofs) 15 14 0x99cb8.

  az_rd BY (B + ofs) 15 RD15. zs. zs. clear RD15 BY ACC. zs_to 0x99d48. rewrite (swrap32_cnt c) by lia. cbv beta.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. do 19 eexists. zreg_eq.
Qed.

Lemma az_in16A : forall (j : nat) (d : list byte)
    (x1 sp' gp tp x5 x6 x7 x10 x12 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (B ofs a b : Z),
  bytes_at asegs m (B + ofs) d -> acc asegs m (B + ofs) (16 * Z.of_nat j) ->
  (1 <= j <= 347)%nat -> 16 * Z.of_nat j <= Z.of_nat (length d) ->
  0 <= B + ofs -> B + ofs + Z.of_nat (length d) < 2^47 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists x1' x5' x6' x7' x10' x13' x14' x19' x20' x21' x22' x23' x24' x25' x26' x27' x28' x29' x30',
      ms' = MS (mkR x1' sp' gp tp x5' x6' x7' (wz (SHB + (B + ofs) / 8 + 2 * Z.of_nat j)) (wz 0) x10' (wz B) x12 x13' x14'
                   (wz (snd (adl_raw (bZ (firstn (j * 16) d)) a b))) (wz SHB) (wz (fst (adl_raw (bZ (firstn (j * 16) d)) a b)))
                   (wz (ofs + 16 * Z.of_nat j)) x19' x20' x21' x22' x23' x24' x25' x26' x27' x28' x29' x30' x31)
               F (wz PA_AZ_NBODY) fc None m (seg_rom asegs))
    (MS (mkR x1 sp' gp tp x5 x6 x7 (wz (SHB + (B + ofs) / 8)) (wz (- Z.of_nat j)) x10 (wz B) x12 x13 x14 (wz b) (wz SHB) (wz a) (wz ofs)
             x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_IN16) fc None m (seg_rom asegs)).
Proof.
  induction j as [|j IH]; intros until b; intros BY ACC Hj Hlo Hp Hl MI; [lia|].
  rewrite Nat2Z.inj_succ in *.
  do 16 (let c := fresh "c" in destruct d as [|c d]; [cbn [length] in Hlo; lia|]).
  cbn [length] in Hlo, Hl. rewrite !Nat2Z.inj_succ in Hlo, Hl.
  assert (BY' : bytes_at asegs m (B + (ofs + 16)) d).
  { lazymatch type of BY with bytes_at _ _ _ (?a0::?a1::?a2::?a3::?a4::?a5::?a6::?a7::?a8::?a9::?a10::?a11::?a12::?a13::?a14::?a15::d) =>
      change (bytes_at asegs m (B + ofs) ([a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14;a15] ++ d)) in BY end.
    pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) BY)) as H. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in H.
    replace (B + ofs + 16) with (B + (ofs + 16)) in H by lia. exact H. }
  pose proof (acc_sub asegs m (B + ofs) _ (B + ofs) 16 ACC ltac:(lia) ltac:(lia)) as ACC1.
  pose proof (acc_sub asegs m (B + ofs) _ (B + (ofs + 16)) (16 * Z.of_nat j) ACC ltac:(lia) ltac:(lia)) as ACC'.
  rewrite P.Zg_adler32_loops.firstn_blk, P.Zg_adler32_loops.bZ_app, adl_raw_app'.
  eapply evt_cut; [eapply az_iblk16A; [exact BY | exact ACC1 | lia | lia | lia | exact MI] |].
  intros ms' (x1' & x5' & x6' & x7' & x10' & x13' & x14' & x19' & x20' & x21' & x22' & x23' & x24' & x25' & x26' & x27' & x28' & x29' & x30' & ->).
  unfold PA_AZ_IN16T. zs. destruct (Nat.eq_dec j 0) as [->|NZ].
  - br_false. unfold PA_AZ_NBODY. zs. rewrite P.Zg_adler32_loops.firstn_blk0. cbn [bZ map adl_raw].
    apply evt_done. do 19 eexists. zreg_eq.
  - br_true.
    with_regs ltac:(fun y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 =>
      lazymatch y17 with Z_to_bv _ ?A => lazymatch y15 with Z_to_bv _ ?Bv =>
        eapply evt_mono; [eapply evt_eq; [| eapply (IH d) with (ofs := ofs + 16) (a := A) (b := Bv);
                          [exact BY' | exact ACC' | lia | lia | lia | lia | exact MI]]; zreg_eq |] end end).
    intros ms' (x1'' & x5'' & x6'' & x7'' & x10'' & x13'' & x14'' & x19'' & x20'' & x21'' & x22'' & x23'' & x24'' & x25'' & x26'' & x27'' & x28'' & x29'' & x30'' & ->).
    do 19 eexists. zreg_eq.
Qed.

Lemma az_blk16A : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (x1 sp' gp tp x5 x8 x9 x10 x11 x12 x13 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (p ofs a b n : Z),
  bytes_at asegs m (p + ofs) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  acc asegs m (p + ofs) 16 ->
  0 <= p + ofs -> p + ofs + 16 < 2^47 -> 16 <= n < 2^32 -> mem_inv asegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt asegs (fun ms' => exists x1' x5' x8' x9' x10' x13' x18' x19' x20' x21' x22' x23' x24' x25' x26' x27' x29' x30',
      ms' = MS (mkR x1' sp' gp tp x5' (wz (SHB + (p + ofs) / 8 + 2)) (wz (n - 16)) x8' x9' x10' (wz (p + ofs)) x12 x13' (wz (ofs + 16))
                   (wz (snd ab)) (wz SHB) (wz (fst ab)) x18' x19' x20' x21' x22' x23' x24' x25' x26' x27' (wz 15) x29' x30' (wz p))
               F (wz PA_AZ_DO16T) fc None m (seg_rom asegs))
    (MS (mkR x1 sp' gp tp x5 (wz (SHB + (p + ofs) / 8)) (wz n) x8 x9 x10 x11 x12 x13 (wz ofs) (wz b) (wz SHB) (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (wz 15) x29 x30 (wz p))
        F (wz PA_AZ_DO16) fc None m (seg_rom asegs)).
Proof.
  intros until n; intros BY ACC Hp Hl Hn MI. cbv zeta. unfold PA_AZ_DO16, PA_AZ_DO16T, SHB in *.

  az_sh0 ACC (p + ofs) RS0 OK0 BB0.
  zs. clear RS0. rewrite (sxb_small _) by lia. zs. join 10 0x99e98; [zs; sh_cases OK0; clear OK0 BB0|clear OK0 BB0].

  az_grp BY ACC (p + ofs) 1 29 0x99eb0. az_grp BY ACC (p + ofs) 2 30 0x99ec8. az_grp BY ACC (p + ofs) 3 8 0x99ee0.
  az_grp BY ACC (p + ofs) 4 9 0x99ef8. az_grp BY ACC (p + ofs) 5 18 0x99f10. az_grp BY ACC (p + ofs) 6 19 0x99f28.
  az_grp BY ACC (p + ofs) 7 20 0x99f40. az_grp BY ACC (p + ofs) 8 21 0x99f58. az_grp BY ACC (p + ofs) 9 22 0x99f70.
  az_grp BY ACC (p + ofs) 10 23 0x99f88. az_grp BY ACC (p + ofs) 11 24 0x99fa0. az_grp BY ACC (p + ofs) 12 25 0x99fb8.
  az_grp BY ACC (p + ofs) 13 26 0x99fd0. az_grp BY ACC (p + ofs) 14 27 0x99fe8. az_grp BY ACC (p + ofs) 15 1 0x9a000.

  az_rd BY (p + ofs) 15 RD15. zs. zs. zs. clear RD15 BY ACC. zs_to 0x9a090. cbv beta.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. do 18 eexists. zreg_eq.
Qed.

Lemma az_do16A : forall (q : nat) (d : list byte)
    (x1 sp' gp tp x5 x8 x9 x10 x11 x12 x13 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (p ofs a b n : Z),
  bytes_at asegs m (p + ofs) d -> acc asegs m (p + ofs) (16 * Z.of_nat q) ->
  (1 <= q)%nat -> 16 * Z.of_nat q <= Z.of_nat (length d) -> 16 * Z.of_nat q <= n < 16 * Z.of_nat q + 16 -> n < 2^32 ->
  0 <= p + ofs -> p + ofs + Z.of_nat (length d) < 2^47 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists x1' x5' x8' x9' x10' x11' x13' x18' x19' x20' x21' x22' x23' x24' x25' x26' x27' x29' x30',
      ms' = MS (mkR x1' sp' gp tp x5' (wz (SHB + (p + ofs) / 8 + 2 * Z.of_nat q)) (wz (n - 16 * Z.of_nat q)) x8' x9' x10' x11' x12 x13'
                   (wz (ofs + 16 * Z.of_nat q))
                   (wz (snd (adl_raw (bZ (firstn (q * 16) d)) a b))) (wz SHB) (wz (fst (adl_raw (bZ (firstn (q * 16) d)) a b)))
                   x18' x19' x20' x21' x22' x23' x24' x25' x26' x27' (wz 15) x29' x30' (wz p))
               F (wz PA_AZ_TAIL) fc None m (seg_rom asegs))
    (MS (mkR x1 sp' gp tp x5 (wz (SHB + (p + ofs) / 8)) (wz n) x8 x9 x10 x11 x12 x13 (wz ofs) (wz b) (wz SHB) (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (wz 15) x29 x30 (wz p))
        F (wz PA_AZ_DO16) fc None m (seg_rom asegs)).
Proof.
  induction q as [|q IH]; intros until n; intros BY ACC Hq Hlo Hn Hn32 Hp Hl MI; [lia|].
  rewrite Nat2Z.inj_succ in *.
  do 16 (let c := fresh "c" in destruct d as [|c d]; [cbn [length] in Hlo; lia|]).
  cbn [length] in Hlo, Hl. rewrite !Nat2Z.inj_succ in Hlo, Hl.
  assert (BY' : bytes_at asegs m (p + (ofs + 16)) d).
  { lazymatch type of BY with bytes_at _ _ _ (?a0::?a1::?a2::?a3::?a4::?a5::?a6::?a7::?a8::?a9::?a10::?a11::?a12::?a13::?a14::?a15::d) =>
      change (bytes_at asegs m (p + ofs) ([a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14;a15] ++ d)) in BY end.
    pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) BY)) as H. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in H.
    replace (p + ofs + 16) with (p + (ofs + 16)) in H by lia. exact H. }
  pose proof (acc_sub asegs m (p + ofs) _ (p + ofs) 16 ACC ltac:(lia) ltac:(lia)) as ACC1.
  pose proof (acc_sub asegs m (p + ofs) _ (p + (ofs + 16)) (16 * Z.of_nat q) ACC ltac:(lia) ltac:(lia)) as ACC'.
  rewrite P.Zg_adler32_loops.firstn_blk, P.Zg_adler32_loops.bZ_app, adl_raw_app'.
  eapply evt_cut; [eapply az_blk16A; [exact BY | exact ACC1 | lia | lia | lia | exact MI] |].
  intros ms' (x1' & x5' & x8' & x9' & x10' & x13' & x18' & x19' & x20' & x21' & x22' & x23' & x24' & x25' & x26' & x27' & x29' & x30' & ->).
  unfold PA_AZ_DO16T. zs. destruct (Nat.eq_dec q 0) as [->|NZ].
  - br_false. unfold PA_AZ_TAIL. zs. rewrite P.Zg_adler32_loops.firstn_blk0. cbn [bZ map adl_raw].
    apply evt_done. do 19 eexists. zreg_eq.
  - br_true.
    with_regs ltac:(fun y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 =>
      lazymatch y17 with Z_to_bv _ ?A => lazymatch y15 with Z_to_bv _ ?Bv =>
        eapply evt_mono; [eapply evt_eq; [| eapply (IH d) with (ofs := ofs + 16) (a := A) (b := Bv) (n := n - 16);
                          [exact BY' | exact ACC' | lia | lia | lia | lia | lia | lia | exact MI]]; zreg_eq |] end end).
    intros ms' (x1'' & x5'' & x8'' & x9'' & x10'' & x11'' & x13'' & x18'' & x19'' & x20'' & x21'' & x22'' & x23'' & x24'' & x25'' & x26'' & x27'' & x29'' & x30'' & ->).
    do 19 eexists. zreg_eq.
Qed.

Lemma az_epiA : forall (sp v lo : Z) (j : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  rw_cells asegs m (sp + -160) (CB 56 j :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk asegs m lo (sp + -160) -> lo <= sp - 160 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  mem_inv asegs m -> munch [(sp - 160, sp)] m0 m -> wmono asegs m0 m ->
  evt asegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v lo m0)
    (MS (mkR x1 (wz (sp + -160)) gp tp x5 x6 x7 x8 x9 (wz v) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_EPI) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH MI MU WM. unfold PA_AZ_EPI, adler32_postAS, ad_saved in *.
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz (sp + -160)) = sp + -160) by (apply unsigned_lit; lia).
  do 13 zs. zs. release_frame FR ST sp. zs.
  apply evt_done. do 16 eexists. exists m.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

Lemma az_finA : forall (sp a b lo : Z) (j : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  rw_cells asegs m (sp + -160) (CB 56 j :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk asegs m lo (sp + -160) -> lo <= sp - 160 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= a < 2^16 -> 0 <= b < 2^16 ->
  mem_inv asegs m -> munch [(sp - 160, sp)] m0 m -> wmono asegs m0 m ->
  evt asegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z.lor (b * 2 ^ 16) a) lo m0)
    (MS (mkR x1 (wz (sp + -160)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_FIN) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH Ha Hb MI MU WM. unfold PA_AZ_FIN.
  do 2 zs. rewrite P.Zg_adler32_loops.shl16_small by lia.
  eapply az_epiA; eassumption.
Qed.

Ltac az_magicA MI :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    let bs := eval vm_compute in (option.default [] (image_bytes asegs 0x10310 8)) in
    let RO := fresh "ROM" in
    assert (RO : ro_cells asegs mm 0x10310 [CB (length bs) bs])
      by (apply ro_cells_image; [exact MI| vm_compute; reflexivity| lia| cbn; lia]);
    cbn [length] in RO end.

(* the SAVED auipc base at 32(sp) is the record's: auipc a4,0xfff77 at 0x99ae0 = 0x10ae0 (68320);
   the magic's ROM cell is 0x10ae0 - 2000 = 0x10310 (`ld a0,-2000(a0)` at 0x99b24).  64804 (0xfd24) cannot be an auipc
   result at 0x99ae0 (low 12 bits 0xd24, not 0xae0). *)
Definition az_frameM (j1 j2 : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  CB 32 j1 :: C8 (wz 68224) :: CB 16 j2 :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Lemma az_frameM_56 : forall (m : mem) A j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra,
  rw_cells asegs m A (az_frameM j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells asegs m A (CB 56 (j1 ++ cells_bytes [C8 (wz 68224)] ++ j2) :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Proof.
  intros. pose proof (rw_cells_merge asegs m A [] [CB 32 j1; C8 (wz 68224); CB 16 j2] (ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) H) as M.
  cbn [app cells_size cells_bytes csize cbytes Nat.add] in M. rewrite app_nil_r in M. exact M.
Qed.

(* 1.4: `sub a2,a7,a1` is reduced mod 2^64 before the `srl`, so the step leaves one more mod than az_red1 has. *)
Lemma az_red3 : forall x, 0 <= x < RLIM ->
  x - (Z.shiftr ((Z.shiftr ((x - (P.Zg_adler32_loops.azq x) mod 18446744073709551616) mod 18446744073709551616) 1
                  + P.Zg_adler32_loops.azq x) mod 18446744073709551616) 15 * 65521) mod 18446744073709551616
  = x mod ABASE.
Proof.
  intros x Hx. pose proof (RQ_bound x Hx) as Q. unfold RQ, AMAGIC_IMAGE in Q.
  change (983265 * 4294967296 + 221234637) with 4223091239536077 in Q. fold (P.Zg_adler32_loops.azq x) in Q.
  rewrite (Z.mod_small (x - P.Zg_adler32_loops.azq x mod 18446744073709551616) 18446744073709551616).
  - apply P.Zg_adler32_loops.az_red1; exact Hx.
  - rewrite (Z.mod_small (P.Zg_adler32_loops.azq x) 18446744073709551616); unfold RLIM in *; lia.
Qed.

Lemma az_modA : forall (sp a b lo : Z) (j1 j2 : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  rw_cells asegs m (sp + -160) (az_frameM j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk asegs m lo (sp + -160) -> lo <= sp - 160 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= a < RLIM -> 0 <= b < RLIM ->
  mem_inv asegs m -> munch [(sp - 160, sp)] m0 m -> wmono asegs m0 m ->
  evt asegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z.lor ((b mod ABASE) * 2 ^ 16) (a mod ABASE)) lo m0)
    (MS (mkR x1 (wz (sp + -160)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_MOD) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH Ha Hb MI MU WM.
  unfold PA_AZ_MOD, RLIM, az_frameM, ad_saved in *. az_magicA MI.
  assert (EU : bv_unsigned (wz (sp + -160)) = sp + -160) by (apply unsigned_lit; lia).
  pose proof (RQ_bound a Ha) as Qa. pose proof (RQ_bound b Hb) as Qb.
  pose proof (RH_bound a Ha) as Ha2. pose proof (RH_bound b Hb) as Hb2.
  pose proof (RT_bound a Ha) as Ta. pose proof (RT_bound b Hb) as Tb.
  unfold RT, RH, RD, RQ, AMAGIC_IMAGE in Qa, Qb, Ha2, Hb2, Ta, Tb.
  change (983265 * 4294967296 + 221234637) with 4223091239536077 in *.
  zs. zs. do 16 zs. rewrite !Z.add_opp_r. fold (P.Zg_adler32_loops.azq a) (P.Zg_adler32_loops.azq b).
  rewrite ?az_red3, ?P.Zg_adler32_loops.az_red1, ?P.Zg_adler32_loops.az_red2 by (unfold RLIM; lia).
  pose proof (Z.mod_pos_bound a ABASE ltac:(unfold ABASE; lia)) as Ma. pose proof (Z.mod_pos_bound b ABASE ltac:(unfold ABASE; lia)) as Mb.
  unfold ABASE in Ma, Mb.
  eapply (az_finA sp); first [apply (az_frameM_56 m); exact FR | exact ST | exact MI | exact MU | exact WM | unfold ABASE; lia].
Qed.

Lemma az_bytesA : forall (d : list byte) (x1 sp' gp tp x5 x6 x7 x8 x9 x10 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (p a b : Z),
  bytes_at asegs m p d -> acc asegs m p (Z.of_nat (length d)) -> d <> [] -> 0 <= p -> p + Z.of_nat (length d) < 2^47 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists x10' x13',
      ms' = MS (mkR x1 sp' gp tp x5 x6 x7 x8 x9 x10' (wz (p + Z.of_nat (length d))) (wz 0) x13' x14
                   (wz (snd (adl_raw (bZ d) a b))) (wz SHB) (wz (fst (adl_raw (bZ d) a b)))
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 (wz (p + Z.of_nat (length d)))) F (wz PA_AZ_MOD) fc None m (seg_rom asegs))
    (MS (mkR x1 sp' gp tp x5 x6 x7 x8 x9 x10 (wz p) (wz (Z.of_nat (length d))) x13 x14 (wz b) (wz SHB) (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 (wz p))
        F (wz PA_AZ_BYTES) fc None m (seg_rom asegs)).
Proof.
  induction d as [|c d IH]; intros until b; intros BY ACC NE Hp Hl MI; [congruence|].
  cbn [length] in Hl, ACC, BY |- *. rewrite Nat2Z.inj_succ in *. unfold SHB in *.
  pose proof (bv_unsigned_in_range 8 c) as RC. change (bv_modulus 8) with 256 in RC.
  assert (BY' : bytes_at asegs m (p + 1) d).
  { change (c :: d) with ([c] ++ d) in BY. apply bytes_at_app in BY. exact (proj2 BY). }
  pose proof (acc_sub asegs m p _ (p + 1) (Z.of_nat (length d)) ACC ltac:(lia) ltac:(lia)) as ACC'.
  unfold PA_AZ_BYTES. az_sh1 ACC p RS OK BB.
  zs. zs. zs. clear RS. rewrite (sxb_small _) by lia. join 10 0x9a208; [zs; sh_cases OK; clear OK BB | clear OK BB ACC].
  az_rd BY p 0 Rd. zs. clear Rd BY. do 5 zs.
  replace (wz (a + bv_unsigned c + b)) with (wz (b + (a + bv_unsigned c))) by (f_equal; lia).
  rewrite P.Zg_adler32_loops.bZ_cons, adl_raw_cons.
  destruct d as [|c2 d2].
  -
    cbn [length] in *. replace (Z.succ (Z.of_nat 0)) with 1 in * by reflexivity. zs. br_false. unfold PA_AZ_MOD. zs.
    apply evt_done. do 2 eexists. cbn [bZ map adl_raw fst snd]. zreg_eq.
  - pose proof (Nat2Z.is_nonneg (length d2)) as L2. cbn [length] in *. rewrite !Nat2Z.inj_succ in *.
    zs. br_true.
    eapply evt_mono; [eapply evt_eq; [| eapply (IH x1 sp' gp tp) with (p := p + 1) (a := a + bv_unsigned c) (b := b + (a + bv_unsigned c)); [exact BY' | exact ACC' | discriminate | lia | lia | exact MI]]; zreg_eq |].
    intros ms' (x10' & x13' & ->). do 2 eexists. zreg_eq.
Qed.

Lemma az_tail1A : forall (d : list byte) (sp a b p lo : Z) (j1 j2 : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x10 x11 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  rw_cells asegs m (sp + -160) (az_frameM j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk asegs m lo (sp + -160) -> lo <= sp - 160 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  bytes_at asegs m p d -> acc asegs m p (Z.of_nat (length d)) -> d <> [] -> Z.of_nat (length d) <= 15 -> 0 <= p -> p + Z.of_nat (length d) < 2^47 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv asegs m -> munch [(sp - 160, sp)] m0 m -> wmono asegs m0 m ->
  evt asegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR x1 (wz (sp + -160)) gp tp x5 x6 x7 x8 x9 x10 x11 (wz (Z.of_nat (length d))) x13 x14 (wz b) (wz SHB) (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 (wz p))
        F (wz PA_AZ_TAIL1) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH BY ACC NE LE Hp Hl Ha Hb MI MU WM.
  destruct (P.Zg_adler32_loops.adl_bnd d a b (2^32) (2^39) 15 ltac:(lia) ltac:(lia) LE) as [B1 B2].
  unfold PA_AZ_TAIL1. zs.
  eapply evt_cut.
  { eapply evt_eq; [| eapply (az_bytesA d); [exact BY | exact ACC | exact NE | lia | lia | exact MI]]. zreg_eq. }
  intros ms' (x10' & x13' & ->).
  eapply az_modA; first [exact FR | exact ST | exact MI | exact MU | exact WM | unfold RLIM; lia].
Qed.

Lemma az_tailA : forall (d : list byte) (sp a b p k n lo : Z) (j1 j2 : list byte)
    (x1 gp tp x5 x6 x8 x9 x10 x11 x13 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  rw_cells asegs m (sp + -160) (az_frameM j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk asegs m lo (sp + -160) -> lo <= sp - 160 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  bytes_at asegs m (p + k) d -> acc asegs m (p + k) (Z.of_nat (length d)) -> Z.of_nat (length d) <= 15 ->
  n = k + Z.of_nat (length d) -> 0 <= k -> 0 <= n < 2^32 -> 0 <= p -> p + n < 2^47 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv asegs m -> munch [(sp - 160, sp)] m0 m -> wmono asegs m0 m ->
  evt asegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR x1 (wz (sp + -160)) gp tp x5 x6 (wz (n - k)) x8 x9 x10 x11 (wz n) x13 (wz k) (wz b) (wz SHB) (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 (wz p))
        F (wz PA_AZ_TAIL) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH BY ACC LE Hn Hk Hn32 Hp Hl Ha Hb MI MU WM.
  unfold PA_AZ_TAIL. destruct d as [|c d].
  - cbn [length Z.of_nat] in Hn. zs. br_false. cbn [bZ map adl_raw fst snd].
    eapply az_modA; first [exact FR | exact ST | exact MI | exact MU | exact WM | unfold RLIM; lia].
  - pose proof (Nat2Z.is_nonneg (length d)) as L2. cbn [length] in Hn, LE. rewrite ?Nat2Z.inj_succ in Hn, LE.
    zs. br_true. zs. zs.
    eapply evt_eq; [| eapply (az_tail1A (c :: d)) with (p := p + k);
      first [exact FR | exact ST | exact BY | exact ACC | discriminate | exact MI | exact MU | exact WM | cbn [length]; lia ] ].
    zreg_eq.
Qed.
