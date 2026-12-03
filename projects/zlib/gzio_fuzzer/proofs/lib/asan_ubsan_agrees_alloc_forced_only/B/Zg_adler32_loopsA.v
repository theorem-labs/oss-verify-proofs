(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_adler32_loops.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 311 of its 354 lines of code are new or changed and 335 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_adler32_loopsA.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZChecksum ZChkArith ZChkAdl AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_adler32 Zg_adler32_loops Zg_adler32.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit Z_adler32 Zg_adler32_ifaceA Zg_adler32_kitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

Definition PA_AZ_EPI : Z := 0x96238.
Definition PA_AZ_FIN : Z := 0x96230.
Definition PA_AZ_MOD : Z := 0x961e8.
Definition PA_AZ_TAIL : Z := 0x961e0.
Definition PA_AZ_TAIL1 : Z := 0x96274.
Definition PA_AZ_BYTES0 : Z := 0x9627c.
Definition PA_AZ_BYTES : Z := 0x96284.
Definition PA_AZ_DO16 : Z := 0x95e90.
Definition PA_AZ_DO16T : Z := 0x96118.
Definition PA_AZ_IN16 : Z := 0x95ac8.
Definition PA_AZ_IN16T : Z := 0x95d44.
Definition PA_AZ_NBODY : Z := 0x95a30.
Definition AZ_TRAP : Z := 0x962c8.
Definition AZ_AUIPC : Z := 68072.

Lemma ltu_neg_false : forall p a, 0 <= a -> a + Z.pos p <= 2^64 -> bv_ltu (Z_to_bv 64 (Zneg p)) (Z_to_bv 64 a) = false.
Proof.
  intros p a Ha Hp. unfold bv_ltu. rewrite (Z_to_bv_eqm (Zneg p) (2^64 - Z.pos p)).
  2:{ rewrite <- (Z.mod_add (Zneg p) 1 (2^64)) by lia. f_equal. }
  rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia.
Qed.
Lemma eqb_neg_false : forall p a, 0 <= a -> a + Z.pos p < 2^64 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 (Zneg p)) = false.
Proof.
  intros p a Ha Hp. unfold bv_eqb. rewrite (Z_to_bv_eqm (Zneg p) (2^64 - Z.pos p)).
  2:{ rewrite <- (Z.mod_add (Zneg p) 1 (2^64)) by lia. f_equal. }
  rewrite !unsigned_lit by lia. apply Z.eqb_neq. lia.
Qed.
Ltac gcond tac := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv iota| symmetry; tac; lia] end.
Ltac gE := zs; gcond ltac:(apply eqb_neg_false).
Ltac gN := zs; gcond ltac:(apply ltu_neg_false).

Lemma az_iblk16A : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (sp' gp tp x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (B ofs a b c : Z),
  bytes_at bsegs m (B + ofs) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  acc bsegs m (B + ofs) 16 ->
  0 <= B + ofs -> B + ofs + 16 < 2^47 -> - 2^31 <= c < 2^31 - 1 -> mem_inv bsegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt bsegs (fun ms' => exists x7' x8' x9' x10' x12' x13' x14' x18' x19' x20' x21' x22' x23' x24' x27' x28' x29' x30' x31',
      ms' = MS (mkR (wz (c + 1)) sp' gp tp (wz SHB) (wz (ofs + 16)) x7' x8' x9' x10' (wz B) x12' x13' x14' (wz (snd ab))
                   (wz (SHB + (B + ofs) / 8 + 2)) (wz (fst ab)) x18' x19' x20' x21' x22' x23' x24' (wz (-16)) (wz (-17))
                   x27' x28' x29' x30' x31')
               F (wz PA_AZ_IN16T) fc None m (seg_rom bsegs))
    (MS (mkR (wz c) sp' gp tp (wz SHB) (wz ofs) x7 x8 x9 x10 (wz B) x12 x13 x14 (wz b) (wz (SHB + (B + ofs) / 8)) (wz a)
             x18 x19 x20 x21 x22 x23 x24 (wz (-16)) (wz (-17)) x27 x28 x29 x30 x31)
        F (wz PA_AZ_IN16) fc None m (seg_rom bsegs)).
Proof.
  intros until c; intros BY ACC Hp Hl Hc MI. cbv zeta. unfold PA_AZ_IN16, PA_AZ_IN16T, SHB in *.

  zs. zs. gE. do 13 (zs; gN). gN. gN.

  az_sh0 ACC (B + ofs) RS0 OK0 BB0.
  zs. clear RS0. rewrite (sxb_small _) by lia. join 12 0x95b4c; [zs; sh_cases OK0; clear OK0 BB0|clear OK0 BB0].

  az_grp BY ACC (B + ofs) 1 7 0x95b64. az_grp BY ACC (B + ofs) 2 28 0x95b7c. az_grp BY ACC (B + ofs) 3 28 0x95b94.
  az_grp BY ACC (B + ofs) 4 29 0x95bac. az_grp BY ACC (B + ofs) 5 30 0x95bc4. az_grp BY ACC (B + ofs) 6 31 0x95bdc.
  az_grp BY ACC (B + ofs) 7 8 0x95bf4. az_grp BY ACC (B + ofs) 8 9 0x95c0c. az_grp BY ACC (B + ofs) 9 18 0x95c24.
  az_grp BY ACC (B + ofs) 10 19 0x95c3c. az_grp BY ACC (B + ofs) 11 20 0x95c54. az_grp BY ACC (B + ofs) 12 21 0x95c6c.
  az_grp BY ACC (B + ofs) 13 22 0x95c84. az_grp BY ACC (B + ofs) 14 23 0x95c9c. az_grp BY ACC (B + ofs) 15 14 0x95cb4.

  az_rd BY (B + ofs) 15 RD15. zs. zs. clear RD15 BY ACC. zs_to 0x95d44. rewrite (swrap32_cnt c) by lia. cbv beta.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. do 19 eexists. zreg_eq.
Qed.

Lemma az_in16A : forall (j : nat) (d : list byte)
    (sp' gp tp x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (B ofs a b : Z),
  bytes_at bsegs m (B + ofs) d -> acc bsegs m (B + ofs) (16 * Z.of_nat j) ->
  (1 <= j <= 347)%nat -> 16 * Z.of_nat j <= Z.of_nat (length d) ->
  0 <= B + ofs -> B + ofs + Z.of_nat (length d) < 2^47 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x7' x8' x9' x10' x12' x13' x14' x18' x19' x20' x21' x22' x23' x24' x27' x28' x29' x30' x31',
      ms' = MS (mkR (wz 0) sp' gp tp (wz SHB) (wz (ofs + 16 * Z.of_nat j)) x7' x8' x9' x10' (wz B) x12' x13' x14'
                   (wz (snd (adl_raw (bZ (firstn (j * 16) d)) a b))) (wz (SHB + (B + ofs) / 8 + 2 * Z.of_nat j))
                   (wz (fst (adl_raw (bZ (firstn (j * 16) d)) a b)))
                   x18' x19' x20' x21' x22' x23' x24' (wz (-16)) (wz (-17)) x27' x28' x29' x30' x31')
               F (wz PA_AZ_NBODY) fc None m (seg_rom bsegs))
    (MS (mkR (wz (- Z.of_nat j)) sp' gp tp (wz SHB) (wz ofs) x7 x8 x9 x10 (wz B) x12 x13 x14 (wz b) (wz (SHB + (B + ofs) / 8)) (wz a)
             x18 x19 x20 x21 x22 x23 x24 (wz (-16)) (wz (-17)) x27 x28 x29 x30 x31)
        F (wz PA_AZ_IN16) fc None m (seg_rom bsegs)).
Proof.
  induction j as [|j IH]; intros until b; intros BY ACC Hj Hlo Hp Hl MI; [lia|].
  rewrite Nat2Z.inj_succ in *.
  do 16 (let c := fresh "c" in destruct d as [|c d]; [cbn [length] in Hlo; lia|]).
  cbn [length] in Hlo, Hl. rewrite !Nat2Z.inj_succ in Hlo, Hl.
  assert (BY' : bytes_at bsegs m (B + (ofs + 16)) d).
  { lazymatch type of BY with bytes_at _ _ _ (?a0::?a1::?a2::?a3::?a4::?a5::?a6::?a7::?a8::?a9::?a10::?a11::?a12::?a13::?a14::?a15::d) =>
      change (bytes_at bsegs m (B + ofs) ([a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14;a15] ++ d)) in BY end.
    pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) BY)) as H. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in H.
    replace (B + ofs + 16) with (B + (ofs + 16)) in H by lia. exact H. }
  pose proof (acc_sub bsegs m (B + ofs) _ (B + ofs) 16 ACC ltac:(lia) ltac:(lia)) as ACC1.
  pose proof (acc_sub bsegs m (B + ofs) _ (B + (ofs + 16)) (16 * Z.of_nat j) ACC ltac:(lia) ltac:(lia)) as ACC'.
  rewrite P.Zg_adler32_loops.firstn_blk, P.Zg_adler32_loops.bZ_app, adl_raw_app'.
  eapply evt_cut; [eapply az_iblk16A; [exact BY | exact ACC1 | lia | lia | lia | exact MI] |].
  intros ms' (x7' & x8' & x9' & x10' & x12' & x13' & x14' & x18' & x19' & x20' & x21' & x22' & x23' & x24' & x27' & x28' & x29' & x30' & x31' & ->).
  unfold PA_AZ_IN16T. zs. destruct (Nat.eq_dec j 0) as [->|NZ].
  - br_false. unfold PA_AZ_NBODY. zs. rewrite P.Zg_adler32_loops.firstn_blk0. cbn [bZ map adl_raw].
    apply evt_done. do 19 eexists. zreg_eq.
  - br_true.
    with_regs ltac:(fun y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 =>
      lazymatch y17 with Z_to_bv _ ?A => lazymatch y15 with Z_to_bv _ ?Bv =>
        eapply evt_mono; [eapply evt_eq; [| eapply (IH d) with (ofs := ofs + 16) (a := A) (b := Bv);
                          [exact BY' | exact ACC' | lia | lia | lia | lia | exact MI]]; zreg_eq |] end end).
    intros ms' (x7'' & x8'' & x9'' & x10'' & x12'' & x13'' & x14'' & x18'' & x19'' & x20'' & x21'' & x22'' & x23'' & x24'' & x27'' & x28'' & x29'' & x30'' & x31'' & ->).
    do 19 eexists. zreg_eq.
Qed.

Lemma az_blk16A : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (x1 sp' gp tp x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ofs a b n : Z),
  bytes_at bsegs m (p + ofs) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  acc bsegs m (p + ofs) 16 ->
  0 <= p + ofs -> p + ofs + 16 < 2^47 -> 16 <= n < 2^32 -> mem_inv bsegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt bsegs (fun ms' => exists x1' x6' x8' x9' x10' x12' x13' x16' x18' x19' x20' x21' x22' x28' x29' x30' x31',
      ms' = MS (mkR x1' sp' gp tp (wz SHB) x6' (wz p) x8' x9' x10' (wz (p + ofs)) x12' x13' (wz (ofs + 16))
                   (wz (snd ab)) x16' (wz (fst ab)) x18' x19' x20' x21' x22' (wz p) (wz (-17)) (wz (SHB + (p + ofs) / 8 + 2))
                   (wz (n - 16)) (wz 15) x28' x29' x30' x31')
               F (wz PA_AZ_DO16T) fc None m (seg_rom bsegs))
    (MS (mkR x1 sp' gp tp (wz SHB) x6 (wz p) x8 x9 x10 x11 x12 x13 (wz ofs) (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23
             (wz (-17)) (wz (SHB + (p + ofs) / 8)) (wz n) (wz 15) x28 x29 x30 x31)
        F (wz PA_AZ_DO16) fc None m (seg_rom bsegs)).
Proof.
  intros until n; intros BY ACC Hp Hl Hn MI. cbv zeta. unfold PA_AZ_DO16, PA_AZ_DO16T, SHB in *.

  zs. zs. gE. do 14 (zs; gN). gN. zs.

  az_sh0 ACC (p + ofs) RS0 OK0 BB0.
  zs. clear RS0. rewrite (sxb_small _) by lia. join 12 0x95f1c; [zs; sh_cases OK0; clear OK0 BB0|clear OK0 BB0].

  az_grp BY ACC (p + ofs) 1 16 0x95f34. az_grp BY ACC (p + ofs) 2 6 0x95f4c. az_grp BY ACC (p + ofs) 3 6 0x95f64.
  az_grp BY ACC (p + ofs) 4 7 0x95f7c. az_grp BY ACC (p + ofs) 5 28 0x95f94. az_grp BY ACC (p + ofs) 6 29 0x95fac.
  az_grp BY ACC (p + ofs) 7 30 0x95fc4. az_grp BY ACC (p + ofs) 8 31 0x95fdc. az_grp BY ACC (p + ofs) 9 8 0x95ff4.
  az_grp BY ACC (p + ofs) 10 9 0x9600c. az_grp BY ACC (p + ofs) 11 18 0x96024. az_grp BY ACC (p + ofs) 12 19 0x9603c.
  az_grp BY ACC (p + ofs) 13 20 0x96054. az_grp BY ACC (p + ofs) 14 21 0x9606c. az_grp BY ACC (p + ofs) 15 13 0x96084.

  az_rd BY (p + ofs) 15 RD15. zs. zs. zs. clear RD15 BY ACC. zs_to 0x96118. cbv beta.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. do 17 eexists. zreg_eq.
Qed.

Lemma az_do16A : forall (q : nat) (d : list byte)
    (x1 sp' gp tp x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ofs a b n : Z),
  bytes_at bsegs m (p + ofs) d -> acc bsegs m (p + ofs) (16 * Z.of_nat q) ->
  (1 <= q)%nat -> 16 * Z.of_nat q <= Z.of_nat (length d) -> 16 * Z.of_nat q <= n < 16 * Z.of_nat q + 16 -> n < 2^32 ->
  0 <= p + ofs -> p + ofs + Z.of_nat (length d) < 2^47 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x1' x6' x8' x9' x10' x11' x12' x13' x16' x18' x19' x20' x21' x22' x23' x28' x29' x30' x31',
      ms' = MS (mkR x1' sp' gp tp (wz SHB) x6' (wz p) x8' x9' x10' x11' x12' x13' (wz (ofs + 16 * Z.of_nat q))
                   (wz (snd (adl_raw (bZ (firstn (q * 16) d)) a b))) x16' (wz (fst (adl_raw (bZ (firstn (q * 16) d)) a b)))
                   x18' x19' x20' x21' x22' x23' (wz (-17)) (wz (SHB + (p + ofs) / 8 + 2 * Z.of_nat q))
                   (wz (n - 16 * Z.of_nat q)) (wz 15) x28' x29' x30' x31')
               F (wz PA_AZ_TAIL) fc None m (seg_rom bsegs))
    (MS (mkR x1 sp' gp tp (wz SHB) x6 (wz p) x8 x9 x10 x11 x12 x13 (wz ofs) (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23
             (wz (-17)) (wz (SHB + (p + ofs) / 8)) (wz n) (wz 15) x28 x29 x30 x31)
        F (wz PA_AZ_DO16) fc None m (seg_rom bsegs)).
Proof.
  induction q as [|q IH]; intros until n; intros BY ACC Hq Hlo Hn Hn32 Hp Hl MI; [lia|].
  rewrite Nat2Z.inj_succ in *.
  do 16 (let c := fresh "c" in destruct d as [|c d]; [cbn [length] in Hlo; lia|]).
  cbn [length] in Hlo, Hl. rewrite !Nat2Z.inj_succ in Hlo, Hl.
  assert (BY' : bytes_at bsegs m (p + (ofs + 16)) d).
  { lazymatch type of BY with bytes_at _ _ _ (?a0::?a1::?a2::?a3::?a4::?a5::?a6::?a7::?a8::?a9::?a10::?a11::?a12::?a13::?a14::?a15::d) =>
      change (bytes_at bsegs m (p + ofs) ([a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14;a15] ++ d)) in BY end.
    pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) BY)) as H. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in H.
    replace (p + ofs + 16) with (p + (ofs + 16)) in H by lia. exact H. }
  pose proof (acc_sub bsegs m (p + ofs) _ (p + ofs) 16 ACC ltac:(lia) ltac:(lia)) as ACC1.
  pose proof (acc_sub bsegs m (p + ofs) _ (p + (ofs + 16)) (16 * Z.of_nat q) ACC ltac:(lia) ltac:(lia)) as ACC'.
  rewrite P.Zg_adler32_loops.firstn_blk, P.Zg_adler32_loops.bZ_app, adl_raw_app'.
  eapply evt_cut; [eapply az_blk16A; [exact BY | exact ACC1 | lia | lia | lia | exact MI] |].
  intros ms' (x1' & x6' & x8' & x9' & x10' & x12' & x13' & x16' & x18' & x19' & x20' & x21' & x22' & x28' & x29' & x30' & x31' & ->).
  unfold PA_AZ_DO16T. zs. destruct (Nat.eq_dec q 0) as [->|NZ].
  - br_false. unfold PA_AZ_TAIL. zs. rewrite P.Zg_adler32_loops.firstn_blk0. cbn [bZ map adl_raw].
    apply evt_done. do 19 eexists. zreg_eq.
  - br_true.
    with_regs ltac:(fun y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 =>
      lazymatch y17 with Z_to_bv _ ?A => lazymatch y15 with Z_to_bv _ ?Bv =>
        eapply evt_mono; [eapply evt_eq; [| eapply (IH d) with (ofs := ofs + 16) (a := A) (b := Bv) (n := n - 16);
                          [exact BY' | exact ACC' | lia | lia | lia | lia | lia | lia | exact MI]]; zreg_eq |] end end).
    intros ms' (x1'' & x6'' & x8'' & x9'' & x10'' & x11'' & x12'' & x13'' & x16'' & x18'' & x19'' & x20'' & x21'' & x22'' & x23'' & x28'' & x29'' & x30'' & x31'' & ->).
    do 19 eexists. zreg_eq.
Qed.

Lemma az_epiA : forall (sp v lo : Z) (j : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem),
  rw_cells bsegs m (sp + -176) (CB 72 j :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bsegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  mem_inv bsegs m -> munch [(sp - 176, sp)] m0 m -> wmono bsegs m0 m ->
  evt bsegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v lo fc m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp x5 x6 x7 x8 x9 (wz v) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_EPI) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH MI MU WM. unfold PA_AZ_EPI, adler32_postAS, ad_saved in *.
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  do 13 zs. zs. release_frame FR ST sp. zs.
  apply evt_done. do 15 eexists. exists m.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

Lemma az_finA : forall (sp a b lo : Z) (j : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem),
  rw_cells bsegs m (sp + -176) (CB 72 j :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bsegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= a < 2^16 -> 0 <= b < 2^16 ->
  mem_inv bsegs m -> munch [(sp - 176, sp)] m0 m -> wmono bsegs m0 m ->
  evt bsegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z.lor (b * 2 ^ 16) a) lo fc m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_FIN) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH Ha Hb MI MU WM. unfold PA_AZ_FIN.
  do 2 zs. rewrite P.Zg_adler32_loops.shl16_small by lia.
  eapply az_epiA; eassumption.
Qed.

Ltac az_magicA MI :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    let bs := eval vm_compute in (option.default [] (image_bytes bsegs 0x10310 8)) in
    let RO := fresh "ROM" in
    assert (RO : ro_cells bsegs mm 0x10310 [CB (length bs) bs])
      by (apply ro_cells_image; [exact MI| vm_compute; reflexivity| lia| cbn; lia]);
    cbn [length] in RO end.

Definition az_frameM (j1 j2 : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  CB 32 j1 :: C8 (wz AZ_AUIPC) :: CB 32 j2 :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.
Definition az_frameT (j1 j2 : list byte) (n : Z) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  CB 32 j1 :: C8 (wz AZ_AUIPC) :: CB 24 j2 :: C8 (wz n) :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Lemma az_frameM_72 : forall (m : mem) A j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra,
  rw_cells bsegs m A (az_frameM j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells bsegs m A (CB 72 (j1 ++ cells_bytes [C8 (wz AZ_AUIPC)] ++ j2) :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Proof.
  intros. pose proof (rw_cells_merge bsegs m A [] [CB 32 j1; C8 (wz AZ_AUIPC); CB 32 j2] (ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) H) as M.
  cbn [app cells_size cells_bytes csize cbytes Nat.add] in M. rewrite app_nil_r in M. exact M.
Qed.
Lemma az_frameT_M : forall (m : mem) A j1 j2 n s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra,
  rw_cells bsegs m A (az_frameT j1 j2 n s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells bsegs m A (az_frameM j1 (j2 ++ cells_bytes [C8 (wz n)]) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Proof.
  intros. unfold az_frameT, az_frameM in *.
  pose proof (rw_cells_merge bsegs m A [CB 32 j1; C8 (wz AZ_AUIPC)] [CB 24 j2; C8 (wz n)] (ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) H) as M.
  cbn [app cells_size cells_bytes csize cbytes Nat.add] in M |- *. exact M.
Qed.

Lemma az_modA : forall (sp a b lo : Z) (j1 j2 : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem),
  rw_cells bsegs m (sp + -176) (az_frameM j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bsegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= a < RLIM -> 0 <= b < RLIM ->
  mem_inv bsegs m -> munch [(sp - 176, sp)] m0 m -> wmono bsegs m0 m ->
  evt bsegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z.lor ((b mod ABASE) * 2 ^ 16) (a mod ABASE)) lo fc m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_MOD) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH Ha Hb MI MU WM.
  unfold PA_AZ_MOD, RLIM, az_frameM, ad_saved, AZ_AUIPC in *. az_magicA MI.
  assert (EU : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (RQ_bound a Ha) as Qa. pose proof (RQ_bound b Hb) as Qb.
  pose proof (RH_bound a Ha) as Ha2. pose proof (RH_bound b Hb) as Hb2.
  pose proof (RT_bound a Ha) as Ta. pose proof (RT_bound b Hb) as Tb.
  unfold RT, RH, RD, RQ, AMAGIC_IMAGE in Qa, Qb, Ha2, Hb2, Ta, Tb.
  change (983265 * 4294967296 + 221234637) with 4223091239536077 in *.
  zs. zs. do 16 zs. rewrite !Z.add_opp_r. fold (P.Zg_adler32_loops.azq a) (P.Zg_adler32_loops.azq b).
  rewrite ?P.Zg_adler32_loops.az_red1, ?P.Zg_adler32_loops.az_red2 by (unfold RLIM; lia).
  pose proof (Z.mod_pos_bound a ABASE ltac:(unfold ABASE; lia)) as Ma. pose proof (Z.mod_pos_bound b ABASE ltac:(unfold ABASE; lia)) as Mb.
  unfold ABASE in Ma, Mb.
  eapply (az_finA sp); first [apply (az_frameM_72 m); exact FR | exact ST | exact MI | exact MU | exact WM | unfold ABASE; lia].
Qed.

Lemma az_bytesA : forall (d : list byte) (x1 sp' gp tp x8 x9 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b : Z),
  bytes_at bsegs m p d -> acc bsegs m p (Z.of_nat (length d)) -> d <> [] -> 0 <= p -> p + Z.of_nat (length d) < 2^47 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x12' x13',
      ms' = MS (mkR x1 sp' gp tp (wz SHB) (wz 0) (wz (p + Z.of_nat (length d))) x8 x9 (wz (-1)) (wz (p + Z.of_nat (length d))) x12' x13' x14
                   (wz (snd (adl_raw (bZ d) a b))) x16 (wz (fst (adl_raw (bZ d) a b)))
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PA_AZ_MOD) fc None m (seg_rom bsegs))
    (MS (mkR x1 sp' gp tp (wz SHB) (wz (Z.of_nat (length d))) (wz p) x8 x9 (wz (-1)) (wz p) x12 x13 x14 (wz b) x16 (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_BYTES) fc None m (seg_rom bsegs)).
Proof.
  induction d as [|c d IH]; intros until b; intros BY ACC NE Hp Hl MI; [congruence|].
  cbn [length] in Hl, ACC, BY |- *. rewrite Nat2Z.inj_succ in *. unfold SHB in *.
  pose proof (bv_unsigned_in_range 8 c) as RC. change (bv_modulus 8) with 256 in RC.
  assert (BY' : bytes_at bsegs m (p + 1) d).
  { change (c :: d) with ([c] ++ d) in BY. apply bytes_at_app in BY. exact (proj2 BY). }
  pose proof (acc_sub bsegs m p _ (p + 1) (Z.of_nat (length d)) ACC ltac:(lia) ltac:(lia)) as ACC'.
  unfold PA_AZ_BYTES. gE. az_sh1 ACC p RS OK BB.
  zs. zs. zs. clear RS. rewrite (sxb_small _) by lia. join 13 0x96298; [zs; sh_cases OK; clear OK BB | clear OK BB ACC].
  az_rd BY p 0 Rd. zs. clear Rd BY. do 5 zs.
  try replace (wz (a + bv_unsigned c + b)) with (wz (b + (a + bv_unsigned c))) by (f_equal; lia).
  rewrite P.Zg_adler32_loops.bZ_cons, adl_raw_cons.
  destruct d as [|c2 d2].
  -
    cbn [length] in *. replace (Z.succ (Z.of_nat 0)) with 1 in * by reflexivity. zs. br_false. unfold PA_AZ_MOD. zs.
    apply evt_done. do 2 eexists. cbn [bZ map adl_raw fst snd]. zreg_eq.
  - pose proof (Nat2Z.is_nonneg (length d2)) as L2. cbn [length] in *. rewrite !Nat2Z.inj_succ in *.
    zs. br_true.
    eapply evt_mono; [eapply evt_eq; [| eapply (IH x1 sp' gp tp) with (p := p + 1) (a := a + bv_unsigned c) (b := b + (a + bv_unsigned c)); [exact BY' | exact ACC' | discriminate | lia | lia | exact MI]]; zreg_eq |].
    intros ms' (x12' & x13' & ->). do 2 eexists. zreg_eq.
Qed.

Lemma az_tail1A : forall (d : list byte) (sp a b p lo : Z) (j1 j2 : list byte)
    (x1 gp tp x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem),
  rw_cells bsegs m (sp + -176) (az_frameM j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bsegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  bytes_at bsegs m p d -> acc bsegs m p (Z.of_nat (length d)) -> d <> [] -> Z.of_nat (length d) <= 15 -> 0 <= p -> p + Z.of_nat (length d) < 2^47 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv bsegs m -> munch [(sp - 176, sp)] m0 m -> wmono bsegs m0 m ->
  evt bsegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo fc m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp (wz SHB) (wz (Z.of_nat (length d))) (wz p) x8 x9 x10 x11 x12 x13 x14 (wz b) x16 (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_BYTES0) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH BY ACC NE LE Hp Hl Ha Hb MI MU WM.
  destruct (P.Zg_adler32_loops.adl_bnd d a b (2^32) (2^39) 15 ltac:(lia) ltac:(lia) LE) as [B1 B2].
  unfold PA_AZ_BYTES0. zs. zs.
  eapply evt_cut.
  { eapply evt_eq; [| eapply (az_bytesA d); [exact BY | exact ACC | exact NE | lia | lia | exact MI]]. zreg_eq. }
  intros ms' (x12' & x13' & ->).
  eapply az_modA; first [exact FR | exact ST | exact MI | exact MU | exact WM | unfold RLIM; lia].
Qed.

Lemma az_tailA : forall (d : list byte) (sp a b p k n lo : Z) (j1 j2 : list byte)
    (x1 gp tp x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem),
  rw_cells bsegs m (sp + -176) (az_frameT j1 j2 n s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bsegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  bytes_at bsegs m (p + k) d -> acc bsegs m (p + k) (Z.of_nat (length d)) -> Z.of_nat (length d) <= 15 ->
  n = k + Z.of_nat (length d) -> 0 <= k -> 0 <= n < 2^32 -> 0 <= p -> p + n < 2^47 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv bsegs m -> munch [(sp - 176, sp)] m0 m -> wmono bsegs m0 m ->
  evt bsegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo fc m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp (wz SHB) x6 (wz p) x8 x9 x10 x11 x12 x13 (wz k) (wz b) x16 (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 (wz (n - k)) x27 x28 x29 x30 x31)
        F (wz PA_AZ_TAIL) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH BY ACC LE Hn Hk Hn32 Hp Hl Ha Hb MI MU WM.
  unfold PA_AZ_TAIL. unfold az_frameT, ad_saved in FR.
  assert (EU : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  zs. destruct d as [|c d].
  - cbn [length Z.of_nat] in Hn. zs. br_false. cbn [bZ map adl_raw fst snd].
    eapply az_modA; first [apply (az_frameT_M m); exact FR | exact ST | exact MI | exact MU | exact WM | unfold RLIM; lia].
  - pose proof (Nat2Z.is_nonneg (length d)) as L2. cbn [length] in Hn, LE. rewrite ?Nat2Z.inj_succ in Hn, LE.
    zs. br_true. unfold PA_AZ_TAIL1. zs. zs.
    eapply evt_eq; [| eapply (az_tail1A (c :: d)) with (p := p + k);
      first [apply (az_frameT_M m); exact FR | exact ST | exact BY | exact ACC | discriminate | exact MI | exact MU | exact WM | cbn [length]; lia ] ].
    zreg_eq.
Qed.
