(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessDefsP HarnessWalkS HarnessVlaK HarnessCase3W.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** gzprintf on the patched image, its return address from the scalar calls (the join, 0x874a8), the formats in
    rodata. *)
Definition HW_GZPRINTF : Z := 0x9a65c.
Definition C11_RA : Z := 0x874a8.
Definition FMT_D_A : Z := 0x21060.
Definition FMT_F_A : Z := 0x21064.
Definition FMT_C_A : Z := 0x21068.
Definition FMT_S_A : Z := 0x2106c.
(** 1.0 as a double. *)
Definition D_ONE : Z := 4607182418800017408.

(** The selector's arithmetic (`li a1,205; mul a1,a0,a1; srl a1,a1,10; sll a2,a1,2; subw a0,a0,a1; subw a0,a0,a2;
    zext.b a0,a0`): the byte mod 5. *)
Definition c11_sel_expr (e : Z) : Z :=
  Z.land ((bv_swrap 32 ((bv_swrap 32 (e - (e * 205) ≫ 10)) mod 18446744073709551616
                         - (((e * 205) ≫ 10) ≪ 2) mod 18446744073709551616))
            mod 18446744073709551616) 255.

Lemma c11_sel_all : forallb (fun n => Z.eqb (c11_sel_expr (Z.of_nat n)) (Z.of_nat n mod 5)) (seq 0 256) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma c11_sel_eq : forall e, 0 <= e < 256 -> c11_sel_expr e = e mod 5.
Proof.
  intros e He. pose proof (proj1 (forallb_forall _ _) c11_sel_all) as H.
  specialize (H (Z.to_nat e) ltac:(apply in_seq; lia)). cbv beta in H. rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. exact H.
Qed.

(** The state at 0x86994, after the selector: a0 the selector mod 5, a1 = 1, a3 the shadow base, s3 the input left,
    s8 its address; the handle is in the frame. *)
Definition c11_sel_st (sp1 usp f k dp rlen e : Z)
    (ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state :=
  MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (e mod 5)) (wz 1) a2 (wz 2147450880) a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 s6 (wz JT_P) (wz (dp + 2)) (wz dp) s10 s11
          t3 t4 t5 t6) (bvmap_set 15 (wz D_ONE) F) (wz 0x86994) fc None m (seg_rom bsegs).

(** No byte left: 11/1's default, gzprintf(file, "%f", 1.0) (the double from rodata, `fmv.x.d a2,fa5`; the format's
    address formats + 4 with its UBSan check; the handle from the frame). *)
Lemma c11_dec_0 : forall (sp1 usp f dp k b : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs (eq (entry_st (wz C11_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz FMT_F_A) (wz D_ONE)
                   (wz 2147450880) a4 a5 a6 a7 (wz 0) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen [b])) s6v (wz JT_P)
                   (wz (dp + 1)) (wz dp) s10v s11v t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc HW_GZPRINTF m))
    (byte_case_st 0x86944 sp1 usp f dp k b [] ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF MI S0 SPH. unfold hframe in HF.
  unfold byte_case_st, case_st, entry_st, C11_RA, HW_GZPRINTF, FMT_F_A.
  change (zlen (@nil Z)) with 0.
  zstep. zstep. zstep. if_true. zs1. zs1. zs1. zstep. if_false. zstep. zstep. lstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** The selector byte [e] at [dp + 1]: the UBSan pointer check on [dp + 1] (walked, not taken), its inline shadow
    check (as case 1's), then [e mod 5] in a0, a1 := 1. *)
Lemma c11_dec_e : forall (lo usp sp1 f dp k b e : Z) (d1 : list Z) (bsh : byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= e < 256 -> 0 < dp -> dp + zlen (b :: e :: d1) <= lo -> 0x7fff7f800000 <= lo -> lo < 2 ^ 47 ->
  bytes_at bsegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at bsegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists a2' : word,
      ms = c11_sel_st sp1 usp f k dp (zlen d1) e ra gp tp t0 t1 t2 a2' a4 a5 a6 a7 (wz (zlen (b :: e :: d1)))
             s6v s10v s11v t3 t4 t5 t6 F fc m)
    (byte_case_st 0x86944 sp1 usp f dp k b (e :: d1) ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc
       m).
Proof.
  intros until m. intros RE DP DLO LOS LOH BY SHB0 SHOK MI.
  unfold byte_case_st, case_st, c11_sel_st.
  assert (ZL : zlen (b :: e :: d1) = zlen d1 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (e :: d1) = zlen d1 + 1) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells bsegs m ((dp + 1) / 8 + 2147450880) [C1 bsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]).
  assert (DR : ro_cells bsegs m (dp + 1) [C1 (Z_to_bv 8 e)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]).
  assert (EB : bv_unsigned (Z_to_bv 8 e) = e) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8.
  pose proof (c11_sel_eq e RE) as SE. unfold c11_sel_expr in SE.
  rewrite ZL1.
  zstep. zstep. zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  (* `li a0,-1; beq s8,a0,877f8`: dp + 1 is not 2^64 - 1 *)
  zstep. zstep.
  let K2 := fresh "K" in if_cases K2; [exfalso; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; lia | clear K2].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; rewrite ?EB; do 10 zs1.
  all: rewrite ?EB, ?land_w64, SE.
  all: replace (zlen (b :: e :: d1) + -2) with (zlen d1) by lia.
  all: apply evt_done; eexists; reflexivity.
Qed.

(** 11/2 from 0x86994: gzprintf(file, "%c", the next byte (its inline shadow check), or 1 with none left); the
    format's address formats + 8 with its UBSan check. *)
Lemma c11_w2 : forall (lo usp sp1 f dp k e : Z) (d1 : list Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  e mod 5 = 2 -> hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  0 < dp -> dp + 2 + zlen d1 <= lo -> 0x7fff7f800000 <= lo -> lo < 2 ^ 47 -> Forall (fun c => 0 <= c < 256) d1 ->
  (0 < zlen d1 -> exists bsh, bytes_at bsegs m (dp + 2) [Z_to_bv 8 (nth 0 d1 0)]
                              /\ bytes_at bsegs m (shad (dp + 2)) [bsh] /\ sh_ok bsh (dp + 2)) ->
  evt bsegs (eq (entry_st (wz C11_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz FMT_C_A)
                   (wz (if 1 <=? zlen d1 then nth 0 d1 0 else 1)) (wz 2147450880) a4 a5 a6 a7
                   (wz (zlen d1)) (wz (f ≫ 3 + 2147450880)) (wz k) s5 s6 (wz JT_P) (wz (dp + 2)) (wz dp) s10 s11
                   t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc HW_GZPRINTF m))
    (c11_sel_st sp1 usp f k dp (zlen d1) e ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HM HF MI S0 SPH DP DLO LOS LOH DR1 BYS.
  unfold hframe in HF. unfold c11_sel_st, entry_st, C11_RA, HW_GZPRINTF, FMT_C_A.
  rewrite HM.
  zstep. if_true. zs1. zstep. if_true.
  destruct d1 as [|x d2].
  - change (zlen (@nil Z)) with 0. zstep. if_true. zs1. zs1. zs1. zs1. zstep. if_false. lstep. zstep.
    apply evt_done. reflexivity.
  - assert (ZL : zlen (x :: d2) = zlen d2 + 1) by (unfold zlen; cbn [length]; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    destruct (BYS ltac:(lia)) as (bsh & BY & SHB0 & SHOK). cbn [nth] in BY.
    pose proof (Forall_inv DR1) as XR. cbv beta in XR.
    assert (E3 : (dp + 2) ≫ 3 = (dp + 2) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    unfold shad, SHB in SHB0.
    assert (SR : ro_cells bsegs m ((dp + 2) / 8 + 2147450880) [C1 bsh])
      by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]).
    assert (DR : ro_cells bsegs m (dp + 2) [C1 (Z_to_bv 8 x)])
      by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]).
    assert (EB : bv_unsigned (Z_to_bv 8 x) = x) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
    assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
    assert (EL : Z.land (dp + 2) 7 = (dp + 2) mod 8)
      by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z.mod_pos_bound (dp + 2) 8 ltac:(lia)) as RB8.
    replace (1 <=? zlen (x :: d2)) with true by (symmetry; apply Z.leb_le; lia). cbn [nth].
    rewrite ZL.
    zstep.
    let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
    zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
    destruct SHOK as [H0 | (H1 & H2)];
      [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
    all: zstep; rewrite ?EB; zstep; zs1; zs1; zs1; zstep; if_false; lstep; zstep.
    all: rewrite ?EB; apply evt_done; reflexivity.
Qed.

(** 11/0's patched load (`lbu` four bytes; `sllw 8 / 16 / 24`; `or`): the word in a2, and its low 32 bits, the
    little-endian int. Its 64-bit wraps are in the form the REAL build's stepper writes (GzB/I_alloca in the cone:
    [Z.land _ (2 ^ 64 - 1)]); a probe without that import writes [mod 2 ^ 64] (equal values, [land_w64]). *)
Definition le32w (x0 x1 x2 x3 : Z) : Z :=
  Z.lor (Z.lor (Z.land (bv_swrap 32 (x3 ≪ 24)) 18446744073709551615)
               (Z.land (bv_swrap 32 (x2 ≪ 16)) 18446744073709551615))
        (Z.lor (Z.land (bv_swrap 32 (x1 ≪ 8)) 18446744073709551615) x0).

Ltac pow_lits :=
  repeat match goal with |- context [2 ^ ?k] => is_Zlit k; let v := eval vm_compute in (2 ^ k) in change (2 ^ k) with v end.

Lemma land_mul_pow2_smallA : forall x b k, 0 <= k -> 0 <= b < 2 ^ k -> Z.land (x * 2 ^ k) b = 0.
Proof.
  intros x b k Hk Hb. rewrite <- Z.shiftl_mul_pow2 by lia.
  apply Z.bits_inj_0. intros n. rewrite Z.land_spec.
  destruct (Z.lt_ge_cases n 0) as [Hn|Hn]; [rewrite Z.testbit_neg_r by lia; reflexivity|].
  destruct (Z.lt_ge_cases n k) as [H|H].
  - rewrite Z.shiftl_spec_low by lia. reflexivity.
  - destruct (Z.eq_dec b 0) as [->|Hb0]; [rewrite Z.testbit_0_l; apply andb_false_r|].
    assert (L : Z.log2 b < k) by (apply (proj1 (Z.log2_lt_pow2 b k ltac:(lia))); lia).
    rewrite (Z.bits_above_log2 b n) by lia. apply andb_false_r.
Qed.

Lemma lor_mul_addA : forall x b k, 0 <= k -> 0 <= b < 2 ^ k -> Z.lor (x * 2 ^ k) b = x * 2 ^ k + b.
Proof.
  intros x b k Hk Hb. pose proof (land_mul_pow2_smallA x b k Hk Hb) as L.
  rewrite (Z.add_nocarry_lxor _ _ L). symmetry. apply Z.lxor_lor. exact L.
Qed.

Lemma mod32_wzA : forall z, bv_unsigned (Z_to_bv 64 z) mod 2 ^ 32 = z mod 2 ^ 32.
Proof.
  intros z. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 64) with 64.
  rewrite (Z.mod_eq z (2 ^ 64)) by lia. replace (2 ^ 64) with (2 ^ 32 * 2 ^ 32) by reflexivity.
  replace (z - 2 ^ 32 * 2 ^ 32 * (z / (2 ^ 32 * 2 ^ 32))) with (z + (- (2 ^ 32 * (z / (2 ^ 32 * 2 ^ 32)))) * 2 ^ 32)
    by ring.
  apply Z.mod_add. lia.
Qed.

Lemma mod32_lorA : forall a b, Z.lor a b mod 2 ^ 32 = Z.lor (a mod 2 ^ 32) (b mod 2 ^ 32).
Proof. intros a b. rewrite <- !Z.land_ones by lia. apply Z.land_lor_distr_l. Qed.

Lemma mod32_swrapA : forall z, bv_swrap 32 z mod 2 ^ 32 = z mod 2 ^ 32.
Proof.
  intros z. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with 2147483648.
  change (bv_modulus 32) with 4294967296. change (2 ^ 32) with 4294967296.
  rewrite Zminus_mod. rewrite Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.

Lemma mod32_land64 : forall z, Z.land z 18446744073709551615 mod 2 ^ 32 = z mod 2 ^ 32.
Proof.
  intros z. rewrite land_w64. replace (2 ^ 64) with (2 ^ 32 * 2 ^ 32) by reflexivity.
  rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

(** The probe's form of the 64-bit wraps, [mod 2 ^ 64] (a helper of this file); kept so [le32w_mod] serves both. *)
Lemma mod32_mod64 : forall z, z mod 18446744073709551616 mod 2 ^ 32 = z mod 2 ^ 32.
Proof.
  intros z. replace 18446744073709551616 with (2 ^ 32 * 2 ^ 32) by reflexivity.
  rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma le32w_mod : forall x0 x1 x2 x3, 0 <= x0 < 256 -> 0 <= x1 < 256 -> 0 <= x2 < 256 -> 0 <= x3 < 256 ->
  bv_unsigned (Z_to_bv 64 (le32w x0 x1 x2 x3)) mod 2 ^ 32 = x0 + 256 * x1 + 65536 * x2 + 16777216 * x3.
Proof.
  intros x0 x1 x2 x3 H0 H1 H2 H3. unfold le32w.
  repeat first [rewrite mod32_wzA | rewrite mod32_lorA | rewrite mod32_land64 | rewrite mod32_mod64
                | rewrite mod32_swrapA].
  rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite (Z.mod_small (x3 * 2 ^ 24)), (Z.mod_small (x2 * 2 ^ 16)), (Z.mod_small (x1 * 2 ^ 8)), (Z.mod_small x0)
    by (pow_lits; lia).
  rewrite (lor_mul_addA x1 x0 8) by (pow_lits; lia).
  rewrite (lor_mul_addA x3 (x2 * 2 ^ 16) 24) by (pow_lits; lia).
  replace (x3 * 2 ^ 24 + x2 * 2 ^ 16) with ((x3 * 2 ^ 8 + x2) * 2 ^ 16) by (pow_lits; lia).
  rewrite (lor_mul_addA (x3 * 2 ^ 8 + x2) (x1 * 2 ^ 8 + x0) 16) by (pow_lits; lia).
  pow_lits. lia.
Qed.

(** 11/0 from 0x86994 with fewer than four bytes left: gzprintf(file, "%d", 1). *)
Lemma c11_w0_def : forall (usp sp1 f dp k e rlen : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  e mod 5 = 0 -> hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  0 <= rlen < 4 ->
  evt bsegs (eq (entry_st (wz C11_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz FMT_D_A) (wz 1)
                   (wz 2147450880) a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 s6 (wz JT_P)
                   (wz (dp + 2)) (wz dp) s10 s11 t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc HW_GZPRINTF m))
    (c11_sel_st sp1 usp f k dp rlen e ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HM HF MI S0 SPH HR.
  unfold hframe in HF. unfold c11_sel_st, entry_st, C11_RA, HW_GZPRINTF, FMT_D_A.
  rewrite HM.
  zstep. if_false. zstep. if_true. zs1. zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
  zs1. zs1. zs1. zstep. lstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** 11/0 from 0x86994 with four bytes [x0 .. x3] at [dp + 2]: their 4-byte inline shadow check (the first byte's and
    the last's shadow), the patched load (a3, the shadow base's register, takes the last byte), gzprintf(file, "%d",
    [le32w x0 x1 x2 x3]). *)
Lemma c11_w0_ld : forall (usp sp1 f dp k e rlen x0 x1 x2 x3 : Z) (b0 b3 : byte) (hd w8 : word)
    (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  e mod 5 = 0 -> hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  4 <= rlen < 2 ^ 31 -> 0 < dp -> dp + 6 <= 2 ^ 47 ->
  0 <= x0 < 256 -> 0 <= x1 < 256 -> 0 <= x2 < 256 -> 0 <= x3 < 256 ->
  bytes_at bsegs m (dp + 2) [Z_to_bv 8 x0; Z_to_bv 8 x1; Z_to_bv 8 x2; Z_to_bv 8 x3] ->
  bytes_at bsegs m (shad (dp + 2)) [b0] -> sh_ok b0 (dp + 2) ->
  bytes_at bsegs m (shad (dp + 5)) [b3] -> sh_ok b3 (dp + 5) ->
  evt bsegs (fun ms => exists a3' : word,
      ms = entry_st (wz C11_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz FMT_D_A)
             (wz (le32w x0 x1 x2 x3)) a3' a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 s6 (wz JT_P)
             (wz (dp + 2)) (wz dp) s10 s11 t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc
             HW_GZPRINTF m)
    (c11_sel_st sp1 usp f k dp rlen e ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HM HF MI S0 SPH HR DP DPH X0 X1 X2 X3 BY SH0 SK0 SH3 SK3.
  unfold hframe in HF. unfold c11_sel_st, entry_st, C11_RA, HW_GZPRINTF, FMT_D_A.
  rewrite HM.
  assert (E2 : (dp + 2) ≫ 3 = (dp + 2) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SH0, SH3.
  assert (SR0 : ro_cells bsegs m ((dp + 2) / 8 + 2147450880) [C1 b0])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SH0]).
  assert (SR3 : ro_cells bsegs m ((dp + 5) / 8 + 2147450880) [C1 b3])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SH3]).
  assert (DR : ro_cells bsegs m (dp + 2) [C1 (Z_to_bv 8 x0); C1 (Z_to_bv 8 x1); C1 (Z_to_bv 8 x2); C1 (Z_to_bv 8 x3)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]).
  assert (EB0 : bv_unsigned (Z_to_bv 8 x0) = x0) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (EB1 : bv_unsigned (Z_to_bv 8 x1) = x1) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (EB2 : bv_unsigned (Z_to_bv 8 x2) = x2) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (EB3 : bv_unsigned (Z_to_bv 8 x3) = x3) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB0 : bv_unsigned b0 < 8) by (destruct SK0 as [H|H]; lia).
  assert (BB3 : bv_unsigned b3 < 8) by (destruct SK3 as [H|H]; lia).
  assert (EL0 : Z.land (dp + 2) 7 = (dp + 2) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  assert (EL3 : Z.land (dp + 5) 7 = (dp + 5) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 2) 8 ltac:(lia)) as RB0.
  pose proof (Z.mod_pos_bound (dp + 5) 8 ltac:(lia)) as RB3.
  zstep. if_false. zstep. if_true. zs1. zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  zstep. rewrite E2. zstep. zstep. rewrite (sxb_small b0) by lia. zstep.
  destruct SK0 as [H0 | (H01 & H02)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL0; zstep; ifF_s; zstep].
  all: zs1; zstep.
  all: replace ((dp + 5) ≫ 3) with ((dp + 5) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  all: zstep; zstep; rewrite (sxb_small b3) by lia; zstep.
  all: destruct SK3 as [H3 | (H31 & H32)];
    [rewrite H3; if_false | ifT; zstep; rewrite EL3; zstep; ifT_s].
  all: zstep; zstep; zstep; zstep; do 6 zs1; zstep; zs1; zs1; zstep; lstep; zstep.
  all: rewrite ?EB0, ?EB1, ?EB2, ?EB3; apply evt_done; eexists; reflexivity.
Qed.

(** 11/1 from 0x86994 with fewer than four bytes left: gzprintf(file, "%f", 1.0) (fa5's default). *)
Lemma c11_w1_def : forall (usp sp1 f dp k e rlen : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  e mod 5 = 1 -> hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  0 <= rlen < 4 ->
  evt bsegs (eq (entry_st (wz C11_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz FMT_F_A) (wz D_ONE)
                   (wz 2147450880) a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 s6 (wz JT_P)
                   (wz (dp + 2)) (wz dp) s10 s11 t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc HW_GZPRINTF m))
    (c11_sel_st sp1 usp f k dp rlen e ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HM HF MI S0 SPH HR.
  unfold hframe in HF. unfold c11_sel_st, entry_st, C11_RA, HW_GZPRINTF, FMT_F_A.
  rewrite HM.
  zstep. if_false. zstep. if_false. zs1. zstep. if_false. zs1. zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
  zs1. zs1. zs1. zstep. if_false. zstep. zstep. lstep. zstep.
  apply evt_done. reflexivity.
Qed.

Definition le32d (x0 x1 x2 x3 : Z) : Z :=
  Z.lor (Z.lor (Z.land (x3 ≪ 24) 18446744073709551615) (Z.land (x2 ≪ 16) 18446744073709551615))
        (Z.lor (Z.land (x1 ≪ 8) 18446744073709551615) x0).

Definition c11_dbl (x0 x1 x2 x3 : Z) : word :=
  fcvt_d_s RNE (nan_box (bv_extract 0 32 (le_bytes_to_word (le4 (wz (le32d x0 x1 x2 x3)))))).

Lemma c11_w1_ld : forall (usp sp1 f dp k e rlen x0 x1 x2 x3 : Z) (b0 b3 : byte) (hd w8 : word)
    (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  e mod 5 = 1 -> hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> frm0 fc -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  4 <= rlen < 2 ^ 31 -> 0 < dp -> dp + 6 <= 2 ^ 47 ->
  0 <= x0 < 256 -> 0 <= x1 < 256 -> 0 <= x2 < 256 -> 0 <= x3 < 256 ->
  bytes_at bsegs m (dp + 2) [Z_to_bv 8 x0; Z_to_bv 8 x1; Z_to_bv 8 x2; Z_to_bv 8 x3] ->
  bytes_at bsegs m (shad (dp + 2)) [b0] -> sh_ok b0 (dp + 2) ->
  bytes_at bsegs m (shad (dp + 5)) [b3] -> sh_ok b3 (dp + 5) ->
  evt bsegs (fun ms => exists (m0 : mem) (fc' : bv 32) (a3' : word),
      ms = entry_st (wz C11_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz FMT_F_A) (c11_dbl x0 x1 x2 x3)
             a3' a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 s6 (wz JT_P) (wz (dp + 2)) (wz dp) s10 s11
             t3 t4 t5 t6 (bvmap_set 15 (c11_dbl x0 x1 x2 x3) F) fc' HW_GZPRINTF m0
      /\ frm0 fc' /\ munch [(sp1 + 88, sp1 + 92)] m m0 /\ wmono bsegs m m0 /\ mem_inv bsegs m0
      /\ rw_cells bsegs m0 sp1 [CB 8 j0; C8 w8; CB 8 j16; C8 (wz (f + 128)); C8 (wz sp1); C8 (wz f); C8 (wz f);
                                 C8 (wz (f + 64)); C8 (wz (f + 32)); C8 hd; C8 (wz 2147450880);
                                 C4 (wz (le32d x0 x1 x2 x3)); CB 28 (firstn 28 (skipn 4 j1)); C8 (wz f)])
    (c11_sel_st sp1 usp f k dp rlen e ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HM HF MI FRM S0 SPH HR DP DPH X0 X1 X2 X3 BY SH0 SK0 SH3 SK3.
  unfold hframe in HF. unfold c11_sel_st, entry_st, C11_RA, HW_GZPRINTF, FMT_F_A, c11_dbl.
  apply (rw_cells_split_CB bsegs _ _ [CB 8 j0; C8 w8; CB 8 j16; C8 (wz (f + 128)); C8 (wz sp1); C8 (wz f); C8 (wz f);
           C8 (wz (f + 64)); C8 (wz (f + 32)); C8 hd; C8 (wz 2147450880)] 32 _ _ [4; 28]%nat) in HF; [| reflexivity].
  cbn [mk_CB_cells app] in HF.
  rewrite HM.
  assert (E2 : (dp + 2) ≫ 3 = (dp + 2) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SH0, SH3.
  assert (SR0 : ro_cells bsegs m ((dp + 2) / 8 + 2147450880) [C1 b0])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SH0]).
  assert (SR3 : ro_cells bsegs m ((dp + 5) / 8 + 2147450880) [C1 b3])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SH3]).
  assert (DR : ro_cells bsegs m (dp + 2) [C1 (Z_to_bv 8 x0); C1 (Z_to_bv 8 x1); C1 (Z_to_bv 8 x2); C1 (Z_to_bv 8 x3)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]).
  assert (EB0 : bv_unsigned (Z_to_bv 8 x0) = x0) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (EB1 : bv_unsigned (Z_to_bv 8 x1) = x1) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (EB2 : bv_unsigned (Z_to_bv 8 x2) = x2) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (EB3 : bv_unsigned (Z_to_bv 8 x3) = x3) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB0 : bv_unsigned b0 < 8) by (destruct SK0 as [H|H]; lia).
  assert (BB3 : bv_unsigned b3 < 8) by (destruct SK3 as [H|H]; lia).
  assert (EL0 : Z.land (dp + 2) 7 = (dp + 2) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  assert (EL3 : Z.land (dp + 5) 7 = (dp + 5) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 2) 8 ltac:(lia)) as RB0.
  pose proof (Z.mod_pos_bound (dp + 5) 8 ltac:(lia)) as RB3.
  pose proof (munch_refl [(sp1 + 88, sp1 + 92)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. if_false. zstep. if_false. zs1. zstep. if_false. zs1. zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  zstep. rewrite E2. zstep. zstep. rewrite (sxb_small b0) by lia. zstep.
  destruct SK0 as [H0 | (H01 & H02)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL0; zstep; ifF_s; zstep].
  all: zs1; zstep.
  all: replace ((dp + 5) ≫ 3) with ((dp + 5) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  all: zstep; zstep; rewrite (sxb_small b3) by lia; zstep.
  all: destruct SK3 as [H3 | (H31 & H32)];
    [rewrite H3; if_false | ifT; zstep; rewrite EL3; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; zstep; do 6 zs1; lstep; lstep; zstep; zs1; zs1; zs1; zstep; if_false; zstep; zstep;
       lstep; zstep.
  all: rewrite ?EB0, ?EB1, ?EB2, ?EB3 in HF |- *; apply evt_done.
  all: do 3 eexists; split; [reflexivity |].
  all: split; [assumption |]. all: split; [exact MU |]. all: split; [exact WM |]. all: split; [exact MI | exact HF].
Qed.

Lemma c11_frame_cells : forall (m : mem) (sp1 f : Z) (hd w8 w : word) (j0 j16 j1b : list byte),
  rw_cells bsegs m sp1 [CB 8 j0; C8 w8; CB 8 j16; C8 (wz (f + 128)); C8 (wz sp1); C8 (wz f); C8 (wz f);
                        C8 (wz (f + 64)); C8 (wz (f + 32)); C8 hd; C8 (wz 2147450880); C4 w; CB 28 j1b; C8 (wz f)] ->
  hframe m sp1 f hd w8 j0 j16 (le4 w ++ j1b).
Proof.
  intros m sp1 f hd w8 w j0 j16 j1b H. unfold hframe. pose proof H as ((WF & BY) & WR).
  cbn [cells_wf cell_wf] in WF. destruct WF as (L0 & _ & L16 & _ & _ & _ & _ & _ & _ & _ & _ & _ & L1 & _).
  refine (conj (conj _ _) WR).
  - cbn [cells_wf cell_wf]. rewrite length_app, L1, length_le4. repeat split; try exact L0; try exact L16; try exact I.
  - cbn [cells_bytes cbytes] in BY |- *. rewrite <- !app_assoc. exact BY.
Qed.

(** After a scalar gzprintf (its result dropped): the return address is the join itself on the both image, so no
    instruction is stepped. *)
Lemma c11_ret : forall (sp1 usp f k dp' rlen : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs
    (eq (MS (mkR (wz C11_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 s6 (wz JT_P) (wz dp') s9 s10 s11
                 t3 t4 t5 t6) F (wz loopP_join) fc None m (seg_rom bsegs)))
    (MS (mkR (wz C11_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 s6 (wz JT_P) (wz dp') s9 s10 s11
             t3 t4 t5 t6) F (wz C11_RA) fc None m (seg_rom bsegs)).
Proof. intros until m. unfold C11_RA, loopP_join. apply evt_done. reflexivity. Qed.
