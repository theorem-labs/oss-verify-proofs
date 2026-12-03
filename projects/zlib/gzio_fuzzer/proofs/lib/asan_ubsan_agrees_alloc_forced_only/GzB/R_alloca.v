(* SPDX-License-Identifier: MIT *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s I_consts I_qck X_atexit F_memset R_setshadow.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

(* the state both walks return: the caller's registers, the frame and the shadow written, the stack below kept *)
Definition alloca_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (W : list (Z * Z)) (lo : Z) (m : mem) (Q : mem -> Prop) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp) /\ Q m'.

(* ---- __asan_allocas_unpoison ---- *)

Lemma aunpoison_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (T B lo : Z) (junk : list byte),
  a0 = Z_to_bv 64 T -> a1 = Z_to_bv 64 B ->
  kHighShadowEnd < T -> T <= B -> B <= kHighMemEnd ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp < 2^63 ->
  rw_cells bsegs m (shad T) [CB (Z.to_nat ((B - T) / 8)) junk] ->
  setshadow_cells m -> m2s_cells m -> mem_inv bsegs m ->
  evt bsegs (alloca_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               [(bv_unsigned sp - 32, bv_unsigned sp); (shad T, shad T + (B - T) / 8)] lo m
               (fun m' => rw_cells bsegs m' (shad T) [CB (Z.to_nat ((B - T) / 8)) (repeat (Z_to_bv 8 0) (Z.to_nat ((B - T) / 8)))]))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x42608) fc None m (seg_rom bsegs)).
Proof.
  intros until junk. intros -> -> TL TB BH ST LO LOLO SPH DST (GOT & RM) (M1 & M2 & M3) MI.
  unfold kHighShadowEnd, kHighMemEnd in *.
  unfold g_got_real_memset, g_real_memset, musl_memset_entry in GOT, RM.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  assert (ET : bv_unsigned (Z_to_bv 64 T) = T) by (apply unsigned_lit; lia).
  assert (EB : bv_unsigned (Z_to_bv 64 B) = B) by (apply unsigned_lit; lia).
  assert (ET1 : bv_unsigned (Z_to_bv 64 (T + -1)) = T + -1) by (apply unsigned_lit; lia).
  set (N := (B - T) / 8) in *.
  assert (HN : 0 <= N) by (unfold N; Z.div_mod_to_equations; lia).
  assert (NN : Z.of_nat (Z.to_nat N) = N) by (apply Z2Nat.id; lia).
  (* the shadow written lies above every static cell and below the stack *)
  assert (DSH : 0x1000000 <= shad T /\ shad T + N <= 17594333495295) by (unfold shad, SHB, N; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(usp - 32, usp); (shad T, shad T + N)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 32%nat ST.
  xsteps_to 0x42664%Z.
  pose proof m2s_3d1d8_spec as M2SS. unfold m2s_stmt in M2SS.
  call M2SS; [reflexivity| unfold addr_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd; lia
             | split; [assumption| split; assumption]| assumption|].
  xsteps_to 0xc1f0c%Z.
  release_frame FR ST usp.
  assert (EN : (B - T) ≫ 3 = N) by (unfold N; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite ?EN.
  call memset_callZ; [exact DST| assumption| unfold shad, SHB; lia| unfold N; Z.div_mod_to_equations; lia
                                          | unfold shad, SHB, N; Z.div_mod_to_equations; lia| lia|].
  unfold alloca_post. sys_finish.
  all: try (rewrite EU; exact MU).
  all: try (rewrite EU; assumption).
Qed.

(* ---- __asan_alloca_poison ---- *)

(* a byte store of a register holding a literal-form word (li a5, -53; the partial granule's size): one byte *)
Lemma le1_lit8 : forall x, le1 (Z_to_bv 64 x) = [Z_to_bv 8 x].
Proof.
  intros x. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 8) with 256.
  Z.div_mod_to_equations. lia.
Qed.

Local Ltac mem_after_store ::= rewrite ?le1_lit8; mem_after_store_fast.

Lemma land_m32' : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551584 = 32 * (x / 32).
Proof.
  intros x Hx. change 18446744073709551584 with (Z.ldiff (Z.ones 64) (Z.ones 5)).
  rewrite Z.ldiff_land, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2^5) with 32. lia.
Qed.

Lemma lor3 : forall x, 0 <= x -> Z.lor x 3 = 4 * (x / 4) + 3.
Proof.
  intros x Hx.
  rewrite <- (Z.lor_ldiff_and x (Z.ones 2)) at 1. rewrite <- Z.lor_assoc.
  rewrite Z.land_ones by lia.
  assert (H4 : x mod 2^2 = 0 \/ x mod 2^2 = 1 \/ x mod 2^2 = 2 \/ x mod 2^2 = 3)
    by (pose proof (Z.mod_pos_bound x (2^2) ltac:(lia)); lia).
  replace (Z.lor (x mod 2 ^ 2) 3) with 3 by (destruct H4 as [H4|[H4|[H4|H4]]]; rewrite H4; reflexivity).
  rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2^2) with 4.
  assert (L0 : Z.land (x / 4 * 4) 3 = 0).
  { change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (2^2) with 4. apply Z.mod_mul. lia. }
  rewrite <- Z.lxor_lor by exact L0. rewrite <- Z.add_nocarry_lxor by exact L0. lia.
Qed.

Definition pbytes (e7 : Z) (n : nat) : list byte :=
  match n with
  | O => []
  | S n' => Z_to_bv 8 (if e7 =? 0 then 0xcb else e7) :: repeat (Z_to_bv 8 0xcb) n'
  end.

Lemma cells_bytes_C1s : forall bs, cells_bytes (map C1 bs) = bs.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity| f_equal; exact IH]. Qed.

Lemma cells_size_C1s : forall bs, cells_size (map C1 bs) = length bs.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity| f_equal; exact IH]. Qed.

Lemma cells_wf_C1s : forall bs, cells_wf (map C1 bs).
Proof. induction bs as [|b bs IH]; cbn; [exact I| split; [exact I| exact IH]]. Qed.

(* a byte-run cell as one C1 cell per byte (the store tactics write C1 cells), and back *)
Lemma rw_cells_CB_C1s : forall m A n bs, rw_cells bsegs m A [CB n bs] -> rw_cells bsegs m A (map C1 bs) /\ length bs = n.
Proof.
  intros m A n bs ((W & B) & WR). cbn [cells_wf cell_wf] in W. destruct W as [L _].
  split; [|exact L]. split; [split|].
  - apply cells_wf_C1s.
  - rewrite cells_bytes_C1s. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
  - rewrite cells_size_C1s, L. cbn [cells_size csize] in WR. rewrite Nat.add_0_r in WR. exact WR.
Qed.

Lemma rw_cells_C1s_CB : forall m A bs, rw_cells bsegs m A (map C1 bs) -> rw_cells bsegs m A [CB (length bs) bs].
Proof.
  intros m A bs ((W & B) & WR). split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. rewrite cells_bytes_C1s in B. exact B.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. rewrite cells_size_C1s in WR. exact WR.
Qed.

Lemma rw_cells_C1s_CB_eq : forall m A cs bs n, rw_cells bsegs m A cs -> cs = map C1 bs -> n = length bs ->
  rw_cells bsegs m A [CB n bs].
Proof. intros m A cs bs n H -> ->. exact (rw_cells_C1s_CB m A bs H). Qed.

Definition apois_cells (m : mem) : Prop :=
  ro_cells bsegs m 0xc8a68 [C8 (Z_to_bv 64 0xcf578)] /\ rw_cells bsegs m (0xcf578 + 85) [C1 (Z_to_bv 8 1)].

Lemma apoison_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (A S lo : Z) (jl jp jr : list byte),
  let E := A + S in let P := 8 * (E / 8) in let R := 32 * ((E + 31) / 32) in
  let n := Z.to_nat ((R - P) / 8) in
  a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 S ->
  A mod 32 = 0 -> kHighShadowEnd < A - 32 -> 0 <= S -> R + 32 <= kHighMemEnd ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp < 2^63 ->
  rw_cells bsegs m (shad (A - 32)) [CB 4 jl] -> rw_cells bsegs m (shad P) [CB n jp] -> rw_cells bsegs m (shad R) [CB 4 jr] ->
  setshadow_cells m -> m2s_cells m -> apois_cells m -> mem_inv bsegs m ->
  evt bsegs (alloca_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               [(bv_unsigned sp - 64, bv_unsigned sp); (shad (A - 32), shad (A - 32) + 4); (shad P, shad P + Z.of_nat n);
                (shad R, shad R + 4)] lo m
               (fun m' => rw_cells bsegs m' (shad (A - 32)) [CB 4 (repeat (Z_to_bv 8 0xca) 4)]
                  /\ rw_cells bsegs m' (shad P) [CB n (pbytes (E mod 8) n)]
                  /\ rw_cells bsegs m' (shad R) [CB 4 (repeat (Z_to_bv 8 0xcb) 4)]))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x424dc) fc None m (seg_rom bsegs)).
Proof.
  intros until jr. intros E P R n -> -> A32 AL S0 RH ST LO LOLO SPH LZ PZ RZ (GOT & RM) (M1 & M2 & M3) (FG & PP) MI.
  unfold kHighShadowEnd, kHighMemEnd in *.
  unfold g_got_real_memset, g_real_memset, musl_memset_entry in GOT, RM.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  assert (EA : bv_unsigned (Z_to_bv 64 A) = A) by (apply unsigned_lit; lia).
  assert (ES : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
  assert (HP : P <= E < P + 8) by (unfold P; Z.div_mod_to_equations; lia).
  assert (HR : E <= R < E + 32 /\ R mod 32 = 0) by (unfold R; Z.div_mod_to_equations; lia).
  assert (HPR : P <= R /\ (R - P) mod 8 = 0 /\ R - P <= 32) by (unfold P, R in *; Z.div_mod_to_equations; lia).
  assert (Nn : Z.of_nat n = (R - P) / 8) by (unfold n; apply Z2Nat.id; Z.div_mod_to_equations; lia).
  assert (DSH : 0x1000000 <= shad (A - 32) /\ shad (A - 32) + 4 = shad A /\ shad A <= shad P /\ shad P + Z.of_nat n = shad R
                /\ shad R + 4 <= 17594333495295)
    by (unfold shad, SHB; rewrite Nn; unfold P, R in *; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(usp - 64, usp); (shad (A - 32), shad (A - 32) + 4); (shad P, shad P + Z.of_nat n);
                          (shad R, shad R + 4)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (HE : E = A + S) by reflexivity. assert (HPd : P = 8 * (E / 8)) by reflexivity.
  assert (HRd : R = 32 * ((E + 31) / 32)) by reflexivity. assert (Hn : n = Z.to_nat ((R - P) / 8)) by reflexivity.
  clearbody n R P E.
  assert (ER : bv_unsigned (Z_to_bv 64 R) = R) by (apply unsigned_lit; lia).
  assert (EP : bv_unsigned (Z_to_bv 64 P) = P) by (apply unsigned_lit; lia).
  carve_frame 64%nat ST.
  xsteps_to 0xc1f0c%Z.
  (* REAL(memset)(shad(addr - 32), 0xca, 4) *)
  replace (SHB + (A + -32) ≫ 3) with (shad (A - 32)) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia).
  replace ((A + -8) ≫ 3 - (A + -32) ≫ 3 + 1) with 4
    by (rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
  call memset_callZ; [exact LZ| assumption| lia| lia| lia| lia|].
  rewrite (land_m32' (S + A + 31)), (land_m8' (S + A)) by lia.
  replace (32 * ((S + A + 31) / 32)) with R by (rewrite HRd, HE; f_equal; f_equal; lia).
  replace (8 * ((S + A) / 8)) with P by (rewrite HPd, HE; f_equal; f_equal; lia).
  replace (0xcf578 + 85) with 849357 in PP by reflexivity.
  destruct (Z.eq_dec R P) as [RP|RP].
  - assert (N0 : n = 0%nat) by (rewrite Hn, RP, Z.sub_diag; reflexivity).
    xsteps_to 0xc1f0c%Z.
    replace (SHB + R ≫ 3) with (shad R) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia).
    replace (Z.lor ((S + A + 31) ≫ 3) 3 - R ≫ 3 + 1) with 4
      by (rewrite lor3 by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
          rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; rewrite HRd, HE; Z.div_mod_to_equations; lia).
    release_frame FR ST usp.
    call memset_callZ; [exact RZ| assumption| lia| lia| lia| lia|].
    unfold alloca_post. sys_finish.
    all: try (rewrite EU; exact MU).
    all: try (rewrite EU; assumption).
    all: try (rewrite N0; cbn [pbytes]; apply rw_cells_CB0; lia).
  - xsteps_to 0x42570%Z.
    replace (SHB + (S + A) ≫ 3) with (shad P)
      by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; rewrite HPd, HE; Z.div_mod_to_equations; lia).
    replace (Z.land (S + A) 7) with (E mod 8)
      by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; rewrite HE, (Z.add_comm A S); reflexivity).
    assert (E7 : 0 <= E mod 8 < 8) by (apply Z.mod_pos_bound; lia).
    set (SPd := shad P) in *.
    assert (EU7 : bv_unsigned (Z_to_bv 64 (E mod 8)) = E mod 8) by (apply unsigned_lit; lia).
    assert (EURP : bv_unsigned (Z_to_bv 64 (R - P)) = R - P) by (apply unsigned_lit; lia).
    assert (HK : R - P = 8 \/ R - P = 16 \/ R - P = 24 \/ R - P = 32) by lia.
    destruct (Z.eq_dec (E mod 8) 0) as [Z0|Z0]; destruct HK as [HK|[HK|[HK|HK]]];
      (assert (Nk : n = Z.to_nat ((R - P) / 8)) by exact Hn; rewrite HK in Nk; vm_compute in Nk; clear Hn; subst n).
    all: destruct (rw_cells_CB_C1s _ _ _ _ PZ) as (PZ' & LJ); clear PZ.
    all: destruct jp as [|j0 [|j1 [|j2 [|j3 [|j4 jp]]]]]; cbn [length] in LJ; try lia; cbn [map] in PZ'.
    all: change (Z.of_nat 1) with 1 in *; change (Z.of_nat 2) with 2 in *; change (Z.of_nat 3) with 3 in *;
         change (Z.of_nat 4) with 4 in *.
    all: xsteps_to 0x425c0%Z.
    all: xsteps_to 0xc1f0c%Z.
    all: replace (SHB + R ≫ 3) with (shad R) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia).
    all: replace (Z.lor ((S + A + 31) ≫ 3) 3 - R ≫ 3 + 1) with 4
      by (rewrite lor3 by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
          rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; rewrite HRd, HE; Z.div_mod_to_equations; lia).
    all: release_frame FR ST usp.
    all: call memset_callZ; [exact RZ| assumption| lia| lia| lia| lia|].
    all: unfold alloca_post; sys_finish.
    all: try (rewrite EU; exact MU).
    all: try (rewrite EU; assumption).
    (* the partial granule's shadow: the loop's bytes are pbytes *)
    all: assert (E53 : Z_to_bv 8 (-53) = Z_to_bv 8 203) by (apply bv_eq; reflexivity).
    all: match goal with |- rw_cells _ ?mm ?AA [CB _ _] => match goal with H : rw_cells _ mm AA (C1 _ :: _) |- _ =>
           apply (rw_cells_C1s_CB_eq _ _ _ _ _ H); [|reflexivity] end end.
    all: cbn [pbytes repeat map]; destruct (Z.eqb_spec (E mod 8) 0) as [EZ|EZ]; try contradiction.
    all: rewrite ?E53; reflexivity.
Qed.
