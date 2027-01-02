(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/N_cmpw.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta dae3104431835287163d7ab55ef4f9f7 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

Definition mcl_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (l1 l2 : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
    /\ (a0 = wz 0 <-> l1 = l2).

Definition icells_cmp (m : mem) : Prop :=
  ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0x50)%Z) [C8 (wz (symaddr Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE))]
  /\ ro_cells asegs m (symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0xfe)%Z) [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]
  /\ ro_cells asegs m (symaddr Symbols.Asan.s__ZN14__interception11real_memcmpE) [C8 (wz (symaddr Symbols.Asan.s_memcmp)); C8 (wz (symaddr Symbols.Asan.s_bcmp))]
  /\ rw_cells asegs m g_asan_inited [C1 (Z_to_bv 8 1)].

Definition memcmp_like (entry depth : Z) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (p1 p2 : Z) (l1 l2 : list byte) (lo : Z),
  a0 = wz p1 -> a1 = wz p2 -> a2 = wz (Z.of_nat (length l1)) -> length l2 = length l1 -> (1 <= length l1)%nat ->
  bytes_at asegs m p1 l1 -> bytes_at asegs m p2 l2 ->
  0 < p1 -> p1 + Z.of_nat (length l1) < 2^47 -> 0 < p2 -> p2 + Z.of_nat (length l1) < 2^47 ->
  (p1 + Z.of_nat (length l1) <= lo \/ bv_unsigned sp <= p1) -> (p2 + Z.of_nat (length l1) <= lo \/ bv_unsigned sp <= p2) ->
  chk_ok m p1 (Z.of_nat (length l1)) -> chk_ok m p2 (Z.of_nat (length l1)) ->
  m2s_cells m -> icells_cmp m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - depth -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 -> mem_inv asegs m ->
  evt asegs (mcl_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc l1 l2 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz entry) fc None m (seg_rom asegs)).

Definition mm_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (l1 l2 : list byte) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom asegs)
    /\ ((l1 = l2 /\ a0 = wz 0) \/ (l1 <> l2 /\ bv_unsigned a0 <> 0)).

Lemma bytes_at_tailA : forall (m : mem) A (b : byte) (l : list byte), bytes_at asegs m A (b :: l) -> bytes_at asegs m (A + 1) l.
Proof. intros m A b l H. apply (proj1 (bytes_at_app asegs m A [b] l)) in H. exact (proj2 H). Qed.

Lemma mm_loop : forall (l1 l2 : list byte) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (L R : Z),
  bytes_at asegs m L l1 -> bytes_at asegs m R l2 -> length l1 = length l2 -> (1 <= length l1)%nat ->
  0 < L -> L + Z.of_nat (length l1) < 2^63 -> 0 < R -> R + Z.of_nat (length l2) < 2^63 -> mem_inv asegs m ->
  evt asegs (mm_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc l1 l2 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz L) (wz R) (wz (Z.of_nat (length l1))) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Asan.s_memcmp + 0x4)%Z)) fc None m (seg_rom asegs)).
Proof.
  induction l1 as [|b1 l1 IH]; intros l2; [intros; cbn in *; lia|].
  destruct l2 as [|b2 l2]; [intros; cbn in *; lia|].
  intros until R. intros B1 B2 LEN K1 L0 LN R0 RN MI. cbn [length] in *.
  pose proof (u8ro_read asegs m L (b1 :: l1) 0 b1 (wa (L + 0)) B1 eq_refl ltac:(lia) eq_refl) as RD1. replace (L + 0) with L in RD1 by lia.
  pose proof (u8ro_read asegs m R (b2 :: l2) 0 b2 (wa (R + 0)) B2 eq_refl ltac:(lia) eq_refl) as RD2. replace (R + 0) with R in RD2 by lia.
  pose proof (bv_unsigned_in_range 8 b1) as R1. pose proof (bv_unsigned_in_range 8 b2) as R2. change (bv_modulus 8) with 256 in R1, R2.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  do 3 zstep. if_cases K; zify_cond K.
  - do 2 zstep. apply evt_done. unfold mm_post. do 15 eexists.
    split; [reflexivity|].
    right. split; [intros E; inversion E; subst; apply K; reflexivity|].
    rewrite unsigned_lit_wrap. intros E. apply K.
    assert (D : - 256 < bv_unsigned b1 - bv_unsigned b2 < 256) by lia.
    destruct (Z.eq_dec (bv_unsigned b1) (bv_unsigned b2)) as [E'|NE]; [rewrite E'; reflexivity|]. exfalso.
    destruct (Z.ltb_spec (bv_unsigned b1) (bv_unsigned b2)).
    + replace (bv_unsigned b1 - bv_unsigned b2) with ((bv_unsigned b1 - bv_unsigned b2 + 2^64) + (-1) * 2^64) in E by lia.
      rewrite Z.mod_add, Z.mod_small in E by lia. lia.
    + rewrite Z.mod_small in E by lia. lia.
  - assert (EB : b1 = b2) by (apply bv_eq; lia). subst b2.
    do 4 zstep. if_cases K2; zify_cond K2.
    + destruct l1 as [|b1' l1']; [exfalso; cbn [length] in *; rewrite ?Z.mod_small in K2 by lia; lia|].
      replace (wz (Z.of_nat (S (length (b1' :: l1'))) + -1)) with (wz (Z.of_nat (length (b1' :: l1')))) by (f_equal; lia).
      eapply evt_mono.
      { eapply (IH l2 ra sp gp tp t0 t1 t2 s0 s1 _ _ a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (L + 1) (R + 1)).
        - eapply bytes_at_tailA; exact B1.
        - eapply bytes_at_tailA; exact B2.
        - lia. - cbn [length]; lia. - lia. - lia. - lia. - lia. - exact MI. }
      intros ms' PO. unfold mm_post in *.
      destruct PO as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & RES).
      do 15 eexists. split; [reflexivity|].
      destruct RES as [[E Z0]|[NE NZ]]; [left; split; [f_equal; exact E| exact Z0]| right; split; [intros E; inversion E; auto| exact NZ]].
    + assert (l1 = []) by (destruct l1; [reflexivity| exfalso; cbn [length] in *; rewrite ?Z.mod_small in K2 by lia; lia]). subst l1.
      assert (l2 = []) by (destruct l2; [reflexivity| cbn in LEN; lia]). subst l2.
      do 2 zstep. apply evt_done. unfold mm_post. do 15 eexists.
      split; [reflexivity|]. left. split; reflexivity.
Qed.

Lemma musl_memcmp_like : memcmp_like (symaddr Symbols.Asan.s_memcmp) 0.
Proof.
  unfold memcmp_like. intros until lo. intros -> -> -> LEN K1 B1 B2 P1 P1H P2 P2H SEP1 SEP2 _ _ _ _ ST LO LOLO SPH S16 MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. if_cases K; zify_cond K; [exfalso; rewrite ?Z.mod_small in K by lia; lia|].
  eapply evt_mono.
  { apply mm_loop; try eassumption; try lia. }
  intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & RES).
  unfold mcl_post. do 15 eexists. exists m. split; [reflexivity|].
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI|]. split; [exact ST|].
  destruct RES as [[E Z0]|[NE NZ]]; [split; [intros _; exact E| intros _; exact Z0]|].
  split; [intros E0; exfalso; apply NZ; rewrite E0; reflexivity| intros E; contradiction].
Qed.

Lemma mc_loop1 : forall (k : nat) (c e : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  e - c = Z.of_nat (S k) -> 0 <= c -> e < 2^64 ->
  (forall x, c <= x < e -> exists b, bytes_at asegs m x [b]) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a3' a4' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz e) (wz e) a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz (symaddr (Symbols.Asan.s__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m + 0x48c)%Z)) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz c) (wz e) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Asan.s__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m + 0x47c)%Z)) fc None m (seg_rom asegs)).
Proof.
  induction k as [|k IH]; intros c e ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    Hk Hc He HB MI.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 lstep. lstep. if_false.
    apply evt_done. do 2 eexists. replace e with (c + 1) by lia. reflexivity.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 lstep. lstep. if_true.
    apply (IH (c + 1) e); [lia| lia| lia| intros x Hx; apply HB; lia| assumption].
Qed.

Lemma mc_loop2 : forall (k : nat) (c e : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  e - c = Z.of_nat (S k) -> 0 <= c -> e < 2^64 ->
  (forall x, c <= x < e -> exists b, bytes_at asegs m x [b]) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a3' a4' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz e) (wz e) a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz (symaddr (Symbols.Asan.s__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m + 0x598)%Z)) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz c) (wz e) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Asan.s__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m + 0x588)%Z)) fc None m (seg_rom asegs)).
Proof.
  induction k as [|k IH]; intros c e ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    Hk Hc He HB MI.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 lstep. lstep. if_false.
    apply evt_done. do 2 eexists. replace e with (c + 1) by lia. reflexivity.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 lstep. lstep. if_true.
    apply (IH (c + 1) e); [lia| lia| lia| intros x Hx; apply HB; lia| assumption].
Qed.

Lemma chk_ok_munch : forall m m' p n lo hi, chk_ok m p n -> 0 <= p -> p + n <= 2^47 -> munch [(lo, hi)] m m' ->
  kHighShadowEnd + 8 <= lo -> chk_ok m' p n.
Proof.
  intros m m' p n lo hi H H0 H1 MU LOLO. apply (chk_ok_agree m m' p n H H0 H1).
  apply (agree_of_munch _ _ _ _ MU). intros y Hy. cbn [outside]. unfold kHighShadowEnd in LOLO. split; [lia| exact I].
Qed.
Lemma m2s_munch : forall m m' lo hi, m2s_cells m -> munch [(lo, hi)] m m' -> wmono asegs m m' -> kHighShadowEnd + 8 <= lo -> m2s_cells m'.
Proof.
  intros m m' lo hi (M1 & M2 & M3) MU WM LOLO. unfold kHighShadowEnd in LOLO.
  split; [| split];
    [ apply (rw_cells_agree asegs m m' _ _ M1); [| exact WM] | apply (rw_cells_agree asegs m m' _ _ M2); [| exact WM]
    | apply (rw_cells_agree asegs m m' _ _ M3); [| exact WM] ];
    apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia.
Qed.
Lemma icells_cmp_munch : forall m m' lo hi, icells_cmp m -> munch [(lo, hi)] m m' -> wmono asegs m m' -> kHighShadowEnd + 8 <= lo -> icells_cmp m'.
Proof.
  intros m m' lo hi (M1 & M2 & M3 & M4) MU WM LOLO. unfold kHighShadowEnd in LOLO. unfold g_asan_inited in *.
  split; [| split; [| split]];
    [ apply (ro_cells_agree asegs m m' _ _ M1) | apply (ro_cells_agree asegs m m' _ _ M2)
    | apply (ro_cells_agree asegs m m' _ _ M3) | apply (rw_cells_agree asegs m m' _ _ M4); [| exact WM] ];
    apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia.
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

Notation MC_FRAME := 2192%Z (only parsing).

Definition mc_mid (pc : Z) (sp n p1 p2 : Z) (gp tp c3 c5 : word) (F : bvmap 5 word) (fc : bv 32) (lo : Z) (m : mem) (s9fix : option Z)
    : machine_state -> Prop :=
  fun ms' => exists (m' : mem) (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' : word),
    ms' = MS (mkR ra' (wz (sp + -2192)) gp tp t0' t1' t2' (wz sp) (wz n) a0' a1' a2' a3' a4' a5' a6' a7'
                  (wz p2) c3 (wz p1) c5 s6' s7' s8' s9' s10' s11' t3' t4' t5' t6')
             F (wz pc) fc None m' (seg_rom asegs)
    /\ munch [(sp - 2272, sp - 2192)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp + -2192)
    /\ match s9fix with Some v => s9' = wz v | None => True end.

Lemma mc_rip1 : forall (sp n p1 p2 : Z) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 c3 c5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk asegs m lo (sp + -2192) -> lo <= sp - 2272 -> kHighShadowEnd + 8 <= lo -> sp <= 2^47 ->
  0 <= p1 -> 1 <= n -> p1 + n < 2^47 ->
  acc asegs m p1 n -> rng_ok p1 n -> m2s_cells m -> mem_inv asegs m ->
  evt asegs (mc_mid (symaddr (Symbols.Asan.s__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m + 0xc4)%Z) sp n p1 p2 gp tp c3 c5 F fc lo m (Some (n + -65)))
    (MS (mkR ra (wz (sp + -2192)) gp tp t0 t1 t2 (wz sp) (wz n) a0 a1 a2 a3 a4 a5 a6 a7
             (wz p2) c3 (wz p1) c5 s6 s7 s8 (wz (n + -65)) s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Asan.s__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m + 0x494)%Z)) fc None m (seg_rom asegs)).
Proof using RIP.
  intros until lo. intros ST LO LOLO SPH D0 N0 DN AC RO M2S MI.
  pose proof (munch_refl [(sp - 2272, sp - 2192)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold kHighShadowEnd in *.
  assert (EUsp : bv_unsigned (wz (sp + -2192)) = sp + -2192) by (apply unsigned_lit; lia).
  destruct (RO ltac:(lia)) as (RIM & N40).
  do 4 lstep.
  pose proof RIP as RIPs. unfold rip_stmt in RIPs.
  call RIPs; [reflexivity| reflexivity| exact AC| lia| exact RIM| exact M2S| rewrite EUsp; exact ST| rewrite EUsp; lia| unfold kHighShadowEnd in *; lia
             | assumption|].
  lazymatch goal with H : stk asegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EUsp in H; rename H into ST1 end.
  lstep. lstep. lstep. if_true.
  apply evt_done. unfold mc_mid. do 23 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST1| reflexivity].
Qed.

Lemma mc_rip2 : forall (sp n p1 p2 : Z) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 c3 c5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk asegs m lo (sp + -2192) -> lo <= sp - 2272 -> kHighShadowEnd + 8 <= lo -> sp <= 2^47 ->
  0 <= p2 -> 1 <= n -> p2 + n < 2^47 ->
  acc asegs m p2 n -> rng_ok p2 n -> m2s_cells m -> mem_inv asegs m ->
  evt asegs (mc_mid (symaddr (Symbols.Asan.s__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m + 0x110)%Z) sp n p1 p2 gp tp c3 c5 F fc lo m None)
    (MS (mkR ra (wz (sp + -2192)) gp tp t0 t1 t2 (wz sp) (wz n) a0 a1 a2 a3 a4 a5 a6 a7
             (wz p2) c3 (wz p1) c5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Asan.s__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m + 0x5a0)%Z)) fc None m (seg_rom asegs)).
Proof using RIP.
  intros until lo. intros ST LO LOLO SPH D0 N0 DN AC RO M2S MI.
  pose proof (munch_refl [(sp - 2272, sp - 2192)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold kHighShadowEnd in *.
  assert (EUsp : bv_unsigned (wz (sp + -2192)) = sp + -2192) by (apply unsigned_lit; lia).
  destruct (RO ltac:(lia)) as (RIM & N40).
  do 4 lstep.
  pose proof RIP as RIPs. unfold rip_stmt in RIPs.
  call RIPs; [reflexivity| reflexivity| exact AC| lia| exact RIM| exact M2S| rewrite EUsp; exact ST| rewrite EUsp; lia| unfold kHighShadowEnd in *; lia
             | assumption|].
  lazymatch goal with H : stk asegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EUsp in H; rename H into ST1 end.
  lstep. lstep. if_true.
  apply evt_done. unfold mc_mid. do 23 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST1| exact I].
Qed.

Lemma mc_chk1 : forall (sp n p1 p2 : Z) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 c3 c5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk asegs m lo (sp + -2192) -> lo <= sp - 2272 -> kHighShadowEnd + 8 <= lo -> sp <= 2^47 ->
  0 <= p1 -> 1 <= n -> p1 + n < 2^47 ->
  chk_ok m p1 n -> m2s_cells m -> mem_inv asegs m ->
  evt asegs (mc_mid (symaddr (Symbols.Asan.s__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m + 0xc4)%Z) sp n p1 p2 gp tp c3 c5 F fc lo m (Some (n + -65)))
    (MS (mkR ra (wz (sp + -2192)) gp tp t0 t1 t2 (wz sp) (wz n) a0 a1 a2 a3 a4 a5 a6 a7
             (wz p2) c3 (wz p1) c5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Asan.s__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m + 0x74)%Z)) fc None m (seg_rom asegs)).
Proof using RIP.
  intros until lo. intros ST LO LOLO SPH D0 N0 DN (AC & QW & RO) M2S MI.
  pose proof M2S as (GOT & SHC & HM).
  unfold kHighShadowEnd, SHB in *.
  pose proof (munch_refl [(sp - 2272, sp - 2192)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUd : bv_unsigned (wz p1) = p1) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (wz n) = n) by (apply unsigned_lit; lia).
  lstep. rewrite (lxor_ones64 p1) by lia.
  assert (EUnp : bv_unsigned (wz (18446744073709551615 - p1)) = 18446744073709551615 - p1) by (apply unsigned_lit; lia).
  lstep. if_false. lstep. lstep. lstep.
  destruct (Z_le_gt_dec n 64) as [SMALL|BIG].
  -
    assert (C2 : bv_ltu (wz (-65)) (wz (n + -65)) = true)
      by (unfold bv_ltu; rewrite !unsigned_lit_wrap; apply Z.ltb_lt; Z.div_mod_to_equations; lia).
    rewrite C2; cbv iota beta delta [negb].
    destruct (QW ltac:(lia)) as (w1 & w2 & W1 & W2).
    do 11 lstep.
    unfold al8, shad, SHB in W1, W2.
    assert (E1 : Z.land ((2147450880 + p1 ≫ 3) mod 18446744073709551616) 18446744073709551608 = 8 * ((p1 / 8 + 2147450880) / 8)).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z.mod_small by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. lia. }
    assert (E2 : Z.land ((2147450880 + (p1 + n + -1) ≫ 3) mod 18446744073709551616) 18446744073709551608
                 = 8 * (((p1 + n - 1) / 8 + 2147450880) / 8)).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z.mod_small by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. replace (p1 + n + -1) with (p1 + n - 1) by lia. lia. }
    rewrite E1, E2. clear E1 E2.
    lstep. lstep. lstep. lstep.
    if_cases K.
    2:{ apply evt_done. unfold mc_mid. do 23 eexists. split; [reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| reflexivity]. }

    rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    replace (2147450880 + (p1 + n + -1) / 8) with ((p1 + n - 1) / 8 + 2147450880) by (replace (p1 + n + -1) with (p1 + n - 1) by lia; lia).
    replace (2147450880 + p1 / 8) with (p1 / 8 + 2147450880) by lia.
    pose proof (acc_shadow_bytes m p1 n AC ltac:(lia) D0) as SB. unfold shad, SHB in SB.
    destruct (SB ((p1 + n - 1) / 8 + 2147450880)) as (bl & BL); [Z.div_mod_to_equations; lia|].
    pose proof (ro_C1_of_bytes _ _ _ BL) as CL.
    do 6 lstep. lstep.
    if_cases K2.
    + lstep. lstep. if_cases K3.
      * apply evt_done. unfold mc_mid. do 23 eexists. split; [reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| reflexivity].
      * eapply (mc_rip1 sp n p1 p2); try eassumption; unfold kHighShadowEnd; lia.
    + zify_cond K2.
      eapply evt_cut.
      { eapply (mc_loop1 (Z.to_nat ((p1 + n - 1) / 8 + 2147450880 - (p1 / 8 + 2147450880) - 1))).
        - rewrite Nat2Z.inj_succ, Z2Nat.id by (Z.div_mod_to_equations; lia). lia.
        - Z.div_mod_to_equations; lia.
        - Z.div_mod_to_equations; lia.
        - intros x Hx. apply SB. Z.div_mod_to_equations; lia.
        - assumption. }
      intros ms' (a3' & a4' & ->).
      lstep. lstep. if_cases K3.
      * apply evt_done. unfold mc_mid. do 23 eexists. split; [reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| reflexivity].
      * eapply (mc_rip1 sp n p1 p2); try eassumption; unfold kHighShadowEnd; lia.
  -
    assert (C2 : bv_ltu (wz (-65)) (wz (n + -65)) = false)
      by (unfold bv_ltu; rewrite !unsigned_lit_wrap; apply Z.ltb_ge; Z.div_mod_to_equations; lia).
    rewrite C2; cbv iota beta delta [negb].
    lstep. if_true.
    eapply (mc_rip1 sp n p1 p2); try eassumption; unfold kHighShadowEnd; lia.
Qed.

Lemma mc_chk2 : forall (sp n p1 p2 : Z) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 c3 c5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk asegs m lo (sp + -2192) -> lo <= sp - 2272 -> kHighShadowEnd + 8 <= lo -> sp <= 2^47 ->
  0 <= p2 -> 1 <= n -> p2 + n < 2^47 ->
  chk_ok m p2 n -> m2s_cells m -> mem_inv asegs m ->
  evt asegs (mc_mid (symaddr (Symbols.Asan.s__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m + 0x110)%Z) sp n p1 p2 gp tp c3 c5 F fc lo m None)
    (MS (mkR ra (wz (sp + -2192)) gp tp t0 t1 t2 (wz sp) (wz n) a0 a1 a2 a3 a4 a5 a6 a7
             (wz p2) c3 (wz p1) c5 s6 s7 s8 (wz (n + -65)) s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Asan.s__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m + 0xc4)%Z)) fc None m (seg_rom asegs)).
Proof using RIP.
  intros until lo. intros ST LO LOLO SPH D0 N0 DN (AC & QW & RO) M2S MI.
  pose proof M2S as (GOT & SHC & HM).
  unfold kHighShadowEnd, SHB in *.
  pose proof (munch_refl [(sp - 2272, sp - 2192)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUd : bv_unsigned (wz p2) = p2) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (wz n) = n) by (apply unsigned_lit; lia).
  lstep. rewrite (lxor_ones64 p2) by lia.
  assert (EUnp : bv_unsigned (wz (18446744073709551615 - p2)) = 18446744073709551615 - p2) by (apply unsigned_lit; lia).
  lstep. if_false. lstep. lstep.
  destruct (Z_le_gt_dec n 64) as [SMALL|BIG].
  -
    assert (C2 : bv_ltu (wz (-65)) (wz (n + -65)) = true)
      by (unfold bv_ltu; rewrite !unsigned_lit_wrap; apply Z.ltb_lt; Z.div_mod_to_equations; lia).
    rewrite C2; cbv iota beta delta [negb].
    destruct (QW ltac:(lia)) as (w1 & w2 & W1 & W2).
    do 11 lstep.
    unfold al8, shad, SHB in W1, W2.
    assert (E1 : Z.land ((2147450880 + p2 ≫ 3) mod 18446744073709551616) 18446744073709551608 = 8 * ((p2 / 8 + 2147450880) / 8)).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z.mod_small by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. lia. }
    assert (E2 : Z.land ((2147450880 + (p2 + n + -1) ≫ 3) mod 18446744073709551616) 18446744073709551608
                 = 8 * (((p2 + n - 1) / 8 + 2147450880) / 8)).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z.mod_small by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. replace (p2 + n + -1) with (p2 + n - 1) by lia. lia. }
    rewrite E1, E2. clear E1 E2.
    lstep. lstep. lstep. lstep.
    if_cases K.
    2:{ apply evt_done. unfold mc_mid. do 23 eexists. split; [reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I]. }

    rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    replace (2147450880 + (p2 + n + -1) / 8) with ((p2 + n - 1) / 8 + 2147450880) by (replace (p2 + n + -1) with (p2 + n - 1) by lia; lia).
    replace (2147450880 + p2 / 8) with (p2 / 8 + 2147450880) by lia.
    pose proof (acc_shadow_bytes m p2 n AC ltac:(lia) D0) as SB. unfold shad, SHB in SB.
    destruct (SB ((p2 + n - 1) / 8 + 2147450880)) as (bl & BL); [Z.div_mod_to_equations; lia|].
    pose proof (ro_C1_of_bytes _ _ _ BL) as CL.
    do 6 lstep. lstep.
    if_cases K2.
    + lstep. lstep. if_cases K3.
      * apply evt_done. unfold mc_mid. do 23 eexists. split; [reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
      * eapply (mc_rip2 sp n p1 p2); try eassumption; unfold kHighShadowEnd; lia.
    + zify_cond K2.
      eapply evt_cut.
      { eapply (mc_loop2 (Z.to_nat ((p2 + n - 1) / 8 + 2147450880 - (p2 / 8 + 2147450880) - 1))).
        - rewrite Nat2Z.inj_succ, Z2Nat.id by (Z.div_mod_to_equations; lia). lia.
        - Z.div_mod_to_equations; lia.
        - Z.div_mod_to_equations; lia.
        - intros x Hx. apply SB. Z.div_mod_to_equations; lia.
        - assumption. }
      intros ms' (a3' & a4' & ->).
      lstep. lstep. if_cases K3.
      * apply evt_done. unfold mc_mid. do 23 eexists. split; [reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
      * eapply (mc_rip2 sp n p1 p2); try eassumption; unfold kHighShadowEnd; lia.
  -
    assert (C2 : bv_ltu (wz (-65)) (wz (n + -65)) = false)
      by (unfold bv_ltu; rewrite !unsigned_lit_wrap; apply Z.ltb_ge; Z.div_mod_to_equations; lia).
    rewrite C2; cbv iota beta delta [negb].
    lstep. if_true.
    eapply (mc_rip2 sp n p1 p2); try eassumption; unfold kHighShadowEnd; lia.
Qed.

Definition MC_DEPTH (depth : Z) : Z := 2272 + depth.

Lemma mcommon_spec : forall (real depth : Z), 0 <= real < 2^47 -> real mod 4 = 0 -> 0 <= depth -> memcmp_like real depth ->
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (p1 p2 : Z) (l1 l2 : list byte) (lo : Z),
  a1 = wz real -> a2 = wz p1 -> a3 = wz p2 -> a4 = wz (Z.of_nat (length l1)) -> length l2 = length l1 -> (1 <= length l1)%nat ->
  bytes_at asegs m p1 l1 -> bytes_at asegs m p2 l2 ->
  0 < p1 -> p1 + Z.of_nat (length l1) < 2^47 -> 0 < p2 -> p2 + Z.of_nat (length l1) < 2^47 ->
  (p1 + Z.of_nat (length l1) <= lo \/ bv_unsigned sp <= p1) -> (p2 + Z.of_nat (length l1) <= lo \/ bv_unsigned sp <= p2) ->
  chk_ok m p1 (Z.of_nat (length l1)) -> chk_ok m p2 (Z.of_nat (length l1)) ->
  m2s_cells m -> icells_cmp m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - MC_DEPTH depth -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 -> mem_inv asegs m ->
  evt asegs (mcl_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc l1 l2 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr Symbols.Asan.s__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m)) fc None m (seg_rom asegs)).
Proof using RIP.
  intros real depth RR R4 D0 HR. unfold memcmp_like in HR.
  intros until lo. intros -> -> -> -> LEN K1 B1 B2 P1 P1H P2 P2H SEP1 SEP2 CH1 CH2 M2S IC ST LO LOLO SPH S16 MI.
  unfold MC_DEPTH, kHighShadowEnd in *.
  set (usp := bv_unsigned sp) in *. set (n := Z.of_nat (length l1)) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  pose proof (munch_refl [(lo, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof IC as (GCF & FLG & REALS & AI).
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 104%nat ST. rename FR into FRs. carve_frame 2088%nat ST.
  clear AI.
  do 15 lstep.
  do 8 lstep. lstep. lstep. if_false. lstep. lstep. lstep. lstep. if_false.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (CH1' : chk_ok mm p1 n) by (apply (chk_ok_munch m mm p1 n lo usp CH1 ltac:(lia) ltac:(lia) MU); unfold kHighShadowEnd; lia);
    assert (CH2' : chk_ok mm p2 n) by (apply (chk_ok_munch m mm p2 n lo usp CH2 ltac:(lia) ltac:(lia) MU); unfold kHighShadowEnd; lia);
    assert (M2S' : m2s_cells mm) by (apply (m2s_munch m mm lo usp M2S MU WM); unfold kHighShadowEnd; lia)
  end.
  call (mc_chk1 usp n p1 p2); [exact ST| lia| unfold kHighShadowEnd; lia| lia| lia| lia| lia| exact CH1'| exact M2S'| assumption|].
  lazymatch goal with H : _ = wz (n + -65) |- _ => rewrite H; clear H end. clear CH1' CH2' M2S'.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (CH2' : chk_ok mm p2 n) by (apply (chk_ok_munch m mm p2 n lo usp CH2 ltac:(lia) ltac:(lia) MU); unfold kHighShadowEnd; lia);
    assert (M2S' : m2s_cells mm) by (apply (m2s_munch m mm lo usp M2S MU WM); unfold kHighShadowEnd; lia)
  end.
  lazymatch goal with H : stk asegs _ lo (usp + -2192) |- _ => rename H into ST2 end.
  call (mc_chk2 usp n p1 p2); [exact ST2| lia| unfold kHighShadowEnd; lia| lia| lia| lia| lia| exact CH2'| exact M2S'| assumption|].
  clear CH2' M2S'.
  lstep. lstep. lstep. lstep.
  rewrite (ret_pc_even real) by (first [lia| clear - R4; Z.div_mod_to_equations; lia]).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (CH1' : chk_ok mm p1 n) by (apply (chk_ok_munch m mm p1 n lo usp CH1 ltac:(lia) ltac:(lia) MU); unfold kHighShadowEnd; lia);
    assert (CH2' : chk_ok mm p2 n) by (apply (chk_ok_munch m mm p2 n lo usp CH2 ltac:(lia) ltac:(lia) MU); unfold kHighShadowEnd; lia);
    assert (M2S' : m2s_cells mm) by (apply (m2s_munch m mm lo usp M2S MU WM); unfold kHighShadowEnd; lia);
    assert (IC' : icells_cmp mm) by (apply (icells_cmp_munch m mm lo usp IC MU WM); unfold kHighShadowEnd; lia)
  end.
  lazymatch goal with H : stk asegs _ lo (usp + -2192) |- _ => rename H into ST3 end.
  assert (EU2 : bv_unsigned (wz (usp + -2192)) = usp + -2192) by (apply unsigned_lit; lia).
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply HR with (lo := lo) (p1 := p1) (p2 := p2) (l1 := l1) (l2 := l2) | post_call segs mm] end;
    [reflexivity| reflexivity| reflexivity| exact LEN| exact K1| exact B1| exact B2| exact P1| exact P1H| exact P2| exact P2H
    | rewrite EU2; fold n; lia| rewrite EU2; fold n; lia| exact CH1'| exact CH2'| exact M2S'| exact IC'
    | rewrite EU2; exact ST3| rewrite EU2; lia| unfold kHighShadowEnd; lia| rewrite EU2; lia
    | rewrite EU2; clear - S16; Z.div_mod_to_equations; lia| assumption|].
  lazymatch goal with H : stk asegs _ lo (bv_unsigned (wz (usp + -2192))) |- _ => rewrite EU2 in H; rename H into ST4 end.
  clear CH1' CH2' M2S' IC'.
  do 11 lstep.
  release_frame FR ST4 (usp + -104).
  do 14 lstep.
  release_frame FRs ST4 usp.
  lstep.
  unfold mcl_post. sys_finish; rewrite EU; assumption.
Qed.

End WithRIP.
