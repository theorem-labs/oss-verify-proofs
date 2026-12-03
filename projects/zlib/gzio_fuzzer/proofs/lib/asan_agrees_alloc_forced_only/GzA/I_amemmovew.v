(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/bzip2/bzip2_compress_target/lib/K/A/I_memcpyw.v, with its module paths, module names, addresses and numbers changed; 251 of its 508 lines of code are new or changed and 282 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_pcap/lib/A/Bz/A/I_amemmovew.v
   (a working branch), the __asan_memmove walk, with its module paths changed and its code
   addresses moved from fuzz_pcap.asan's __asan_memmove (0x51c50) to fuzz_reply.asan's (0x52e04): the 220 words differ
   only in auipc/ld/jal relocations, so each pc keeps its offset (+0x11b4).  pcap's I_memcpyw.icells and
   I_amemcpy.stk_after_copy are restated here (amm_cells at fuzz_reply's cells; stk_after_copy unchanged) instead of
   importing the two memcpy walks. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/plugin-hostd/fuzz_reply/proofs/lib/A/Bz/A/I_amemmovew.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 170 of its 319 lines of code are new or changed and 354 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzA/I_amemmovew.v of this fuzz target, with its module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_small R_m2s R_thread I_consts I_qck.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import R_imemmove.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.
Local Ltac zidle_nspz H A SP := lazymatch A with context [SP] => fail | _ => zidle1 H end.
Local Ltac zidle_beginz SP n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(SP - n, SP)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nspz H A SP
    | H : ro_cells segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u8arr segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u32arr segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u64arr segs m ?A _ |- _ => zidle_nspz H A SP
    | H : bytes_at segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u8ro segs m ?A _ |- _ => zidle_nspz H A SP
    end
  end.

(* asan_inited, read through its GOT cell *)
Definition amm_inited (m : mem) : Prop :=
  ro_cells asegs m 0xc6cb8 [C8 (Z_to_bv 64 0xd0159)] /\ ro_cells asegs m 0xd0159 [C1 (Z_to_bv 8 1)].

(* the byte-exact checks' loops: OR each shadow byte of [c, e) into a5 *)
Lemma amm_loop_src : forall (k : nat) (c e : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  e - c = Z.of_nat (S k) -> 0 <= c -> e < 2^64 ->
  (forall x, c <= x < e -> exists b, bytes_at asegs m x [b]) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a5' a6' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (Z_to_bv 64 e) (Z_to_bv 64 e) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x5761c) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (Z_to_bv 64 c) (Z_to_bv 64 e) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x5760c) fc None m (seg_rom asegs)).
Proof.
  induction k as [|k IH]; intros c e ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    Hk Hc He HB MI.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 step. step. if_false.
    apply evt_done. do 2 eexists. replace e with (c + 1) by lia. reflexivity.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 step. step. if_true.
    apply (IH (c + 1) e); [lia| lia| lia| intros x Hx; apply HB; lia| assumption].
Qed.

Lemma amm_loop_dst : forall (k : nat) (c e : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  e - c = Z.of_nat (S k) -> 0 <= c -> e < 2^64 ->
  (forall x, c <= x < e -> exists b, bytes_at asegs m x [b]) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a5' a6' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (Z_to_bv 64 e) (Z_to_bv 64 e) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x576c0) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (Z_to_bv 64 c) (Z_to_bv 64 e) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x576b0) fc None m (seg_rom asegs)).
Proof.
  induction k as [|k IH]; intros c e ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    Hk Hc He HB MI.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 step. step. if_false.
    apply evt_done. do 2 eexists. replace e with (c + 1) by lia. reflexivity.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 step. step. if_true.
    apply (IH (c + 1) e); [lia| lia| lia| intros x Hx; apply HB; lia| assumption].
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

(* the state after the source check (0x5737c) *)
Definition amm_srcdone (sp d s n lo : Z) (gp tp s0 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (m' : mem) (ra' t0' t1' t2' s1' a3' a4' a5' a6' a7' s2' s4' s5' s6' t3' t4' t5' t6' : word),
    ms' = MS (mkR ra' (Z_to_bv 64 (sp + -2144)) gp tp t0' t1' t2' s0 s1' (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n)
                  a3' a4' a5' a6' a7' s2' (Z_to_bv 64 (n + -65)) s4' s5' s6' s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 0x57458) fc None m' (seg_rom asegs)
    /\ munch [(sp - 2224, sp - 2144)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp + -2144).

Lemma amm_src_rip : forall (sp d s n : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk asegs m lo (sp + -2144) -> lo <= sp - 2224 -> kHighShadowEnd + 8 <= lo -> sp < 2^63 ->
  0 <= d -> 0 <= s -> 0 < n -> d + n < 2^63 -> s + n < 2^63 ->
  acc asegs m s n -> rng_ok s n -> m2s_cells m -> mem_inv asegs m ->
  evt asegs (amm_srcdone sp d s n lo gp tp s0 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra (Z_to_bv 64 (sp + -2144)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 (Z_to_bv 64 (n + -65)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x57624) fc None m (seg_rom asegs)).
Proof using RIP.
  intros until lo. intros ST LO LOLO SPH D0 S0 N0 DN SN AC RO M2S MI.
  unfold amm_srcdone.
  pose proof (munch_refl [(sp - 2224, sp - 2144)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUsp : bv_unsigned (Z_to_bv 64 (sp + -2144)) = sp + -2144) by (apply unsigned_lit; unfold kHighShadowEnd in *; lia).
  destruct (RO N0) as (RIM & N40).
  do 6 step.
  pose proof RIP as RIPs. unfold rip_stmt in RIPs.
  call RIPs; [reflexivity| reflexivity| exact AC| lia| exact RIM| exact M2S| rewrite EUsp; exact ST| lia| unfold kHighShadowEnd in *; lia
             | assumption|].
  lazymatch goal with H : stk asegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EUsp in H; rename H into ST1 end.
  do 4 step. step. if_true.
  apply evt_done. do 19 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ST1].
Qed.

Lemma amm_src : forall (sp d s n : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk asegs m lo (sp + -2144) -> lo <= sp - 2224 -> kHighShadowEnd + 8 <= lo -> sp < 2^63 ->
  0 <= d -> 0 <= s -> 0 <= n -> d + n < 2^63 -> s + n < 2^63 ->
  chk_ok m s n -> m2s_cells m -> mem_inv asegs m ->
  evt asegs (amm_srcdone sp d s n lo gp tp s0 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra (Z_to_bv 64 (sp + -2144)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x57400) fc None m (seg_rom asegs)).
Proof using RIP.
  intros until lo. intros ST LO LOLO SPH D0 S0 N0 DN SN (AC & QW & RO) M2S MI.
  unfold kHighShadowEnd in *.
  pose proof (munch_refl [(sp - 2224, sp - 2144)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUd : bv_unsigned (Z_to_bv 64 d) = d) by (apply unsigned_lit; lia).
  assert (EUs : bv_unsigned (Z_to_bv 64 s) = s) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  step. rewrite ?EUs. rewrite (lxor_ones64 s) by lia.
  assert (EUns : bv_unsigned (Z_to_bv 64 (18446744073709551615 - s)) = 18446744073709551615 - s) by (apply unsigned_lit; lia).
  step. step. step. if_false.
  step. step. step.
  destruct (Z_lt_le_dec 64 n) as [BIG|SMALL]; [| destruct (Z.eq_dec n 0) as [Z0|NZ]].
  - assert (EU65 : bv_unsigned (Z_to_bv 64 (n + -65)) = n - 65) by (apply unsigned_lit; lia).
    if_true. step. if_true.
    apply (amm_src_rip sp d s n); try assumption; unfold kHighShadowEnd; lia.
  - subst n. if_true. step. if_false. step.
    apply evt_done. unfold amm_srcdone. do 19 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
  - assert (EU65 : bv_unsigned (Z_to_bv 64 (n + -65)) = n - 65 + 2^64)
      by (rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn; rewrite Z.mod_eq by lia; Z.div_mod_to_equations; lia).
    if_false.
    destruct (QW ltac:(lia)) as (w1 & w2 & W1 & W2).
    destruct M2S as (GOT & SHC & HM).
    do 11 step.
    assert (EUe : bv_unsigned (Z_to_bv 64 (s + n + -1)) = s + n + -1) by (apply unsigned_lit; lia).
    rewrite ?EUs, ?EUe.
    assert (E1 : Z.land (bv_unsigned (Z_to_bv 64 (SHB + s ≫ 3))) 18446744073709551608 = al8 (shad s)).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold al8, shad, SHB.
      rewrite unsigned_lit by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. lia. }
    assert (E2 : Z.land (bv_unsigned (Z_to_bv 64 (SHB + (s + n + -1) ≫ 3))) 18446744073709551608
                 = al8 (shad (s + n - 1))).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold al8, shad, SHB.
      rewrite unsigned_lit by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. replace (s + n - 1) with (s + n + -1) by lia. lia. }
    rewrite E1, E2. clear E1 E2.
    step. step. step. step.
    if_cases K.
    + assert (EA1 : SHB + s ≫ 3 = shad s) by (rewrite Z.shiftr_div_pow2 by lia; unfold shad; lia).
      assert (EA2 : SHB + (s + n + -1) ≫ 3 = shad (s + n - 1)).
      { rewrite Z.shiftr_div_pow2 by lia. unfold shad. replace (s + n - 1) with (s + n + -1) by lia. change (2^3) with 8. lia. }
      rewrite ?EA1, ?EA2.
      pose proof (acc_shadow_bytes m s n AC ltac:(lia) S0) as SB.
      destruct (SB (shad (s + n - 1))) as (bl & BL); [unfold shad; Z.div_mod_to_equations; lia|].
      pose proof (ro_C1_of_bytes _ _ _ BL) as CL.
      assert (EUs1 : bv_unsigned (Z_to_bv 64 (shad s)) = shad s) by (apply unsigned_lit; unfold shad, SHB; Z.div_mod_to_equations; lia).
      assert (EUs2 : bv_unsigned (Z_to_bv 64 (shad (s + n - 1))) = shad (s + n - 1))
        by (apply unsigned_lit; unfold shad, SHB; Z.div_mod_to_equations; lia).
      do 6 step. step.
      if_cases K2.
      * step. step. if_cases K3.
        -- apply evt_done. unfold amm_srcdone. do 19 eexists. split; [reflexivity|].
           split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
        -- apply (amm_src_rip sp d s n); try assumption; try (unfold kHighShadowEnd; lia); try lia;
             split; [exact GOT| split; [exact SHC| exact HM]].
      * try zify_cond K2. rewrite ?EUs1, ?EUs2 in K2.
        try (rewrite !Z.mod_small in K2 by (unfold shad, SHB; Z.div_mod_to_equations; lia)).
        eapply evt_cut.
        { eapply (amm_loop_src (Z.to_nat (shad (s + n - 1) - shad s - 1))).
          - rewrite Nat2Z.inj_succ, Z2Nat.id by lia. lia.
          - unfold shad, SHB; Z.div_mod_to_equations; lia.
          - unfold shad, SHB; Z.div_mod_to_equations; lia.
          - intros x Hx. apply SB. lia.
          - assumption. }
        intros ms' (a5' & a6' & ->).
        step. step. if_cases K3.
        -- apply evt_done. unfold amm_srcdone. do 19 eexists. split; [reflexivity|].
           split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
        -- apply (amm_src_rip sp d s n); try assumption; try (unfold kHighShadowEnd; lia); try lia;
             split; [exact GOT| split; [exact SHC| exact HM]].
    + apply evt_done. unfold amm_srcdone. do 19 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

(* the state after the destination check (0x573c8) *)
Definition amm_dstdone (sp d s n lo : Z) (gp tp s0 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (m' : mem) (ra' t0' t1' t2' s1' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' t3' t4' t5' t6' : word),
    ms' = MS (mkR ra' (Z_to_bv 64 (sp + -2144)) gp tp t0' t1' t2' s0 s1' (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n)
                  a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 0x574a4) fc None m' (seg_rom asegs)
    /\ munch [(sp - 2224, sp - 2144)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp + -2144).

Lemma amm_dst_rip : forall (sp d s n : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk asegs m lo (sp + -2144) -> lo <= sp - 2224 -> kHighShadowEnd + 8 <= lo -> sp < 2^63 ->
  0 <= d -> 0 <= s -> 0 < n -> d + n < 2^63 -> s + n < 2^63 ->
  acc asegs m d n -> rng_ok d n -> m2s_cells m -> mem_inv asegs m ->
  evt asegs (amm_dstdone sp d s n lo gp tp s0 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra (Z_to_bv 64 (sp + -2144)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x576c8) fc None m (seg_rom asegs)).
Proof using RIP.
  intros until lo. intros ST LO LOLO SPH D0 S0 N0 DN SN AC RO M2S MI.
  unfold amm_dstdone.
  pose proof (munch_refl [(sp - 2224, sp - 2144)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUsp : bv_unsigned (Z_to_bv 64 (sp + -2144)) = sp + -2144) by (apply unsigned_lit; unfold kHighShadowEnd in *; lia).
  destruct (RO N0) as (RIM & N40).
  do 5 step.
  pose proof RIP as RIPs. unfold rip_stmt in RIPs.
  call RIPs; [reflexivity| reflexivity| exact AC| lia| exact RIM| exact M2S| rewrite EUsp; exact ST| lia| unfold kHighShadowEnd in *; lia
             | assumption|].
  lazymatch goal with H : stk asegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EUsp in H; rename H into ST1 end.
  do 4 step. step. if_true.
  apply evt_done. do 20 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ST1].
Qed.

Lemma amm_dst : forall (sp d s n : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk asegs m lo (sp + -2144) -> lo <= sp - 2224 -> kHighShadowEnd + 8 <= lo -> sp < 2^63 ->
  0 <= d -> 0 <= s -> 0 <= n -> d + n < 2^63 -> s + n < 2^63 ->
  chk_ok m d n -> m2s_cells m -> mem_inv asegs m ->
  evt asegs (amm_dstdone sp d s n lo gp tp s0 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra (Z_to_bv 64 (sp + -2144)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 (Z_to_bv 64 (n + -65)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x57458) fc None m (seg_rom asegs)).
Proof using RIP.
  intros until lo. intros ST LO LOLO SPH D0 S0 N0 DN SN (AC & QW & RO) M2S MI.
  unfold kHighShadowEnd in *.
  pose proof (munch_refl [(sp - 2224, sp - 2144)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUd : bv_unsigned (Z_to_bv 64 d) = d) by (apply unsigned_lit; lia).
  assert (EUs : bv_unsigned (Z_to_bv 64 s) = s) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  step. rewrite ?EUd. rewrite (lxor_ones64 d) by lia.
  assert (EUnd : bv_unsigned (Z_to_bv 64 (18446744073709551615 - d)) = 18446744073709551615 - d) by (apply unsigned_lit; lia).
  step. if_false.
  step. step.
  destruct (Z_lt_le_dec 64 n) as [BIG|SMALL]; [| destruct (Z.eq_dec n 0) as [Z0|NZ]].
  - assert (EU65 : bv_unsigned (Z_to_bv 64 (n + -65)) = n - 65) by (apply unsigned_lit; lia).
    if_true. step. if_true.
    apply (amm_dst_rip sp d s n); try assumption; unfold kHighShadowEnd; lia.
  - subst n. if_true. step. if_false. step.
    apply evt_done. unfold amm_dstdone. do 20 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
  - assert (EU65 : bv_unsigned (Z_to_bv 64 (n + -65)) = n - 65 + 2^64)
      by (rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn; rewrite Z.mod_eq by lia; Z.div_mod_to_equations; lia).
    if_false.
    destruct (QW ltac:(lia)) as (w1 & w2 & W1 & W2).
    destruct M2S as (GOT & SHC & HM).
    do 11 step.
    assert (EUe : bv_unsigned (Z_to_bv 64 (d + n + -1)) = d + n + -1) by (apply unsigned_lit; lia).
    rewrite ?EUd, ?EUe.
    assert (E1 : Z.land (bv_unsigned (Z_to_bv 64 (SHB + d ≫ 3))) 18446744073709551608 = al8 (shad d)).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold al8, shad, SHB.
      rewrite unsigned_lit by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. lia. }
    assert (E2 : Z.land (bv_unsigned (Z_to_bv 64 (SHB + (d + n + -1) ≫ 3))) 18446744073709551608
                 = al8 (shad (d + n - 1))).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold al8, shad, SHB.
      rewrite unsigned_lit by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. replace (d + n - 1) with (d + n + -1) by lia. lia. }
    rewrite E1, E2. clear E1 E2.
    step. step. step. step.
    if_cases K.
    + assert (EA1 : SHB + d ≫ 3 = shad d) by (rewrite Z.shiftr_div_pow2 by lia; unfold shad; lia).
      assert (EA2 : SHB + (d + n + -1) ≫ 3 = shad (d + n - 1)).
      { rewrite Z.shiftr_div_pow2 by lia. unfold shad. replace (d + n - 1) with (d + n + -1) by lia. change (2^3) with 8. lia. }
      rewrite ?EA1, ?EA2.
      pose proof (acc_shadow_bytes m d n AC ltac:(lia) D0) as SB.
      destruct (SB (shad (d + n - 1))) as (bl & BL); [unfold shad; Z.div_mod_to_equations; lia|].
      pose proof (ro_C1_of_bytes _ _ _ BL) as CL.
      assert (EUs1 : bv_unsigned (Z_to_bv 64 (shad d)) = shad d) by (apply unsigned_lit; unfold shad, SHB; Z.div_mod_to_equations; lia).
      assert (EUs2 : bv_unsigned (Z_to_bv 64 (shad (d + n - 1))) = shad (d + n - 1))
        by (apply unsigned_lit; unfold shad, SHB; Z.div_mod_to_equations; lia).
      do 6 step. step.
      if_cases K2.
      * step. step. if_cases K3.
        -- apply evt_done. unfold amm_dstdone. do 20 eexists. split; [reflexivity|].
           split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
        -- apply (amm_dst_rip sp d s n); try assumption; try (unfold kHighShadowEnd; lia); try lia;
             split; [exact GOT| split; [exact SHC| exact HM]].
      * try zify_cond K2. rewrite ?EUs1, ?EUs2 in K2.
        try (rewrite !Z.mod_small in K2 by (unfold shad, SHB; Z.div_mod_to_equations; lia)).
        eapply evt_cut.
        { eapply (amm_loop_dst (Z.to_nat (shad (d + n - 1) - shad d - 1))).
          - rewrite Nat2Z.inj_succ, Z2Nat.id by lia. lia.
          - unfold shad, SHB; Z.div_mod_to_equations; lia.
          - unfold shad, SHB; Z.div_mod_to_equations; lia.
          - intros x Hx. apply SB. lia.
          - assumption. }
        intros ms' (a5' & a6' & ->).
        step. step. if_cases K3.
        -- apply evt_done. unfold amm_dstdone. do 20 eexists. split; [reflexivity|].
           split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
        -- apply (amm_dst_rip sp d s n); try assumption; try (unfold kHighShadowEnd; lia); try lia;
             split; [exact GOT| split; [exact SHC| exact HM]].
    + apply evt_done. unfold amm_dstdone. do 20 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

End WithRIP.
