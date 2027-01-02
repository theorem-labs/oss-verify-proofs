(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UU_rt_cur — G-W units (UBSan 1.3.1 image): the cursor reads rt_u8 at         (19 instructions) and
      rt_take at         (23) (          ,           ).  The plain image inlines both.  UBSan's checks trap with
      [unimp]: a NULL or misaligned cursor (and out-pointer, for rt_take), a NULL input pointer, and an input pointer
      that would wrap; the premises exclude them.  rt_u8 returns the next byte or 0 at the end; rt_take(c, want, out)
      sets *out = c->p and advances by min(want, c->n), which it returns. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition u8_of (bs : list byte) : Z := match bs with [] => 0 | b :: _ => bv_unsigned b end.

Lemma land7_mod8 : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x Hx. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Definition rtu_u8_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C p n : Z) (bs : list byte),
    a0 = wz C -> 0 < C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 1) ->
    0 <= p -> p + 1 < 2 ^ 64 -> 0 <= n < 2 ^ 64 -> (0 < n -> 0 < p) ->
    (C + 16 <= p \/ p + 1 <= C) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a3' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (u8_of bs)) a1' a2' a3' a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(C, C + 16)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 1)); C8 (wz (n - Z.min n 1))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_u8_entry) fc None m (seg_rom psegs)).

Definition rtu_take_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C p n W O : Z) (x : word),
    a0 = wz C -> a1 = wz W -> a2 = wz O ->
    0 < C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 -> 0 < O -> O mod 8 = 0 -> O + 8 <= 2 ^ 64 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] -> rw_cells psegs m O [C8 x] ->
    (C + 16 <= O \/ O + 8 <= C) ->
    0 < p -> p + Z.min W n < 2 ^ 64 -> 0 <= n < 2 ^ 64 -> 0 <= W < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a3' a4' a5' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (Z.min W n)) a1' a2' a3' a4' a5' a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(C, C + 16); (O, O + 8)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min W n)); C8 (wz (n - Z.min W n))]
                 /\ rw_cells psegs m' O [C8 (wz p)])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_take_entry) fc None m (seg_rom psegs)).

Theorem rtu_u8_proof : rtu_u8_stmt.
Proof.
  unfold rtu_u8_stmt, rtu_u8_entry. intros until bs.
  intros E0 C0 CA CH CUR DAT LEN Hp Hp1 Hn HnP DJ MI.
  subst a0.
  pose proof (munch_refl [(C, C + 16)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [rewrite land7_mod8 in KB by lia; exfalso; lia|].
  zstep. zstep. if_cases KN; zify_cond KN.
  - (* end of input: 0, the cursor stays *)
    subst n. destruct bs as [|b0 bs]; [|cbn in LEN; lia].
    zstep. zstep. zstep.
    replace (p + Z.min 0 1) with p by lia. replace (0 - Z.min 0 1) with 0 by lia.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|exact CUR].
  - destruct bs as [|b0 bs]; [cbn in LEN; lia|]. destruct bs as [|b1 bs]; [|cbn in LEN; lia].
    cbn [map] in DAT.
    zstep. zstep. if_cases KP; zify_cond KP; [exfalso; lia|].
    zstep. zstep. if_cases KQ; zify_cond KQ; [exfalso; lia|].
    do 8 zstep.
    replace (p + Z.min n 1) with (p + 1) by lia. replace (n - Z.min n 1) with (n + -1) by lia.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|exact CUR].
Qed.

Theorem rtu_take_proof : rtu_take_stmt.
Proof.
  unfold rtu_take_stmt, rtu_take_entry. intros until x.
  intros E0 E1 E2 C0 CA CH O0 OA OH CUR OUT DJ Hp HpK Hn HW MI.
  subst a0 a1 a2.
  pose proof (munch_refl [(C, C + 16); (O, O + 8)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [rewrite land7_mod8 in KB by lia; exfalso; lia|].
  zstep. zstep. if_cases KW; zify_cond KW.
  - (* want < n: take want *)
    zstep. if_cases KO; zify_cond KO; [rewrite ?unsigned_lit in KO by lia; exfalso; lia|].
    zstep. zstep. if_cases KO2; zify_cond KO2; [rewrite land7_mod8 in KO2 by lia; exfalso; lia|].
    zstep. zstep. zstep. zstep.
    if_cases KV; zify_cond KV; [exfalso; lia|].
    zstep. zstep. zstep. zstep. if_cases KX; zify_cond KX.
    { exfalso. replace (0 <? p) with true in KX by (symmetry; apply Z.ltb_lt; lia).
      replace (W + p <? 1) with false in KX by (symmetry; apply Z.ltb_ge; lia). cbn in KX. discriminate. }
    do 5 zstep.
    rewrite (Z.min_l W n) by lia. replace (p + W) with (W + p) by lia.
    apply evt_done. do 6 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; eassumption.
  - (* n <= want: take n *)
    zstep.
    zstep. if_cases KO; zify_cond KO; [rewrite ?unsigned_lit in KO by lia; exfalso; lia|].
    zstep. zstep. if_cases KO2; zify_cond KO2; [rewrite land7_mod8 in KO2 by lia; exfalso; lia|].
    zstep. zstep. zstep. zstep.
    if_cases KV; zify_cond KV; [exfalso; lia|].
    zstep. zstep. zstep. zstep. if_cases KX; zify_cond KX.
    { exfalso. replace (0 <? p) with true in KX by (symmetry; apply Z.ltb_lt; lia).
      replace (n + p <? 1) with false in KX by (symmetry; apply Z.ltb_ge; lia). cbn in KX. discriminate. }
    do 5 zstep.
    rewrite (Z.min_r W n) by lia. replace (p + n) with (n + p) by lia.
    apply evt_done. do 6 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; eassumption.
Qed.
