(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.U_rt_piece — G-W unit (plain 1.3.1 image): rt_piece reads a shift byte and a 16-bit value from the input
      cursor and returns 1 + ((value >> (shift mod 17)) mod max); max = 0 aborts, which the premises exclude
      (          ,           ).  RtLoop's [piece_of]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage
  Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImage.rt_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma remu_val : forall x y, 0 <= x < 2 ^ 64 -> 1 <= y < 2 ^ 64 ->
  bv_unsigned (mul_div M_REMU (wz x) (wz y)) = x mod y.
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite bv_modu_unsigned. rewrite (unsigned_lit x) by lia. rewrite (unsigned_lit y) by lia. reflexivity.
Qed.

(** the compiler's b mod 17: q = (b * 241) >> 12, then b - (q << 4 | q), as the image computes it *)
Definition sh17 (b : Z) : Z :=
  Z.land (bv_swrap 32 (b - Z.lor (Z.shiftl (Z.shiftr ((b * 241) mod 18446744073709551616) 12) 4 mod 18446744073709551616)
                                  (Z.shiftr ((b * 241) mod 18446744073709551616) 12)) mod 18446744073709551616) 255.

Lemma sh17_ok : forall b, 0 <= b < 256 -> sh17 b = b mod 17.
Proof.
  intros b Hb.
  assert (H : forallb (fun k => Z.eqb (sh17 (Z.of_nat k)) (Z.of_nat k mod 17)) (seq 0 256) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat b)).
  rewrite in_seq in H. rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. apply H. lia.
Qed.

(** the first byte of a run of byte cells, and the rest one address on *)
Lemma ro_c1_split : forall (m : mem) a b bs,
  ro_cells psegs m a (map C1 (b :: bs)) -> ro_cells psegs m a [C1 b] /\ ro_cells psegs m (a + 1) (map C1 bs).
Proof.
  intros m a b bs [Hwf Hb]. destruct Hwf as [_ Hw].
  change (cells_bytes (map C1 (b :: bs))) with ([b] ++ cells_bytes (map C1 bs)) in Hb.
  apply bytes_at_app in Hb. destruct Hb as [H1 H2].
  split.
  - split; [cbn; tauto|]. change (cells_bytes [C1 b]) with [b]. exact H1.
  - split; [exact Hw|]. exact H2.
Qed.

Lemma byte_rng : forall b : byte, 0 <= bv_unsigned b < 256.
Proof. intros b. pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in *. change (2 ^ Z.of_N 8) with 256 in *. lia. Qed.

Lemma u16_of_rng : forall bs, 0 <= u16_of bs < 65536.
Proof.
  intros [|b0 [|b1 r]]; cbn [u16_of].
  - lia.
  - pose proof (byte_rng b0). lia.
  - pose proof (byte_rng b0). pose proof (byte_rng b1). lia.
Qed.

(** bs: the min(n, 3) input bytes at the cursor *)
Definition piece_val (bs : list byte) (mx : Z) : Z :=
  let s := match bs with b :: _ => bv_unsigned b | [] => 0 end in
  1 + Z.shiftr (u16_of (tl bs)) (s mod 17) mod mx.

(** the value the image returns when a shift byte was present *)
Lemma piece_ev : forall b0 rest mx, 1 <= mx < 2 ^ 64 ->
  bv_unsigned (mul_div M_REMU (wz (Z.shiftr (u16_of rest mod 18446744073709551616)
                                           ((sh17 (bv_unsigned b0) mod 18446744073709551616) mod 64))) (wz mx)) + 1
  = piece_val (b0 :: rest) mx.
Proof.
  intros b0 rest mx Hm. pose proof (byte_rng b0) as Hb. pose proof (u16_of_rng rest) as Hu.
  pose proof (Z.mod_pos_bound (bv_unsigned b0) 17 ltac:(lia)) as H17.
  rewrite (sh17_ok _ Hb).
  rewrite (Z.mod_small (u16_of rest)) by lia.
  rewrite (Z.mod_small (bv_unsigned b0 mod 17) 18446744073709551616) by lia.
  rewrite (Z.mod_small (bv_unsigned b0 mod 17) 64) by lia.
  rewrite remu_val.
  - unfold piece_val. cbn [tl]. rewrite Z.add_comm. reflexivity.
  - rewrite Z.shiftr_div_pow2 by lia.
    assert (P : 0 < 2 ^ (bv_unsigned b0 mod 17)) by (apply Z.pow_pos_nonneg; lia).
    split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. nia.
  - lia.
Qed.

Definition rt_piece_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p n mx : Z) (bs : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 ->
    rw_cells psegs m (bv_unsigned a0) [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 3) ->
    0 <= p -> p + 3 < 2 ^ 64 -> 0 <= n < 2 ^ 64 -> a1 = wz mx -> 1 <= mx < 2 ^ 64 ->
    (bv_unsigned a0 + 16 <= p \/ p + 3 <= bv_unsigned a0) ->
    (bv_unsigned sp <= bv_unsigned a0 \/ bv_unsigned a0 + 16 <= lo) ->
    (bv_unsigned sp <= p \/ p + 3 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (piece_val bs mx)) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 32, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + 16)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' (bv_unsigned a0) [C8 (wz (p + Z.min n 3)); C8 (wz (n - Z.min n 3))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 rt_piece_entry) fc None m (seg_rom psegs)).

Theorem rt_piece_proof : rt_piece_stmt.
Proof.
  unfold rt_piece_stmt, rt_piece_entry. intros until bs.
  intros ST LO CUR DAT LEN Hp Hp3 Hn E1 Rmx D1 D2 D3 MI.
  subst a1.
  pose proof (rw_cells_bound _ _ _ _ CUR) as CB. cbn [cells_size csize Nat.add] in CB.
  set (C := bv_unsigned a0) in *.
  replace a0 with (Z_to_bv 64 C) by (unfold C; rewrite Z_to_bv_bv_unsigned; reflexivity).
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (C, C + 16)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  destruct bs as [|b0 [|b1 [|b2 [|b3 bs4]]]]; cbn [length] in LEN; cbn [map] in DAT; [| | | | lia].
  - (* n = 0: no byte; shift 0, value 0 *)
    assert (N0 : n = 0) by lia. subst n.
    carve_frame 32%nat ST.
    zstep. zstep. zstep. zstep.
    zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    zstep. zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
    zstep. zstep.
    call rt_u16c_spec.
    1:{ lia. } 1:{ lia. } 1:{ exact CUR. } 1:{ change (ro_cells psegs m0 p (map C1 [])) in DAT. exact DAT. }
    1:{ reflexivity. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact MI. }
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    assert (EV : bv_unsigned (mul_div M_REMU (wz (Z.shiftr (u16_of []) 0)) (wz mx)) + 1 = piece_val [] mx).
    { change (Z.shiftr (u16_of []) 0) with 0. rewrite remu_val by lia. unfold piece_val. cbn [u16_of tl].
      change (Z.shiftr 0 (0 mod 17)) with 0. rewrite Zmod_0_l. reflexivity. }
    rewrite EV.
    replace (p + Z.min 0 3) with (p + Z.min 0 2) by lia. replace (0 - Z.min 0 3) with (0 - Z.min 0 2) by lia.
    release_frame FR ST (bv_unsigned sp). finish.
  - (* n = 1: a shift byte, no value byte *)
    assert (N1 : n = 1) by lia. subst n.
    change (ro_cells psegs m p (map C1 [b0])) in DAT. apply ro_c1_split in DAT. destruct DAT as [DAT DAT1].
    cbn [map] in DAT1.
    carve_frame 32%nat ST.
    zstep. zstep. zstep. zstep.
    zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    zstep. zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
    do 13 zstep.
    fold (sh17 (bv_unsigned b0)).
    zstep. zstep.
    change (Z_to_le_bytes 8 0) with (le8 (wz 0)). mem_after_store.
    call rt_u16c_spec.
    1:{ lia. } 1:{ lia. } 1:{ exact CUR. }
    1:{ match goal with H : ro_cells psegs ?mm (p + 1) _ |- _ =>
          change (ro_cells psegs mm (p + 1) (map C1 [])) in H; exact H end. }
    1:{ reflexivity. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ assumption. }
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (piece_ev b0 [] mx Rmx).
    replace (p + Z.min 1 3) with (p + 1 + Z.min 0 2) by lia. replace (1 - Z.min 1 3) with (0 - Z.min 0 2) by lia.
    release_frame FR ST (bv_unsigned sp). finish.
  - (* n = 2: a shift byte and one value byte *)
    assert (N2 : n = 2) by lia. subst n.
    change (ro_cells psegs m p (map C1 [b0; b1])) in DAT. apply ro_c1_split in DAT. destruct DAT as [DAT DAT1].
    cbn [map] in DAT1.
    carve_frame 32%nat ST.
    zstep. zstep. zstep. zstep.
    zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    zstep. zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
    do 13 zstep.
    fold (sh17 (bv_unsigned b0)).
    zstep. zstep.
    try (change (Z_to_le_bytes 8 1) with (le8 (wz 1)); mem_after_store).
    match goal with |- ?g => idtac "N2CALL:" g end.
    call rt_u16c_spec.
    1:{ lia. } 1:{ lia. } 1:{ exact CUR. }
    1:{ match goal with H : ro_cells psegs ?mm (p + 1) _ |- _ =>
          change (ro_cells psegs mm (p + 1) (map C1 [b1])) in H; exact H end. }
    1:{ reflexivity. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ assumption. }
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (piece_ev b0 [b1] mx Rmx).
    replace (p + Z.min 2 3) with (p + 1 + Z.min 1 2) by lia. replace (2 - Z.min 2 3) with (1 - Z.min 1 2) by lia.
    release_frame FR ST (bv_unsigned sp). finish.
  - (* n >= 3: a shift byte and two value bytes *)
    assert (N3 : 3 <= n) by lia.
    change (ro_cells psegs m p (map C1 [b0; b1; b2])) in DAT. apply ro_c1_split in DAT. destruct DAT as [DAT DAT1].
    cbn [map] in DAT1.
    carve_frame 32%nat ST.
    zstep. zstep. zstep. zstep.
    zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    zstep. zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
    do 13 zstep.
    fold (sh17 (bv_unsigned b0)).
    zstep. zstep.
    call rt_u16c_spec.
    1:{ lia. } 1:{ lia. } 1:{ exact CUR. }
    1:{ match goal with H : ro_cells psegs ?mm (p + 1) _ |- _ =>
          change (ro_cells psegs mm (p + 1) (map C1 [b1; b2])) in H; exact H end. }
    1:{ rewrite Z.min_r by lia. reflexivity. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ assumption. }
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (piece_ev b0 [b1; b2] mx Rmx).
    replace (p + Z.min n 3) with (p + 1 + Z.min (n + -1) 2) by lia.
    replace (n - Z.min n 3) with (n + -1 - Z.min (n + -1) 2) by lia.
    release_frame FR ST (bv_unsigned sp). finish.
Qed.
