(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UU_rt_piece — G-W unit (UBSan 1.3.1 image): rt_piece(c, max) at        , 36 instructions
      (          ,           ).  As U_rt_piece: 1 + ((b1 | b2 << 8) >> (b0 mod 17)) mod max, each byte read by a
      call to rt_u8 (       , UU_rt_cur.rtu_u8_proof) and 0 past the end; max = 0 jumps to abort.  A 48-byte
      frame keeps the cursor, max and the first two bytes. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_piece
  Core.ZL2W.UU_rt_cur.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** rt_u8's walk restated for callers: the cursor is a Z held in a0 *)
Lemma rtu_u8c_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C p n : Z) (bs : list byte),
    0 < C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 1) ->
    0 <= p -> p + 1 < 2 ^ 64 -> 0 <= n < 2 ^ 64 -> (0 < n -> 0 < p) ->
    (C + 16 <= p \/ p + 1 <= C) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a3' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (UU_rt_cur.u8_of bs)) a1' a2' a3' a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(C, C + 16)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 1)); C8 (wz (n - Z.min n 1))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_u8_entry) fc None m (seg_rom psegs)).
Proof.
  intros. eapply UU_rt_cur.rtu_u8_proof; eauto.
Qed.

Lemma ro_c1_splitG : forall segs (m : mem) a b bs,
  ro_cells segs m a (map C1 (b :: bs)) -> ro_cells segs m a [C1 b] /\ ro_cells segs m (a + 1) (map C1 bs).
Proof.
  intros segs m a b bs [Hwf Hb]. destruct Hwf as [_ Hw].
  change (cells_bytes (map C1 (b :: bs))) with ([b] ++ cells_bytes (map C1 bs)) in Hb.
  apply bytes_at_app in Hb. destruct Hb as [H1 H2].
  split.
  - split; [cbn; tauto|]. change (cells_bytes [C1 b]) with [b]. exact H1.
  - split; [exact Hw|]. exact H2.
Qed.

Lemma ro_nilG : forall segs (m : mem) a, 0 <= a <= 2 ^ 64 -> ro_cells segs m a (map C1 []).
Proof. intros segs m a Ha. split; [exact I|]. apply bytes_at_nil. exact Ha. Qed.

(** the side goals of one rt_u8 call; [D] closes the data goal *)
Ltac dat1 q := match goal with H : ro_cells psegs ?mm q [C1 ?b] |- _ =>
                 change (ro_cells psegs mm q (map C1 [b])) in H; exact H end.
Ltac dat0 := apply ro_nilG; lia.
Ltac u8_rest := first [ lia | (rewrite Z.min_l by lia; reflexivity) | (rewrite Z.min_r by lia; reflexivity)
                      | reflexivity | (intros; lia) ].
(** a byte at [q] *)
Ltac u8_side1 q := try solve [ lia | eassumption | dat1 q | u8_rest ].
(** past the end *)
Ltac u8_side0 := try solve [ lia | eassumption | dat0 | u8_rest ].
Ltac cur_norm := match goal with H : rw_cells psegs ?mm ?CC [C8 (wz (?a + Z.min ?k 1)); C8 (wz (?k - Z.min ?k 1))] |- _ =>
                   first [ rewrite (Z.min_l k 1) in H by lia | rewrite (Z.min_r k 1) in H by lia ] end.

(** the image's b mod 17 here (no zext, srl reads the low 6 bits), and its b1 | b2 << 8 *)
Definition rtu_t17 (b : Z) : Z := Z.shiftr (((b mod 18446744073709551616) * 241) mod 18446744073709551616) 12.
Definition rtu_sh17 (b : Z) : Z :=
  bv_swrap 32 (b mod 18446744073709551616 - Z.lor (Z.shiftl (rtu_t17 b) 4 mod 18446744073709551616) (rtu_t17 b)).

Lemma rtu_sh17_ok : forall b, 0 <= b < 256 -> (rtu_sh17 b mod 18446744073709551616) mod 64 = b mod 17.
Proof.
  intros b Hb.
  assert (H : forallb (fun k => Z.eqb ((rtu_sh17 (Z.of_nat k) mod 18446744073709551616) mod 64) (Z.of_nat k mod 17))
                      (seq 0 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat b)).
  rewrite in_seq in H. rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. apply H. lia.
Qed.

Lemma rtu_or16_ok : forall x1 x2, 0 <= x1 < 256 -> 0 <= x2 < 256 ->
  Z.lor (Z.shiftl (x2 mod 18446744073709551616) 8 mod 18446744073709551616) (x1 mod 18446744073709551616) = x1 + 256 * x2.
Proof.
  intros x1 x2 H1 H2.
  assert (H : forallb (fun k2 => forallb (fun k1 =>
                Z.eqb (Z.lor (Z.shiftl (Z.of_nat k2 mod 18446744073709551616) 8 mod 18446744073709551616)
                             (Z.of_nat k1 mod 18446744073709551616)) (Z.of_nat k1 + 256 * Z.of_nat k2))
                (seq 0 256)) (seq 0 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat x2)). rewrite in_seq in H.
  assert (H' := H ltac:(lia)). rewrite forallb_forall in H'. specialize (H' (Z.to_nat x1)). rewrite in_seq in H'.
  rewrite !Z2Nat.id in H' by lia. apply Z.eqb_eq. apply H'. lia.
Qed.

Lemma piece_evu : forall x0 x1 x2 mx, 0 <= x0 < 256 -> 0 <= x1 < 256 -> 0 <= x2 < 256 -> 1 <= mx < 2 ^ 64 ->
  bv_unsigned (mul_div M_REMU
     (wz (Z.shiftr (Z.lor (Z.shiftl (x2 mod 18446744073709551616) 8 mod 18446744073709551616) (x1 mod 18446744073709551616))
                   ((rtu_sh17 x0 mod 18446744073709551616) mod 64))) (wz mx)) + 1
  = 1 + Z.shiftr (x1 + 256 * x2) (x0 mod 17) mod mx.
Proof.
  intros x0 x1 x2 mx H0 H1 H2 Hm.
  rewrite (rtu_or16_ok x1 x2 H1 H2), (rtu_sh17_ok x0 H0).
  pose proof (Z.mod_pos_bound x0 17 ltac:(lia)) as H17.
  rewrite U_rt_piece.remu_val.
  - lia.
  - rewrite Z.shiftr_div_pow2 by lia.
    assert (P : 0 < 2 ^ (x0 mod 17)) by (apply Z.pow_pos_nonneg; lia).
    split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. nia.
  - lia.
Qed.

(** name the returned value: the image's expression in a0 is piece_val bs mx *)
Ltac pv_close bs x0 x1 x2 :=
  match goal with |- context [wz (bv_unsigned (mul_div M_REMU ?X (wz ?mx)) + 1)] =>
    replace (bv_unsigned (mul_div M_REMU X (wz mx)) + 1) with (U_rt_piece.piece_val bs mx)
      by (symmetry; etransitivity;
          [ apply (piece_evu x0 x1 x2 mx); cbn [UU_rt_cur.u8_of]; lia
          | unfold U_rt_piece.piece_val; cbn [tl U_rt_u16.u16_of UU_rt_cur.u8_of];
            first [ reflexivity | (rewrite ?Z.mul_0_r, ?Z.add_0_r; reflexivity) ] ])
  end.

Definition rtu_piece_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C p n mx : Z) (bs : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 ->
    a0 = wz C -> a1 = wz mx -> 1 <= mx < 2 ^ 64 ->
    0 < C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 3) ->
    0 < p -> p + 3 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    (C + 16 <= p \/ p + 3 <= C) ->
    (bv_unsigned sp <= C \/ C + 16 <= lo) ->
    (bv_unsigned sp <= p \/ p + 3 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (U_rt_piece.piece_val bs mx)) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (C, C + 16)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 3)); C8 (wz (n - Z.min n 3))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_piece_entry) fc None m (seg_rom psegs)).

Theorem rtu_piece_proof : rtu_piece_stmt.
Proof.
  unfold rtu_piece_stmt, rtu_piece_entry. intros until bs.
  intros ST LO E0 E1 Rmx C0 CA CH CUR DAT LEN Hp Hp3 Hn D1 D2 D3 MI.
  subst a0 a1.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (C, C + 16)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  destruct bs as [|b0 [|b1 [|b2 [|b3 bs4]]]]; cbn [length] in LEN; [| | | | lia].
  - (* n = 0 *)
    assert (N0 : n = 0) by lia. subst n.
    carve_frame 48%nat ST.
    do 7 zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    zstep. zstep. zstep.
    call rtu_u8c_spec; u8_side0. cur_norm.
    zstep. zstep. zstep.
    call rtu_u8c_spec; u8_side0. cur_norm.
    zstep. zstep. zstep.
    call rtu_u8c_spec; u8_side0. cur_norm.
    do 18 zstep.
    pv_close (@nil byte) (UU_rt_cur.u8_of []) (UU_rt_cur.u8_of []) (UU_rt_cur.u8_of []).
    replace (p + Z.min 0 3) with (p + 0 + 0 + 0) by lia. replace (0 - Z.min 0 3) with (0 - 0 - 0 - 0) by lia.
    release_frame FR ST (bv_unsigned sp). finish.
  - (* n = 1 *)
    assert (N1 : n = 1) by lia. subst n.
    apply ro_c1_splitG in DAT. destruct DAT as [DAT0 _].
    carve_frame 48%nat ST.
    do 7 zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    zstep. zstep. zstep.
    call rtu_u8c_spec; u8_side1 p. cur_norm.
    zstep. zstep. zstep.
    call rtu_u8c_spec; u8_side0. cur_norm.
    zstep. zstep. zstep.
    call rtu_u8c_spec; u8_side0. cur_norm.
    do 18 zstep.
    pose proof (U_rt_piece.byte_rng b0).
    pv_close [b0] (UU_rt_cur.u8_of [b0]) (UU_rt_cur.u8_of []) (UU_rt_cur.u8_of []).
    replace (p + Z.min 1 3) with (p + 1 + 0 + 0) by lia. replace (1 - Z.min 1 3) with (1 - 1 - 0 - 0) by lia.
    release_frame FR ST (bv_unsigned sp). finish.
  - (* n = 2 *)
    assert (N2 : n = 2) by lia. subst n.
    apply ro_c1_splitG in DAT. destruct DAT as [DAT0 DAT].
    apply ro_c1_splitG in DAT. destruct DAT as [DAT1 _].
    carve_frame 48%nat ST.
    do 7 zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    zstep. zstep. zstep.
    call rtu_u8c_spec; u8_side1 p. cur_norm.
    zstep. zstep. zstep.
    call rtu_u8c_spec; u8_side1 (p + 1). cur_norm.
    zstep. zstep. zstep.
    call rtu_u8c_spec; u8_side0. cur_norm.
    do 18 zstep.
    pose proof (U_rt_piece.byte_rng b0). pose proof (U_rt_piece.byte_rng b1).
    pv_close [b0; b1] (UU_rt_cur.u8_of [b0]) (UU_rt_cur.u8_of [b1]) (UU_rt_cur.u8_of []).
    replace (p + Z.min 2 3) with (p + 1 + 1 + 0) by lia. replace (2 - Z.min 2 3) with (2 - 1 - 1 - 0) by lia.
    release_frame FR ST (bv_unsigned sp). finish.
  - (* n >= 3 *)
    assert (N3 : 3 <= n) by lia.
    apply ro_c1_splitG in DAT. destruct DAT as [DAT0 DAT].
    apply ro_c1_splitG in DAT. destruct DAT as [DAT1 DAT].
    apply ro_c1_splitG in DAT. destruct DAT as [DAT2 _].
    carve_frame 48%nat ST.
    do 7 zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    zstep. zstep. zstep.
    call rtu_u8c_spec; u8_side1 p. cur_norm.
    zstep. zstep. zstep.
    call rtu_u8c_spec; u8_side1 (p + 1). cur_norm.
    zstep. zstep. zstep.
    call rtu_u8c_spec; u8_side1 (p + 1 + 1). cur_norm.
    do 18 zstep.
    pose proof (U_rt_piece.byte_rng b0). pose proof (U_rt_piece.byte_rng b1). pose proof (U_rt_piece.byte_rng b2).
    pv_close [b0; b1; b2] (UU_rt_cur.u8_of [b0]) (UU_rt_cur.u8_of [b1]) (UU_rt_cur.u8_of [b2]).
    replace (p + Z.min n 3) with (p + 1 + 1 + 1) by lia. replace (n - Z.min n 3) with (n - 1 - 1 - 1) by lia.
    release_frame FR ST (bv_unsigned sp). finish.
Qed.
