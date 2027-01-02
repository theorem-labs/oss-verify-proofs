(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         gen_twin_x1 (=         gen_twin_r5): made again from the plain text ZL2L/RtMemcmpU.v (md5                                 ) for the UBSan build; hex and decimal addresses by the cross map with the auipc pairing first. *)
(** * ZL2L.RtMemcmpU — musl's memcmp and bcmp on zlib-98kb's round-trip harness image (plain, 1.3.1) (            ,
                ; M2-libc,           /       ).  NEW.

    The image's memcmp (       ) is musl's byte loop, the same code mmap-port walked on the classifier image
    (ClsA3/W/Memcmp:        ); bcmp (       , RtM2Defs' RCMemcmp entry: the harness's memcmp(..) != 0 calls) is one
    jump to it (disassembly of the image's r-x segment,                 ).  [memcmp_spec_rt] / [bcmp_spec_rt]: from
    the entry, the run returns [mcmp xs ys], 0 exactly when the bytes agree ([mcmp_zero]), with only a0-a5 changed
    and memory untouched.  The proofs are ClsA3/W/Memcmp's, at this image's addresses. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac
  ubsan_halts.Lib.SysStep ubsan_halts.Lib.Arr ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(** the round-trip harness's plain image *)
Local Notation rt_psegs := RtImageU.rtu_psegs.

Definition RT_MEMCMP : Z := (symaddr Symbols.Ubsan.s_memcmp).
Definition RT_BCMP : Z := (symaddr Symbols.Ubsan.s_bcmp).

(** memcmp's answer on two runs of the same length: 0 when equal, else the first difference's byte difference *)
Fixpoint mcmp (xs ys : list byte) : Z :=
  match xs, ys with
  | x :: xs', y :: ys' => if bv_unsigned x =? bv_unsigned y then mcmp xs' ys' else bv_unsigned x - bv_unsigned y
  | _, _ => 0
  end.

Lemma mcmp_zero : forall xs ys, length xs = length ys -> (mcmp xs ys = 0 <-> xs = ys).
Proof.
  induction xs as [|x xs IH]; intros [|y ys] L; cbn [length mcmp] in *; try discriminate.
  - split; reflexivity.
  - destruct (Z.eqb_spec (bv_unsigned x) (bv_unsigned y)) as [E|E].
    + rewrite IH by lia. apply bv_eq in E. subst y. split; [intros ->; reflexivity| intros H; injection H; tauto].
    + split; [intros H; exfalso; apply E; lia| intros H; injection H as -> _; exfalso; apply E; reflexivity].
Qed.

Lemma mcmp_range : forall xs ys, -256 < mcmp xs ys < 256.
Proof.
  induction xs as [|x xs IH]; intros [|y ys]; cbn [mcmp]; try lia.
  destruct (bv_unsigned x =? bv_unsigned y); [apply IH|].
  pose proof (bv_unsigned_in_range 8 x) as Rx. pose proof (bv_unsigned_in_range 8 y) as Ry.
  unfold bv_modulus in Rx, Ry. cbn in Rx, Ry. lia.
Qed.

Definition mcmp_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (xs ys : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (mcmp xs ys)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom rt_psegs).

Lemma memcmp_loop_rt : forall xs ys (A B : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m,
  length ys = length xs -> xs <> [] ->
  bytes_at rt_psegs m A xs -> bytes_at rt_psegs m B ys ->
  0 <= A -> A + Z.of_nat (length xs) < 2 ^ 64 -> 0 <= B -> B + Z.of_nat (length xs) < 2 ^ 64 ->
  evt rt_psegs (mcmp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc xs ys m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz B) (wz (Z.of_nat (length xs))) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_memcmp + 0x4)%Z)) fc None m (seg_rom rt_psegs)).
Proof.
  induction xs as [|x xs IH]; intros [|y ys] A B ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m L NE BA BB HA HA' HB HB'; cbn [length] in L; try discriminate; [exfalso; apply NE; reflexivity|].
  pose proof (u8ro_read rt_psegs m A (x :: xs) 0 x (wz A) BA eq_refl ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD1.
  pose proof (u8ro_read rt_psegs m B (y :: ys) 0 y (wz B) BB eq_refl ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD2.
  zstep. clear RD1. zstep. clear RD2. cbv beta.
  pose proof (bv_unsigned_in_range 8 x) as Rx. pose proof (bv_unsigned_in_range 8 y) as Ry.
  unfold bv_modulus in Rx, Ry. cbn in Rx, Ry.
  zstep. let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* a difference: x - y *)
    zstep. zstep.
    apply evt_done. unfold mcmp_post. cbn [mcmp].
    replace (bv_unsigned x =? bv_unsigned y) with false
      by (symmetry; apply Z.eqb_neq; intros E; revert K; rewrite E; first [rewrite Z.eqb_refl; discriminate| lia]).
    do 14 eexists. reflexivity.
  - (* the same byte: on to the next one, or 0 after the last *)
    assert (Exy : x = y).
    { apply bv_eq. first [lia| apply Z.eqb_eq; exact K| apply Z.eqb_eq; rewrite K; reflexivity]. }
    subst y. clear K.
    zstep. zstep. zstep. zstep.
    destruct xs as [|x' xs'].
    + (* the last byte: 0 *)
      destruct ys as [|y' ys']; [|cbn [length] in L; lia].
      cbn [length]. if_false. zstep. zstep.
      apply evt_done. unfold mcmp_post. cbn [mcmp]. rewrite Z.eqb_refl.
      do 14 eexists. reflexivity.
    + (* the next byte *)
      destruct ys as [|y' ys']; [cbn [length] in L; lia|].
      let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by (cbn [length] in *; lia);
        [| exfalso; cbn [length] in *; lia].
      replace (Z.of_nat (length (x :: x' :: xs')) + -1) with (Z.of_nat (length (x' :: xs'))) by (cbn [length]; lia).
      apply (proj1 (bytes_at_app rt_psegs m A [x] _)) in BA. destruct BA as [_ BA].
      cbn [length Z.of_nat Pos.of_succ_nat] in BA.
      apply (proj1 (bytes_at_app rt_psegs m B [x] _)) in BB. destruct BB as [_ BB].
      cbn [length Z.of_nat Pos.of_succ_nat] in BB.
      eapply evt_mono.
      { apply (IH (y' :: ys') (A + 1) (B + 1)); [cbn [length] in *; lia| discriminate| exact BA| exact BB
                                                 | lia| cbn [length] in *; lia| lia| cbn [length] in *; lia]. }
      intros ms' H. unfold mcmp_post in *. cbn [mcmp] in *. rewrite Z.eqb_refl. exact H.
Qed.

(** memcmp(a, b, n) from its entry *)
Lemma memcmp_spec_rt : forall xs ys (A B : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
    s9 s10 s11 t3 t4 t5 t6 F fc m,
  length ys = length xs ->
  bytes_at rt_psegs m A xs -> bytes_at rt_psegs m B ys ->
  0 <= A -> A + Z.of_nat (length xs) < 2 ^ 64 -> 0 <= B -> B + Z.of_nat (length xs) < 2 ^ 64 ->
  a0 = wz A -> a1 = wz B -> a2 = wz (Z.of_nat (length xs)) ->
  evt rt_psegs (mcmp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc xs ys m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz RT_MEMCMP) fc None m (seg_rom rt_psegs)).
Proof.
  intros xs ys A B ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    L BA BB HA HA' HB HB' -> -> ->.
  unfold RT_MEMCMP.
  destruct xs as [|x xs'].
  - destruct ys as [|y ys']; [|cbn [length] in L; lia].
    cbn [length]. zstep. if_true. zstep. zstep.
    apply evt_done. unfold mcmp_post. cbn [mcmp]. do 14 eexists. reflexivity.
  - zstep. let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by (cbn [length] in *; lia);
      [exfalso; cbn [length] in *; lia|].
    apply memcmp_loop_rt; [exact L| discriminate| exact BA| exact BB| lia| lia| lia| lia].
Qed.

(** bcmp: the jump to memcmp *)
Lemma bcmp_spec_rt : forall xs ys (A B : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
    s9 s10 s11 t3 t4 t5 t6 F fc m,
  length ys = length xs ->
  bytes_at rt_psegs m A xs -> bytes_at rt_psegs m B ys ->
  0 <= A -> A + Z.of_nat (length xs) < 2 ^ 64 -> 0 <= B -> B + Z.of_nat (length xs) < 2 ^ 64 ->
  a0 = wz A -> a1 = wz B -> a2 = wz (Z.of_nat (length xs)) ->
  evt rt_psegs (mcmp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc xs ys m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz RT_BCMP) fc None m (seg_rom rt_psegs)).
Proof.
  intros. unfold RT_BCMP. zstep. eapply memcmp_spec_rt; eassumption.
Qed.

(** lps #2049 (the harness's v6 file pass, its getcwd test reads errno): musl's __errno_location (       ):
    [mv a0, tp; addi a0, a0, -164; ret].  It answers the thread's errno cell, tp - 164, and changes nothing else. *)
Definition RT_ERRNO_LOC : Z := (symaddr Symbols.Ubsan.s____errno_location).

Lemma errno_loc_spec_rt : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m,
  evt rt_psegs
    (fun ms' => exists a0', ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                       s10 s11 t3 t4 t5 t6)
                              F (ret_pc ra) fc None m (seg_rom rt_psegs)
                  /\ bv_unsigned a0' = (bv_unsigned tp - 164) mod 2 ^ 64)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz RT_ERRNO_LOC) fc None m (seg_rom rt_psegs)).
Proof.
  intros. unfold RT_ERRNO_LOC. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  rewrite Z_to_bv_unsigned. replace (bv_unsigned tp + -164) with (bv_unsigned tp - 164) by lia. reflexivity.
Qed.
