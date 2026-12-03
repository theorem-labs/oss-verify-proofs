(* SPDX-License-Identifier: MIT *)
(** * GzU.URFetch — U4, on the UBSan image ([usegs]), ported from GzR.RFetch — gz_fetch and gzdirect (zlib 1.3.1 gzread.c) on gzio_fuzzer's image: the machine segments
    of the empty-file paths

    gz_fetch at 0x1fe18: with [how = LOOK] it calls gz_look; on an empty file gz_look leaves [how = LOOK],
    so gz_fetch returns at once ([gft_to_look], [gft_after_look]).
    gzdirect at 0x1ff60: NULL gives 0 ([gdr_null]); a read state with [how = LOOK] and [x.have = 0] calls
    gz_look first ([gdr_to_look], [gdr_after_look]); otherwise it returns [direct] ([gdr_nolook]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import RLook.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap UGiPcs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_FETCH : Z := 0x1946c.
Definition PC_GFT_LOOK : Z := 0x194e0.   (* return from gz_look in gz_fetch *)
Definition GZ_DIRECT : Z := 0x195b8.
Definition PC_GDR_LOOK : Z := 0x195f8.   (* return from gz_look in gzdirect *)

Lemma gdr_res : forall d, - 2 ^ 31 <= d < 2 ^ 31 ->
  wz (Z.b2z ((d + -1) mod 18446744073709551616 <? 1)) = wz (if d =? 1 then 1 else 0).
Proof.
  intros d H. destruct (Z.eq_dec d 1) as [->|N]; [reflexivity|].
  replace (d =? 1) with false by (symmetry; apply Z.eqb_neq; exact N).
  replace ((d + -1) mod 18446744073709551616 <? 1) with false by (symmetry; apply Z.ltb_ge; Z.div_mod_to_equations; lia).
  reflexivity.
Qed.

Lemma gdr_signed : forall x, 0 <= x < 2^63 -> bv_signed (wz x) = x.
Proof.
  intros x H. rewrite zb_signed, unsigned_lit by lia. destruct (Z.ltb_spec0 x (2^63)); lia.
Qed.

Local Ltac brf K := if_cases K; zify_cond K.
Local Ltac utrap_cmp K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].
Lemma gdr_land_ones64 : forall v, Z.land v 18446744073709551615 = v mod 18446744073709551616.
Proof. intros v. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma gdr_land_ones32 : forall v, Z.land v 4294967295 = v mod 4294967296.
Proof. intros v. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. Qed.
Local Ltac upre K := rewrite ?gdr_land_ones64, ?gdr_land_ones32 in K; rewrite ?zb_lxor_ones in K by lia.
Local Ltac utrap_slt K := exfalso; upre K; slt_norm K; lia.
Local Ltac utrap_lin K := exfalso; upre K; lia.
Local Ltac ubrx := let K := fresh "K" in brf K; try first [utrap_close K | utrap_cmp K | utrap_slt K | utrap_lin K];
  try clear K.
Local Ltac br_false_s := let K := fresh "K" in if_cases K; br_norm K; rewrite ?gdr_signed in K by lia;
  [exfalso; lia | clear K].

Section Fetch.
Variables (A lo : Z).
Variables (nxt pos fd path size want inp outp direct start eof past level strategy reset skip seek err msg : Z).
Variables (pad0 pad1 : list byte).

Local Notation head have mode how := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level
                                              strategy reset skip seek err msg pad0 pad1).

Hypothesis HA : 0 < A.
(** UBSan's alignment check on the state after the NULL test. *)
Local Ltac br_trap := let K := fresh "K" in if_cases K; br_norm K; [utrap_close K | clear K].
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : 0x3fae0 <= lo.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2^63.

(* gft_to_look: redone for the UBSan code in its own U4 file *)

(** gz_look returned [r]: -1 is passed on; 0 with [how] still LOOK (nothing was read) returns 0. *)
(* gft_after_look: redone for the UBSan code in its own U4 file *)

Lemma gdr_null : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt usegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_DIRECT) fc None m (seg_rom usegs)).
Proof using.
  intros. unfold GZ_DIRECT. zs. br_true. zs. apply evt_done. reflexivity.
Qed.

(** Not a fresh read state: gzdirect returns [direct]. *)
Lemma gdr_nolook : forall (have mode how : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  rw_cells usegs m A (head have mode how) ->
  - 2^31 <= mode < 2^31 -> (mode = GZ_READ -> - 2^31 <= how < 2^31) -> - 2^31 <= have < 2^31 ->
  - 2^31 <= direct < 2^31 ->
  (mode <> GZ_READ \/ how <> LOOK \/ have <> 0) ->
  evt usegs (fun ms' => exists a1 a2, ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (if direct =? 1 then 1 else 0)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_DIRECT) fc None m (seg_rom usegs)).
Proof using HA63 HA.
  intros until m. intros HAal GH Hm Hh Hv Hd HN.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_READ, LOOK in HN.
  unfold GZ_DIRECT. unfold GZ_STATE_SIZE in HA63. zs. br_false. do 2 zs. br_trap. do 4 zs.
  destruct (Z.eq_dec mode 7247) as [Em|Em].
  - specialize (Hh ltac:(unfold GZ_READ; exact Em)).
    br_false. do 2 zs. destruct (Z.eq_dec how 0) as [Eh|Eh].
    + br_false. do 2 zs. br_true. do 4 zs. apply evt_done. do 2 eexists. rewrite (gdr_res direct Hd). reflexivity.
    + br_true. do 4 zs. apply evt_done. do 2 eexists. rewrite (gdr_res direct Hd). reflexivity.
  - br_true. do 4 zs. apply evt_done. do 2 eexists. rewrite (gdr_res direct Hd). reflexivity.
Qed.

Lemma gdr_to_look : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head 0 GZ_READ LOOK) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR (wz PC_GDR_LOOK) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz A) s1 (wz A) a1 a2 a3 a4 a5 a6 a7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_LOOK) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
               /\ stk usegs m' lo (bv_unsigned sp + -16)
               /\ rw_cells usegs m' A (head 0 GZ_READ LOOK)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_DIRECT) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros HAal STK LO1 SP63 GH MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_READ, LOOK in GH.
  unfold GZ_DIRECT. carve_frame 16%nat STK.
  zs. br_false. do 2 zs. br_trap. do 4 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 5 zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head, GZ_READ, LOOK; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** 1.4: gz_look returned with x.have still 0: the inlined gz_skip_have stores the same x.have, x.next, x.pos and
    skip (n = 0), the frame pops, and gzdirect returns direct == 1. *)
Lemma gdr_after_look0 : forall (mode how : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -16) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head 0 mode how) -> 0 <= skip < 2^63 -> - 2^31 <= direct < 2^31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (if direct =? 1 then 1 else 0)) a1 a2 a3 a4 a5 a6 a7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(A, A + 136)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp)
               /\ rw_cells usegs m' A (head 0 mode how))
    (MS (mkR (wz PC_GDR_LOOK) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz A) s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GDR_LOOK) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros FR STK LO1 SP63 GH Hsk Hd MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GDR_LOOK. do 7 zs. release_frame FR STK (bv_unsigned sp). zs. br_false_s. zs.
  do 7 zs. ubrx. do 4 zs. ubrx. do 6 zs. ubrx. do 5 zs. ubrx. zs. do 4 zs.
  rewrite ?Z.sub_0_r, ?Z.add_0_r, ?Z.add_0_l in GH.
  apply evt_done. do 15 eexists. split; [rewrite (gdr_res direct Hd); reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold gz_head; exact GH.
Qed.

End Fetch.
