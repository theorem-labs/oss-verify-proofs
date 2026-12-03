(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_qcbrec.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 1009 of its 1037 lines of code are new or changed and 632 lines of the source are left out. *)
(** * GzU.UGzPutc — U4, gzputc's contract on gzio_fuzzer's UBSan image ([usegs]), from GzC2W.PGzPutc
    (c2)

    gzputc (UBSan 0x1de58) does what the plain build's does: NULL, a non-writing handle and an error return -1; a
    pending seek runs gz_zero (its error returns -1); then, when [in] is allocated and has room after the pending
    input, the byte goes into [in] directly (next_in set to [in] when nothing is pending) and comes back as
    [c & 0xff]; otherwise gz_write(state, &byte, 1) from a byte in the frame, and [c & 0xff] if it wrote it, else -1.
    The UBSan build differs in shape: the 32-byte frame (ra, s0, s1: [PGzFlush.w2_at]'s) is made first, so the
    early returns go through 0x1de90; the handle's alignment is checked after the NULL test; [next_in + avail_in]
    and [in + have] are checked (no wrap, not NULL), and [x.pos + 1] for signed overflow.  The callees: gz_zero by
    [GzContracts.gz_zero_stmt], gz_write by [GzContracts.gz_write_stmt], at [usegs]; the caller's world by
    [GzEnvLaws.env_laws]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall GzKeep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import GzVFrame GzVLists PGzPrintf PGzVprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC2W Require Import C2WStmts C2WErr14 PGzFlush PGzPuts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGzPrintf UGzVprintf UGzFlush UGzPuts.
Import ListNotations.
Open Scope Z_scope.

(* UBSan's checks, as GzU/UGzVprintf closes them: nullness ([snez] / [seqz] of two pointers, [xor]ed), a wrap
   ([add], then [bltu]), and a signed overflow ([blt]), each from the handle's ranges *)
Local Ltac utrap_cmp K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].
Local Ltac upre K :=
  unfold POS_MAX in *; rewrite ?land_ones64_u, ?land_ones32_u in K; rewrite ?zb_lxor_ones in K by lia.
Local Ltac utrap_slt K := exfalso; upre K; slt_norm K; lia.
Local Ltac utrap_lin K := exfalso; upre K; lia.
(* [blt] on two signed words (x.pos + 1 against x.pos) *)
Lemma signed_wz_u : forall z, - 2 ^ 63 <= z < 2 ^ 63 -> bv_signed (Z_to_bv 64 z) = z.
Proof.
  intros z Hz. rewrite Z_to_bv_signed. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64 / 2) with (2 ^ 63). lia.
Qed.
Local Ltac utrap_sgn K := exfalso; unfold POS_MAX in *; rewrite !signed_wz_u in K by lia; lia.
Local Ltac ubrx K := brf K; try first [utrap_close K | utrap_cmp K | utrap_slt K | utrap_lin K | utrap_sgn K].

(* a branch condition on small values, as zify_cond leaves it, for lia *)
Local Ltac kclean K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia);
  repeat (rewrite Z.mod_small in K by lia).

(* sb of a register: the stored byte as a cell *)
Local Ltac cell_of_bytes bs ::=
  lazymatch bs with
  | le8 ?v => constr:(C8 v)
  | le4 ?v => constr:(C4 v)
  | le2 ?v => constr:(C2 v)
  | [?b] => constr:(C1 b)
  | le1 (zxb ?b) => constr:(C1 b)
  | le1 ?v => constr:(C1 (Z_to_bv 8 (bv_unsigned v)))
  end.

(** The low byte of a C int's word. *)
Lemma low8_gzw_c2w : forall v, bv_unsigned (gzw v) mod 2 ^ 8 = Z.land v 255.
Proof.
  intros v. rewrite gzw_wz, unsigned_lit_wrap. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite (Z.mod_eq v (2 ^ 64)) by lia.
  replace (v - 2 ^ 64 * (v / 2 ^ 64)) with (v + (- (2 ^ 56 * (v / 2 ^ 64))) * 2 ^ 8) by lia.
  apply Z_mod_plus_full.
Qed.

(** The byte [sb] stores of a C int's word. *)
Lemma byte_gzw_c2w : forall v, Z_to_bv 8 (bv_unsigned (gzw v)) = Z_to_bv 8 (Z.land v 255).
Proof.
  intros v. apply Z_to_bv8_mod. rewrite low8_gzw_c2w. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite Z.mod_mod by lia. reflexivity.
Qed.

(** zext.b of a C int's word. *)
Lemma zextb_gzw_c2w : forall v, Z.land (bv_unsigned (gzw v)) 255 = Z.land v 255.
Proof.
  intros v. rewrite <- (low8_gzw_c2w v). change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma land255_range_c2w : forall v, 0 <= Z.land v 255 < 256.
Proof.
  intros v. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound v (2 ^ 8)). lia.
Qed.

Lemma rw_cells_app_elim_c2w : forall (m : word -> option byte) A cs1 cs2,
  rw_cells usegs m A (cs1 ++ cs2) ->
  rw_cells usegs m A cs1 /\ rw_cells usegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 [[W B] (HA & HN & HW)].
  apply cells_wf_app in W as [W1 W2].
  rewrite cells_bytes_app in B. apply bytes_at_app in B as [B1 B2].
  rewrite cells_size_app in HN, HW.
  pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
  split.
  - split; [split; assumption|]. split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
  - split; [split; assumption|]. split; [lia|]. split; [lia|]. intros i Hi.
    replace (A + Z.of_nat (cells_size cs1) + i)%Z with (A + (Z.of_nat (cells_size cs1) + i))%Z by lia.
    apply HW. lia.
Qed.

Section PC.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
(* the byte gz_write takes lies in gzputc's frame, so its end below 2^63 comes from the stack pointer's bound *)
Hypothesis L_sp : law_sp_bound env.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis Hzrd_keep : zrd_keep_law usegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law usegs addr zri iblocks.
Hypothesis ERR : gz_error_stmt2 usegs gops gzio_pc_u stack_of addr env frame.
Hypothesis Hzero : gz_zero_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame wr_ok.
Hypothesis Hwrite : gz_write_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
Hypothesis Hstk_err : 32 + stack_of FGz_error <= stack_of FGzputc.
Hypothesis Hstk_zero : 32 + stack_of FGz_zero <= stack_of FGzputc.
Hypothesis Hstk_write : 32 + stack_of FGz_write <= stack_of FGzputc.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.

Local Notation gzf' := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation w2_own := (w2_own_step addr env frame client Hlaws).
Local Notation w2_call := (w2_call_step addr env frame client Hlaws).

(** [PGzFlush.w_ok] with the position grown by at most [k]: what gzputc gives back. *)
Definition wk_ok (g0 g' : G) (k : Z) : Prop :=
  api_ok (Some g') /\ g_mode g' = g_mode g0 /\ g_mode g0 = GZ_WRITE /\ g_fd g' = g_fd g0
  /\ gz_used g' <= gz_used g0 + k /\ x_pos (g_x g0) <= x_pos (g_x g').

Lemma w_ok_wk : forall (g0 g' : G), w_ok g0 g' -> wk_ok g0 g' 1.
Proof using.
  intros g0 g' (Hapi & Emd & Hmw & Efd & Hu & Hx). split; [exact Hapi|]. split; [exact Emd|]. split; [exact Hmw|].
  split; [exact Efd|]. split; lia.
Qed.

(** gzputc's post, for the entry's registers and world. *)
Definition pc_Q (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) : option G * Z -> St -> machine_state -> Prop :=
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
    (fun r => owned dblocks iblocks (fst r))
    (res_api usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some g0) 1 file).

(** Inside the frame at [pc] ([PGzFlush.w2_at]'s 32 bytes saving ra, s0 and s1): [Rr] what the code point needs
    of a0..a4, [Hw] of the handle [g']; s2..s11 as at entry; the world framed from the entry's, memory at and
    above the entry sp unchanged. *)
Definition pc_at (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (pc : Z) (Rr : word -> word -> word -> word -> word -> word -> word -> Prop) (Hw : G -> Prop) (g' : G) (s' : St)
    (ms' : machine_state) : Prop :=
  exists (ra' t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
         (m' : mem) (jk : list byte),
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (Z_to_bv 64 pc) fc' None m' (seg_rom usegs)
    /\ Rr r8 r9 a0 a1 a2 a3 a4 /\ frm0 fc'
    /\ env c s' m' (owned dblocks iblocks (Some g')) (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo
    /\ frame c s s' m m' sp []
    /\ rw_cells usegs m' (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra]
    /\ gzf' s' m' file (Some g') /\ Hw g'
    /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m x).

Lemma pc_at_mono : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file pc Rr
                          (Hw Hw' : G -> Prop) g' s' ms',
  (Hw g' -> Hw' g') ->
  pc_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file pc Rr Hw g' s' ms' ->
  pc_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file pc Rr Hw' g' s' ms'.
Proof using.
  intros until ms'. intros Himp H.
  destruct H as (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 &
                 F' & fc' & m' & jk & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  exists x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, F', fc', m', jk.
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj (Himp H8) H9)))))))).
Qed.

(** 0x1de90 (the value in a2, [mv a0, a2]): restore, return it with the handle [g']. *)
Lemma pc_exit : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (O0 : list (ptr * Z)) g0 v g'
                       s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 32 -> 0 <= lo -> in_int v ->
  pc_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file 0x1e594
        (fun _ _ _ _ a2 _ _ => a2 = gzw v) (fun g' => wk_ok g0 g' 1) g' s' ms' ->
  evt usegs (pc_Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 (Some g', v) s') ms'.
Proof using Hlaws client.
  intros until ms'. intros Henv Hlo Hlo0 Hv H.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
                 F' & fc' & m' & jk & -> & Ha2 & Hfc & Henv' & Hfr & FR & Hf & Hw & Hab).
  subst a2.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  do 6 zstep.
  apply evt_done. unfold pc_Q, gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|].
  split.
  { eapply (Lpop c s' m' _ sp _ tp lo s m _ Henv' Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
      change (Z.of_nat 32) with 32 in Hs2. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  split; [exact Hfr|]. split; [apply keeps_nil|].
  destruct Hw as (Hapi & Emd & Hmd & Efd & Hused & Hxp).
  pose proof (proj1 (proj2 Hf g' eq_refl)) as Hk. unfold gz_ok in Hk.
  split; [split; [reflexivity | exact Hf]|].
  split; [cbn [snd]; unfold in_int in *; lia|].
  split; [|exact Hapi].
  split; [intros E; discriminate|]. intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Emd|]. split; [exact Efd|]. lia.
Qed.

(** 0x1dfa8 (the value in a0, gz_write's branch): restore, return it with the handle [g']. *)
Lemma pc_exit2 : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (O0 : list (ptr * Z)) g0 v g'
                        s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 32 -> 0 <= lo -> in_int v ->
  pc_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file 0x1e5d4
        (fun _ _ a0 _ _ _ _ => a0 = gzw v) (fun g' => wk_ok g0 g' 1) g' s' ms' ->
  evt usegs (pc_Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 (Some g', v) s') ms'.
Proof using Hlaws client.
  intros until ms'. intros Henv Hlo Hlo0 Hv H.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
                 F' & fc' & m' & jk & -> & Ha0 & Hfc & Henv' & Hfr & FR & Hf & Hw & Hab).
  subst a0.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  do 5 zstep.
  apply evt_done. unfold pc_Q, gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|].
  split.
  { eapply (Lpop c s' m' _ sp _ tp lo s m _ Henv' Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
      change (Z.of_nat 32) with 32 in Hs2. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  split; [exact Hfr|]. split; [apply keeps_nil|].
  destruct Hw as (Hapi & Emd & Hmd & Efd & Hused & Hxp).
  pose proof (proj1 (proj2 Hf g' eq_refl)) as Hk. unfold gz_ok in Hk.
  split; [split; [reflexivity | exact Hf]|].
  split; [cbn [snd]; unfold in_int in *; lia|].
  split; [|exact Hapi].
  split; [intros E; discriminate|]. intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Emd|]. split; [exact Efd|]. lia.
Qed.

(** A write in the frame's own bytes [sp - 32, sp): [env] at the frame's sp kept (popped to the entry sp, pushed
    again), the client framed from the entry, the handle kept, memory at and above the entry sp unchanged. *)
Lemma pc_frame_write : forall c s s' (m0 m m' : mem) (O0 : list (ptr * Z)) (g : G) (sp tp : word) lo file s00 m00,
  env c s' m (owned dblocks iblocks (Some g)) (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo ->
  env c s00 m00 O0 sp tp lo -> frame c s s' m0 m sp [] ->
  stk usegs m (bv_unsigned sp + -32) (bv_unsigned sp) ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  gzf' s' m file (Some g) -> src_ok g ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32 -> lo <= bv_unsigned sp - 32 ->
  munch [(lo, bv_unsigned sp)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  env c s' m' (owned dblocks iblocks (Some g)) (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo
  /\ frame c s s' m0 m' sp [] /\ gzf' s' m' file (Some g)
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof using Hzri_frame Hzrd_frame Hlaws client.
  intros until m00. intros Henv Henv0 Hfr ST Hab Hf Hsrc Esp Hlo MU WM MI.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  assert (Henv1 : env c s' m (owned dblocks iblocks (Some g)) sp tp lo).
  { eapply (Lpop c s' m _ sp _ tp lo s00 m00 O0 Henv Henv0); rewrite Esp; [lia | exact ST]. }
  split.
  { eapply (Lpush c s' m m' _ sp _ tp lo Henv1).
    - rewrite Esp. lia.
    - eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [Hx1 _]. split; [exact Hx1 | exact I].
    - exact WM.
    - exact MI. }
  split; [eapply Ltrans; [exact Hfr | eapply (Lloc c s' m m' sp [] lo); [exact MU | exact WM | do 3 eexists; split; [eassumption| lia]]]|].
  split.
  { eapply (gzf_frame_src addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame);
      [exact Hf | intros g' E; injection E as <-; exact Hsrc | exact MU | exact WM
      | apply stack_disj_c3; exact (Lssep _ _ _ _ _ _ _ Henv1)]. }
  intros x Hx. rewrite <- (Hab x Hx). apply MU. cbn. split; [lia | exact I].
Qed.

(** 0x17c34 (the handle in a0, the int in a1): the byte into the frame (sp + 7), gz_write(state, &byte, 1), and
    [c & 0xff] if it wrote it, else -1. *)
Lemma pc_slow : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (O0 : list (ptr * Z))
                       g0 g1 ch st ms,
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - stack_of FGzputc -> 0 <= lo -> bv_unsigned sp mod 16 = 0 ->
  gz_room (Some g0) 1 -> wr_ok st (g_fd g1) ->
  pc_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file 0x1e5ac
        (fun _ _ a0 a1 _ _ _ => a0 = Z_to_bv 64 file /\ a1 = gzw ch) (w_ok g0) g1 st ms ->
  implM usegs (gbind gops (gz_write gops gfuel g1 [Z.land ch 255] 1)
                 (fun r => let '(g2, put) := r in gret gops (Some g2, if put =? 1 then Z.land ch 255 else -1)))
        st (pc_Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0) ms.
Proof using Hstk_nn Hstk_write Hwrite Hzri_frame Hzrd_frame L_sp Hlaws client gbind_mbind gret_mret.
  intros until ms. intros Henv Hlo Hlo0 Hsp Hroom Hwok HJ.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGz_write) as Hsn_w. pose proof (Hstk_nn FGzputc) as Hsn_p.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  destruct HJ as (ra1 & u0 & u1 & u2 & r8 & r9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
                  F1 & fc1 & m1 & jk & -> & (Eb0 & Eb1) & Hfc1 & Henv1 & Hfr1 & FR1 & Hf1 & Hw1 & Hab1).
  subst b0 b1.
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof Hw1 as (Hapi1 & Emd1 & Hmw & Efd1 & Hused1 & Hxw1).
  destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
  assert (Hmw1 : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw).
  destruct (Hwa1 Hmw1) as (Hfresh1 & Hroom1 & Hsi1 & Hmsg1 & Hout1 & Hflat1 & Hsw1).
  pose proof (stk_of_rw_cells usegs _ _ _ FR1) as ST1. cbn [cells_size csize Nat.add Z.of_nat] in ST1.
  change (Z.of_nat 32) with 32 in ST1. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in ST1 by lia.
  pose proof (keep_intro _ Hf1) as Kf1. pose proof (keep_intro _ Hab1) as KHab1. pose proof (keep_intro _ ST1) as KST1.
  clear Hf1 Hab1 ST1.
  (* sb a1,7(sp): the byte into the frame *)
  apply (rw_cells_split_CB usegs _ _ [] 8 jk [C8 s1; C8 s0; C8 ra] [7; 1]%nat) in FR1; [| reflexivity].
  cbn [mk_CB_cells app] in FR1.
  unfold implM. apply impl_from_evt.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(lo, bv_unsigned sp)] mm) as MUf; pose proof (wmono_refl usegs mm) as WMf end.
  zstep.
  unfold keep in Kf1, KHab1, KST1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (pc_frame_write c s st m m1 mm O0 g1 sp tp lo file s m Henv1 Henv Hfr1 KST1 KHab1 Kf1 Hsrc1 Esp Hlo32
                MUf WMf Hmi1) as (Henv2 & Hfr2 & Hf2 & Hab2)
  end.
  clear MUf WMf.
  lazymatch goal with FR : rw_cells _ ?mm (bv_unsigned sp + -32) (CB 7 ?j7 :: C1 ?b :: ?rest) |- _ =>
    pose proof (rw_cells_app_elim_c2w mm _ [CB 7 j7] (C1 b :: rest) FR) as [_ HB];
    cbn [cells_size csize Nat.add] in HB; change (Z.of_nat 7) with 7 in HB;
    pose proof (rw_cells_bytes_at usegs _ _ _ (rw_cells_prefix usegs mm _ [C1 b] rest HB)) as HBy;
    cbn [cells_bytes cbytes app] in HBy;
    pose proof (rw_cells_merge usegs mm _ [] [CB 7 j7; C1 b] rest FR) as FR2;
    cbn [cells_size csize Nat.add cells_bytes cbytes app] in FR2; clear FR HB
  end.
  rewrite byte_gzw_c2w in HBy.
  (* gz_write(state, sp + 7, 1) *)
  do 4 zstep. ileave.
  rewrite gbind_mbind. eapply implM_bind.
  { pose proof (Hwrite g1 file (bv_unsigned sp + -32 + 7) 1 [Z.land ch 255]) as HW.
    unfold gz_contract, call_contract in HW. cbn [gzio_pc_u] in HW.
    eapply HW.
    - lia.
    - reflexivity.
    - apply Forall_cons; [| apply Forall_nil]. pose proof (land255_range_c2w ch). lia.
    - exact Hmw1.
    - intros g' E. injection E as <-. pose proof (Hroom g0 eq_refl) as Hr. unfold gz_used in Hused1. lia.
    - exact Hfresh1.
    - exact Hmsg1.
    - exact Hout1.
    - exact Hsrc1.
    - exact Hroom1.
    - exact Henv2.
    - split; [split; [exact Hf2 | reflexivity] |].
      split; [exact HBy|].
      split; [f_equal; lia|].
      split; [reflexivity|]. split; [rewrite Esp; lia|]. split; [exact Hwok|].
      pose proof (L_sp _ _ _ _ _ _ _ Henv) as Hsp62. split; lia.
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc1. }
  intros [g2 put] st2 ms2 Hpost.
  destruct Hpost as (w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & fc4 & m4 & Ems &
                     Hfc4 & Henv4 & Hfr5 & Hkp4 & HR4).
  subst ms2. destruct HR4 as (((Hd0 & Hf4) & Hfresh4 & Hmsg4 & Hout4) & Hwb4 & Hused4 & Hr01 & Hdir4 & Hxp4 & Hfl4).
  cbn [fst snd] in *.
  replace (ret_pc (Z_to_bv 64 124352)) with (Z_to_bv 64 124352) by (apply bv_eq; vm_compute; reflexivity).
  destruct (w2_call c s st st2 m _ m4 sp _ ra s0 s1 Hfr2 Hfr5 FR2 Hab2 Esp) as (Hfr6 & FR6 & Hab6).
  rewrite gzw_wz in Hd0. subst d0.
  destruct Hwb4 as (Emd4 & Efd4 & Hsr4 & Hsi4 & Hsw4). destruct (Hsr4 Hsrc1 Hroom1) as [Hsrc4 Hroom4].
  assert (Hw4 : wk_ok g0 g2 1).
  { split; [apply api_of_w; [rewrite Emd4; exact Hmw1 | exact Hfresh4 | exact Hmsg4 | exact Hout4 | exact Hsrc4
                            | exact Hroom4 | exact (Hfl4 Hflat1) | exact (Hsi4 Hsi1) | exact (Hsw4 Hsw1)]|].
    split; [rewrite Emd4; exact Emd1|]. split; [exact Hmw|]. split; [rewrite Efd4; exact Efd1|]. split; lia. }
  cbv beta iota. rewrite gret_mret.
  unfold implM. apply impl_from_evt.
  pose proof (land255_range_c2w ch) as Hc8.
  destruct Hr01 as [Er|Er]; subst put.
  - (* nothing written: (0 - 1 == 0) - 1 | c, -1 *)
    do 5 zstep.
    lazymatch goal with |- context [Z_to_bv 64 (Z.lor ?a ?b)] =>
      let a' := eval vm_compute in a in change a with a';
      replace (Z_to_bv 64 (Z.lor a' b)) with (gzw (-1))
        by (rewrite (gzw_wz (-1)); apply Z_to_bv_eqm; change a' with (Z.ones 64);
            rewrite lor_ones64_c2w by (rewrite zextb_gzw_c2w; lia); reflexivity)
    end.
    ileave. change (0 =? 1) with false. cbv iota. apply implM_ret.
    apply (pc_exit2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file O0 g0 (-1) g2 st2 _ Henv Hlo32 Hlo0).
    + unfold in_int. lia.
    + unfold pc_at. do 22 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hfc4|].
      split; [exact Henv4|]. split; [exact Hfr6|]. split; [exact FR6|]. split; [exact Hf4|]. split; [exact Hw4|].
      exact Hab6.
  - (* written: (1 - 1 == 0) - 1 | c, c & 0xff *)
    do 5 zstep.
    lazymatch goal with |- context [Z_to_bv 64 (Z.lor ?a ?b)] =>
      let a' := eval vm_compute in a in change a with a';
      replace (Z_to_bv 64 (Z.lor a' b)) with (gzw (Z.land ch 255))
        by (rewrite (gzw_wz (Z.land ch 255)), Z.lor_0_l, zextb_gzw_c2w; reflexivity)
    end.
    ileave. change (1 =? 1) with true. cbv iota. apply implM_ret.
    apply (pc_exit2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file O0 g0 (Z.land ch 255) g2 st2 _
             Henv Hlo32 Hlo0).
    + unfold in_int. lia.
    + unfold pc_at. do 22 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hfc4|].
      split; [exact Henv4|]. split; [exact Hfr6|]. split; [exact FR6|]. split; [exact Hf4|]. split; [exact Hw4|].
      exact Hab6.
Qed.

(** 0x1df20 (the handle in a0, the int in a1, [in] in a3, [in + have] in a4, [have] below [size], next_in at
    [in + in_off]): the byte into [in] at [have] (UBSan checks [in + have]: no wrap, not NULL), [avail_in] and [x.pos]
    up by one (x.pos checked for signed overflow); return [c & 0xff]. *)
Lemma pc_fast : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (O0 : list (ptr * Z))
                       g0 g2 ch st ms,
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 32 -> 0 <= lo -> gz_room (Some g0) 1 ->
  g_size g2 <> 0 -> (exists off, s_src (g_strm g2) = SrcIn off) -> 0 <= in_off g2 ->
  in_off g2 + s_ain (g_strm g2) < g_size g2 -> (s_ain (g_strm g2) = 0 -> in_off g2 = 0) ->
  pc_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file 0x1e548
        (fun _ _ a0 a1 _ a3 a4 => a0 = Z_to_bv 64 file /\ a1 = gzw ch /\ a3 = Z_to_bv 64 (in_addr addr g2)
                              /\ a4 = Z_to_bv 64 (in_addr addr g2 + (in_off g2 + s_ain (g_strm g2))))
        (w_ok g0) g2 st ms ->
  ni_at addr file g2 ms ->
  evt usegs (pc_Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0
               (Some (set_pos (x_pos (g_x g2) + 1)
                        (set_ain (s_ain (g_strm g2) + 1)
                           (set_inb (lset1 (b_data (g_in g2)) (in_off g2 + s_ain (g_strm g2)) (Z.land ch 255)) g2))),
                Z.land ch 255) st) ms.
Proof using Hzri_frame Hzrd_frame Hlaws client.
  intros until ms. intros Henv Hlo Hlo0 Hroom Hsz [off Eoff] Hoff0 Hhave Hz0 HJ Hni.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  destruct HJ as (ra1 & u0 & u1 & u2 & r8 & r9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
                  F1 & fc1 & m1 & jk & -> & (Eb0 & Eb1 & Eb3 & Eb4) & Hfc1 & Henv1 & Hfr1 & FR1 & Hf1 & Hw1 & Hab1).
  subst b0 b1 b3 b4.
  unfold ni_at in Hni. cbn [ms_mem MS] in Hni.
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof Hw1 as (Hapi1 & Emd1 & Hmw & Efd1 & Hused1 & Hxw1).
  destruct (Hapi1 g2 eq_refl) as (Hsrc2 & Hwa2 & _).
  assert (Hmw2 : g_mode g2 = GZ_WRITE) by (rewrite Emd1; exact Hmw).
  destruct (Hwa2 Hmw2) as (Hfresh2 & Hroom2 & Hsi2 & Hmsg2 & Hout2 & Hflat2 & Hsw2).
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] Hok1]. destruct (Hok1 g2 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof Hfields1 as Hfd1. destruct Hfd1 as (Hfin1 & _).
  destruct (Hfin1 Hsz) as (pin & Epin & Einp).
  assert (Hdl : zlen (b_data (g_in g2)) = 2 * g_size g2) by (rewrite (Hinlen Hsz), Hmw2; reflexivity).
  assert (Eia : in_addr addr g2 = inp1) by (unfold in_addr; rewrite Epin; symmetry; exact Einp).
  assert (Hoff : in_off g2 = off) by (unfold in_off; rewrite Eoff; reflexivity).
  rewrite Eia in Hni |- *.
  unfold gz_head in Hhead1. unfold zs_head, GZ_OFF_STRM in Hzs1.
  (* next_in is [in + in_off] *)
  pose proof (rw_cells_C8_same_c3 m1 (file + 136) _ _ _ Hzs1 Hni) as Eni. rewrite Eni in Hzs1. clear Hni.
  (* [in] apart from the state block, and its range *)
  assert (Hsep_in : file + 248 <= inp1 \/ inp1 + 2 * g_size g2 <= file).
  { pose proof Hdisj1 as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin) in D.
    cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
    rewrite <- Hfile1, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
  assert (Hin_rng : 0 < inp1 /\ inp1 + 2 * g_size g2 < 2 ^ 63).
  { pose proof Hrng1 as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin) in R.
    cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
    rewrite <- Einp, Hdl in R. lia. }
  (* [in] around [have]: the byte at [have] as a cell *)
  pose proof Hmem1 as Hm. destruct Hm as (Hin & _). specialize (Hin Hsz).
  rewrite (split3_c3 (b_data (g_in g2)) (in_off g2 + s_ain (g_strm g2)) 1) in Hin by lia.
  rewrite !gz_bytes_app_c3 in Hin.
  apply u8arr_app_c3 in Hin. destruct Hin as [HA Hin].
  rewrite gz_bytes_length_c3, length_firstn in Hin.
  replace (inp1 + Z.of_nat (Init.Nat.min (Z.to_nat (in_off g2 + s_ain (g_strm g2))) (length (b_data (g_in g2)))))
    with (inp1 + (in_off g2 + s_ain (g_strm g2))) in Hin by (unfold zlen in Hdl; lia).
  rewrite lsub1_c3 in Hin by lia.
  apply u8arr_app_c3 in Hin. destruct Hin as [HB HC].
  rewrite gz_bytes_length_c3 in HC. cbn [length] in HC. change (Z.of_nat 1) with 1 in HC.
  cbn [gz_bytes map] in HB. apply rw_C1_of_u8arr_c3 in HB.
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1. pose proof (keep_intro _ FR1) as KFR1. pose proof (keep_intro _ Hab1) as KHab1.
  pose proof (keep_intro _ Hf1) as KHf1. pose proof (keep_intro _ HA) as KHA. pose proof (keep_intro _ HC) as KHC.
  clear Hfields1 Hmem1 Hz1 FR1 Hab1 Hf1 HA HC.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(inp1 + (in_off g2 + s_ain (g_strm g2)), inp1 + (in_off g2 + s_ain (g_strm g2)) + 1);
                            (file, file + 184)] mm) as MUb;
    pose proof (wmono_refl usegs mm) as WMb end.
  pose proof Hdl as Hdl'. unfold zlen in Hdl'.
  assert (Hpos1 : x_pos (g_x g2) + 1 <= POS_MAX).
  { pose proof (Hroom g0 eq_refl) as Hr. pose proof Hused1 as Hu. unfold gz_used in Hu.
    destruct (g_seek g2 =? 0); lia. }
  (* in + (unsigned)(next_in + avail_in - in) *)
  do 4 zstep.
  replace (Z.land (inp1 + (in_off g2 + s_ain (g_strm g2)) - inp1) 4294967295) with (in_off g2 + s_ain (g_strm g2))
    by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; lia).
  (* sb a1,0(a2): in[have] = c (the address as one atom, so that the byte's cell is found at offset 0) *)
  set (Ab := inp1 + (in_off g2 + s_ain (g_strm g2))) in *.
  assert (EAb : Ab = inp1 + (in_off g2 + s_ain (g_strm g2))) by reflexivity.
  clearbody Ab.
  (* UBSan: in + have neither wraps nor is NULL, and in is not NULL *)
  zstep. ubrx KT1. zstep. zstep. zstep. zstep. ubrx KT2. zstep. ubrx KT3.
  zstep.
  (* avail_in + 1, x.pos + 1 (UBSan: no signed overflow); c & 0xff *)
  zstep. rewrite sx32_wz by lia.
  do 4 zstep. zstep. ubrx KP. zstep. zstep.
  subst Ab.
  replace (Z_to_bv 64 (Z.land (bv_unsigned (gzw ch)) 255)) with (gzw (Z.land ch 255))
    by (rewrite (gzw_wz (Z.land ch 255)), zextb_gzw_c2w; reflexivity).
  set (g3 := set_pos (x_pos (g_x g2) + 1) (set_ain (s_ain (g_strm g2) + 1)
               (set_inb (lset1 (b_data (g_in g2)) (in_off g2 + s_ain (g_strm g2)) (Z.land ch 255)) g2))).
  assert (Zl : zlen (lset1 (b_data (g_in g2)) (in_off g2 + s_ain (g_strm g2)) (Z.land ch 255)) = zlen (b_data (g_in g2)))
    by (apply zlen_lset1_c3; lia).
  unfold keep in KHA, KHC, Kfields1, Kmem1, Kz1, KFR1, KHab1, KHf1.
  lazymatch goal with HB' : rw_cells _ ?mm (inp1 + (in_off g2 + s_ain (g_strm g2))) [C1 ?b] |- _ =>
    pose proof (u8arr_of_C1_c3 _ _ _ HB') as HB2 end.
  rewrite byte_gzw_c2w in HB2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (HinAll : u8arr usegs mm inp1
                       (gz_bytes (lset1 (b_data (g_in g2)) (in_off g2 + s_ain (g_strm g2)) (Z.land ch 255))))
  end.
  { rewrite lset1_split_c3 by lia. rewrite !gz_bytes_app_c3.
    apply (proj2 (u8arr_app_c3 usegs _ _ _ _)). split.
    - eapply u8arr_transport; [exact KHA | exact MUb | exact WMb |]. rewrite gz_bytes_length_c3, length_firstn.
      cbn. split; [lia | split; [lia | exact I]].
    - rewrite gz_bytes_length_c3, length_firstn.
      replace (inp1 + Z.of_nat (Init.Nat.min (Z.to_nat (in_off g2 + s_ain (g_strm g2))) (length (b_data (g_in g2)))))
        with (inp1 + (in_off g2 + s_ain (g_strm g2))) by lia.
      apply (proj2 (u8arr_app_c3 usegs _ _ _ _)). split; [exact HB2|].
      change (Z.of_nat (length (gz_bytes [Z.land ch 255]))) with 1.
      eapply u8arr_transport; [exact KHC | exact MUb | exact WMb |]. rewrite gz_bytes_length_c3, length_skipn.
      cbn. split; [lia | split; [lia | exact I]]. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hrel3 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm (addr (g_self g2)) g3)
  end.
  { eapply (gz_rel_hzin_c3 usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
              m1 _ g2 g3 nxt1 inp1 outp1 start1 skip1 ni1 (inp1 + in_off g2) no1 ti1 to1 how1 eof1 past1 rst1 ao1
              pad01 pad11 p11 p21 nxt1 start1 skip1 no1 how1 eof1 past1 rst1 ao1).
    - exact Hsz.
    - exact Kfields1.
    - exact Kmem1.
    - rewrite <- Hfile1. exact Kz1.
    - exact Hdisj1.
    - exact Hrng1.
    - rewrite <- Hfile1. eapply munch_weaken; [| exact MUb]. intros x Hx. cbn in Hx |- *.
      unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx. destruct Hx as [Hx1 [Hx2 _]].
      split; [lia | split; [lia | exact I]].
    - exact WMb.
    - rewrite <- Hfile1. unfold gz_head. exact Hhead1.
    - rewrite <- Hfile1. unfold zs_head, GZ_OFF_STRM. exact Hzs1.
    - destruct Kfields1 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
      refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8 _)))))))).
      + intros _. change (s_src (g_strm g3)) with (s_src (g_strm g2)). rewrite Eoff. cbv beta iota.
        rewrite Hoff. reflexivity.
      + intros _. split.
        * intros _. change (s_src (g_strm g3)) with (s_src (g_strm g2)). rewrite Eoff. left.
          split; [rewrite Hoff; reflexivity|].
          change (b_data (g_in g3)) with (lset1 (b_data (g_in g2)) (in_off g2 + s_ain (g_strm g2)) (Z.land ch 255)).
          rewrite Zl. unfold zlen in *. lia.
        * intros E. exfalso. exact (Hsz E).
    - exact HinAll.
    - intros _. exists off. split; [exact Eoff|]. change (s_ain (g_strm g3)) with (s_ain (g_strm g2) + 1).
      change (b_data (g_in g3)) with (lset1 (b_data (g_in g2)) (in_off g2 + s_ain (g_strm g2)) (Z.land ch 255)).
      rewrite Zl. lia.
    - reflexivity.
    - reflexivity.
    - exact Zl.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hf3 : gzf' st mm file (Some g3)) end.
  { split; [split; [exact Hfile1 | rewrite Hfile1; exact Hrel3] |].
    intros g' E. injection E as E. subst g'.
    split; [|split; [exact Hnz1 | exact Hhi1]].
    apply gz_ok_pos_c3; [|lia]. apply gz_ok_ain_c3; [|lia]. apply gz_ok_set_inb_c3; [exact Hgok1 | exact Zl]. }
  assert (Eown : owned dblocks iblocks (Some g3) = owned dblocks iblocks (Some g2)).
  { unfold g3. rewrite <- (owned_set_inb_c3 dblocks iblocks g2 _ Zl). reflexivity. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (w2_own c s st m m1 mm (owned dblocks iblocks (Some g2)) sp tp lo
                [(inp1 + (in_off g2 + s_ain (g_strm g2)), inp1 + (in_off g2 + s_ain (g_strm g2)) + 1); (file, file + 184)]
                jk ra s0 s1 Henv1 Hfr1 KFR1 KHab1 Esp MUb) as (Henv2 & Hfr2 & FR2 & Hab2);
    [ intros x Hx; cbn [owned gz_allocs fp_of map fst snd outside] in Hx; destruct Hx as [Hx1 Hx];
      rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin) in Hx; cbn [map fst snd outside] in Hx;
      destruct Hx as [Hx2 _]; rewrite <- Hfile1 in Hx1; rewrite <- Einp in Hx2; unfold GZ_STATE_SIZE in Hx1;
      cbn; split; [lia | split; [lia | exact I]]
    | exact WMb | assumption | ]
  end.
  apply (pc_exit ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file O0 g0 (Z.land ch 255) g3 st _
           Henv Hlo Hlo0).
  - unfold in_int. pose proof (land255_range_c2w ch). lia.
  - unfold pc_at. do 22 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hfc1|].
    split; [rewrite Eown; exact Henv2|]. split; [exact Hfr2|]. split; [exact FR2|]. split; [exact Hf3|].
    split; [|exact Hab2].
    split.
    { apply api_of_w.
      - exact Hmw2.
      - split; [intros E; exfalso; exact (Hsz E) | exact (proj2 Hfresh2)].
      - exact Hmsg2.
      - exact Hout2.
      - intros _. exists off. exact Eoff.
      - intros _ _. change (in_off g3) with (in_off g2). change (s_ain (g_strm g3)) with (s_ain (g_strm g2) + 1).
        change (g_size g3) with (g_size g2). lia.
      - intros _. change (in_off g3) with (in_off g2).
        destruct (Z.eq_dec (s_ain (g_strm g2)) 0) as [Z0|Z0]; [exact (Hz0 Z0)| exact (Hflat2 Z0)].
      - exists off. exact Eoff.
      - exact Hsw2. }
    split; [exact Emd1|]. split; [exact Hmw|]. split; [exact Efd1|].
    assert (Ug3 : gz_used g3 = gz_used g2 + 1) by (unfold gz_used, g3; cbn; lia).
    assert (Xg3 : x_pos (g_x g3) = x_pos (g_x g2) + 1) by (unfold g3; cbn; lia).
    split; lia.
Qed.

(** After the seek check (and gz_zero): at 0x1e4cc with the handle in s0 / a0 and the int in s1, or at 0x1e568
    with gz_zero's error (-1 in a2). *)
Definition pc_J (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file ch : Z) (g0 : G) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  if snd r =? -1 then pc_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file 0x1e594
                        (fun _ _ _ _ a2 _ _ => a2 = gzw (-1)) (w_ok g0) (fst r) s' ms'
  else pc_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file 0x1e4f8
         (fun r8 r9 a0 _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = gzw ch /\ a0 = Z_to_bv 64 file) (w_ok g0)
         (fst r) s' ms'.

(** After gz_error(state, Z_OK, NULL): at 0x1e4a8, s0 the handle, s1 the int; the handle is the entry's with
    x.have, err and msg as gz_error left them. *)
Definition pc_E (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file ch : Z) (g0 : G) (g' : G) (s' : St) (ms' : machine_state) : Prop :=
  pc_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file 0x1e4d4
    (fun r8 r9 _ _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = gzw ch) (w_ok g0) g' s' ms'
  /\ exists h e, g' = set_msg None (set_err e (set_have h g0)).

Theorem gzputc_ok_u :
  gzputc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame wr_ok.
Proof using Hstk_nn Hstk_write Hstk_zero Hwrite Hzero Hzri_frame Hzrd_frame L_sp Hwr_frame Hlaws client Halign gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err.
  unfold gzputc_stmt, gz_contract, call_contract. intros f file ch Hch Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hat & Ha1 & Hwok) Hlo Hsp Hfc.
  subst a1. unfold gzio_pc_u.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct Hat as [Hf Ha0]. subst a0.
  pose proof (Hstk_nn FGz_error) as Hsn_e. pose proof (Hstk_nn FGz_zero) as Hsn_z. pose proof (Hstk_nn FGz_write) as Hsn_w.
  assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  destruct f as [g|].
  2:{ (* NULL: -1, from inside the frame (UBSan makes it first) *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    unfold gzputc. rewrite gret_mret. apply implM_ret.
    carve_frame 32%nat Hst.
    apply (rw_cells_split_CB usegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
    cbn [mk_CB_cells app] in FR.
    do 4 zstep. zstep. zstep. first [if_lit | br K].
    do 6 zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    lazymatch goal with |- env _ _ ?mm _ _ _ _ /\ _ =>
      destruct (Lown c s m mm (owned dblocks iblocks None) sp tp lo Henv) as [Henv1 Hfr1];
      [ eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
      | exact WM | assumption | ] end.
    split; [exact Henv1|]. split; [exact Hfr1|]. split; [apply keeps_nil|].
    split; [split; [rewrite gzw_wz; reflexivity | exact I]|].
    split; [cbn [snd]; lia|].
    split; [apply gz_step_same; lia | intros g' E; discriminate]. }
  (* a handle: its address is not NULL, and 16-aligned *)
  destruct (proj2 Hf g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Ok26).
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile _] _].
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal. rewrite <- Hfile in Hal.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB usegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  unfold implM. apply impl_from_evt.
  do 4 zstep. zstep. zstep. br K0.
  (* the handle after the frame's stores, and its head *)
  unfold keep in Kf.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (Hf1 : gzf' s mm file (Some g)) end.
  { eapply (gzf_frame_src addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame);
      [exact Kf | intros g' E; injection E as <-; exact Hsrc | exact MU | exact WM | apply stack_disj_c3; exact Hssep]. }
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile' Hrel] _]. clear Hfile'.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  clear Hzs Hfields Hmem Hz.
  apply head_again_c4 in Hhead.
  (* UBSan: the handle's alignment *)
  zstep. zstep. ubr KA.
  (* mode *)
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K1.
  { (* not writing: -1 *)
    do 6 zstep. ileave.
    unfold gzputc. replace (not_writing g) with true.
    2:{ symmetry. unfold not_writing. apply orb_true_intro. left. apply negb_true_iff. apply Z.eqb_neq.
        unfold GZ_WRITE. intros E. apply K1. rewrite E. reflexivity. }
    rewrite gret_mret. apply implM_ret. apply evt_done.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    lazymatch goal with |- env _ _ ?mm _ _ _ _ /\ _ =>
      destruct (Lown c s m mm (owned dblocks iblocks (Some g)) sp tp lo Henv) as [Henv1 Hfr1];
      [ eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
      | exact WM | assumption | ] end.
    split; [exact Henv1|]. split; [exact Hfr1|]. split; [apply keeps_nil|].
    split; [split; [rewrite gzw_wz; reflexivity | exact Hf1]|].
    split; [cbn [snd]; lia|].
    split; [apply gz_step_same; lia | exact Hapi]. }
  assert (Hmw : g_mode g = GZ_WRITE).
  { change 18446744073709551615 with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia.
    unfold GZ_WRITE. apply (mod64_int_eq_l _ _ K1); lia. }
  clear K1.
  (* the world at the frame's sp; memory at and above the entry sp unchanged *)
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Henv1 : env c s mm (owned dblocks iblocks (Some g)) (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo);
    [ eapply (Lpush c s m mm _ sp _ tp lo Henv);
      [ rewrite Esp; lia
      | eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
      | exact WM | assumption ]
    | ];
    assert (Hfr1 : frame c s s m mm sp []) by (eapply (Lloc c s m mm sp [] lo); [exact MU | exact WM | do 3 eexists; split; [eassumption| lia]]);
    assert (Hab1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> mm x = m x)
      by (intros x Hx; apply MU; cbn; split; [lia | exact I])
  end.
  clear MU WM.
  assert (Hw0 : w_ok g g).
  { split; [exact Hapi|]. split; [reflexivity|]. split; [exact Hmw|]. split; [reflexivity|]. lia. }
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] _].
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof (keep_intro _ Hhead1) as Khead1. pose proof (keep_intro _ Hzs1) as Kzs1.
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1. clear Hzs1 Hfields1 Hmem1 Hz1.
  (* the head at the frame's memory, for the loads (the entry's was dropped by the frame's stores) *)
  apply head_again_c4 in Hhead1.
  (* mv s1,a1; lw a1,120(a0) *)
  zstep. zstep. rewrite sx32_wz by lia.
  (* 0x17ccc, reached with err 0 or with a retry pending; a1 holds what was tested last: abstract the leaf holding
     the loaded err, and move pc there *)
  lazymatch goal with
  | |- evt ?sg ?Q (MS ?R ?xF _ ?xfc ?xo ?xm ?xrom) =>
    lazymatch R with
    | context CR [Some (Z_to_bv 64 (g_err g))] =>
      assert (TAIL : not_writing g = false -> forall a1v : word,
                     ltac:(let R' := context CR [Some a1v] in
                           exact (evt sg Q (MS R' xF (Z_to_bv 64 124100) xfc xo xm xrom))))
    end
  end.
  { intros Hnw a1v.
    (* mv s0,a0; li a1,0; li a2,0; jal gz_error *)
    do 4 zstep. ileave.
    unfold gzputc. rewrite Hnw. cbv iota.
    rewrite gbind_mbind.
    eapply implM_bind with
      (Q1 := pc_E ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file ch g).
    { (* gz_error(state, Z_OK, NULL) by gz_error_stmt2, over [own_nomsg] *)
      unfold keep in Khead1, Kzs1, Kfields1, Kmem1, Kz1.
      pose proof Kmem1 as (_ & _ & _ & Hpath1 & _).
      assert (HA0 : 0 < addr (g_self g)) by lia.
      assert (HAhi : addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63) by (unfold GZ_STATE_SIZE; lia).
      rewrite Hfile1 in Kzs1, Kz1.
      destruct (Hwa Hmw) as (_ & _ & _ & Hmsgok & _ & _).
      pose proof (ERR g Z_OK None 0 (own_nomsg dblocks iblocks g) nxt1 inp1 outp1 start1 skip1 how1 eof1 past1 rst1
                    pad01 pad11 ltac:(unfold in_int, Z_OK; lia) Ok18 HA0 HAhi Ok25 (path_in_nomsg dblocks iblocks g)
                    (nomsg_apart addr dblocks iblocks g Hdisj1) Hmsgok (msg_rng addr dblocks iblocks g Hrng1)) as EC.
      cbv zeta in EC. unfold call_contract in EC.
      pose proof (Lperm _ _ _ _ _ _ _ _ (owned_nomsg_perm dblocks iblocks g) Henv1) as Henv1'.
      eapply implM_mono.
      { change (Z_to_bv 64 97420) with (Z_to_bv 64 (gzio_pc_u FGz_error)).
        eapply EC; [exact Henv1'| | rewrite Esp; lia | | exact Hfc].
        - cbv beta iota. split; [rewrite <- Hfile1; exact Khead1|]. split; [exact (conj (proj1 Hpath1) Ok24)|].
          split; [rewrite <- Hfile1; reflexivity|]. split; [rewrite gzw_wz; reflexivity| reflexivity].
        - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp. }
      intros g' st2 ms2 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & Hnone & GH2 & Hmsg2).
      destruct Herr' as (have' & err' & msg' & -> & Herr1 & Hhave1).
      pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'.
      replace (ret_pc (Z_to_bv 64 124116)) with (Z_to_bv 64 124116) by (apply bv_eq; vm_compute; reflexivity).
      destruct (w2_call c s s st2 m _ m2 sp _ ra s0 s1 Hfr1 Hfr2 FR Hab1 Esp) as (Hfr3 & FR3 & Hab3).
      pose proof (rel_err0_w usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                    _ m2 g have' err' nxt1 inp1 outp1 start1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1
                    pad01 pad11 p11 p21 Hmw Hsrc Kzs1 Kfields1 Kmem1 Kz1 Hdisj1 Hrng1 Hk2 GH2) as Hrel2.
      rewrite <- Hfile1 in Hrel2.
      assert (Hf2 : gzf' st2 m2 file (Some (set_msg None (set_err err' (set_have have' g))))).
      { split; [split; [exact Hfile1 | exact Hrel2] |]. intros g0 E. injection E as <-.
        split; [exact (gz_ok_err0 g Z_OK have' err' Hgok ltac:(unfold in_int, Z_OK; lia) Herr1 Hhave1)|].
        unfold GZ_STATE_SIZE. split; lia. }
      assert (Hw1 : w_ok g (set_msg None (set_err err' (set_have have' g)))).
      { split; [exact (api_ok_err0 g have' err' Hmw Hapi)|]. split; [reflexivity|]. split; [exact Hmw|].
        split; [reflexivity|]. split; apply Z.le_refl. }
      split; [| exists have', err'; reflexivity].
      unfold pc_at. do 22 eexists. split; [reflexivity|].
      split; [split; reflexivity|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr3|].
      split; [exact FR3|]. split; [exact Hf2|]. split; [exact Hw1| exact Hab3]. }
    intros gE stE msE [HE (hE & eE & ->)]. unfold pc_at in HE.
    destruct HE as (raE & wE0 & wE1 & wE2 & qE8 & qE9 & dE0 & dE1 & dE2 & dE3 & dE4 & dE5 & dE6 & dE7 & wE3 & wE4 &
                    wE5 & wE6 & FE & fcE & mE & jkE & -> & (EqE8 & EqE9) & HfcE & HenvE & HfrE & FRE & HfE & HwE
                    & HabE).
    subst qE8 qE9.
    set (gE := set_msg None (set_err eE (set_have hE g))) in *.
    rewrite gbind_mbind.
    eapply implM_bind with (Q1 := pc_J ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file ch g).
    { (* the pending seek: mv a0,s0; ld a1,112(s0); beqz a1 *)
      destruct (proj2 HfE gE eq_refl) as [HgokE [HnzE HhiE]].
      pose proof HgokE as HgoE. gz_ok_parts HgoE.
      pose proof HwE as (HapiE & EmdE & _ & EfdE & HusedE & HxE).
      assert (HmwE : g_mode gE = GZ_WRITE) by (unfold gE; cbn; exact Hmw).
      destruct (HapiE gE eq_refl) as (HsrcE & HwaE & _).
      destruct (HwaE HmwE) as (HfreshE & HroomE & HsiE & HmsgE & HoutE & HflatE & HswE).
      pose proof HfE as HfEc. destruct HfEc as [[HfileE HrelE] _].
      destruct HrelE as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2
                         & ao2 & pad02 & pad12 & p12 & p22 & HheadE & HzsE & HfieldsE & HmemE & HzE & HdisjE & HrngE).
      pose proof HfieldsE as (_ & _ & _ & _ & _ & EskE & _). subst skip2.
      clear HzsE HfieldsE HmemE HzE.
      apply head_again_c4 in HheadE.
      unfold implM. apply impl_from_evt.
      zstep. zstep. zstep. brf Kk.
      - (* no seek pending: 0x17d00 *)
        assert (Kk0 : g_skip gE = 0).
        { kclean Kk. rewrite ?unsigned_lit_wrap in Kk. rewrite ?Z.mod_small in Kk by lia. lia. }
        clear Kk.
        ileave. unfold gz_seek_pending.
        replace (negb (g_skip gE =? 0)) with false by (rewrite Kk0; reflexivity).
        rewrite gret_mret. apply implM_ret. apply evt_done.
        unfold pc_J. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
        unfold pc_at. do 22 eexists. split; [reflexivity|].
        split; [split; [reflexivity | split; reflexivity]|]. split; [exact HfcE|]. split; [exact HenvE|].
        split; [exact HfrE|]. split; [exact FRE|]. split; [exact HfE|]. split; [exact HwE|]. exact HabE.
      - (* a seek pending: mv a0,s0; jal gz_zero *)
        assert (Kk0 : g_skip gE <> 0) by (intros E; apply Kk; rewrite E; first [reflexivity | vm_compute; reflexivity]).
        clear Kk.
        zstep. zstep. ileave.
        unfold gz_seek_pending.
        replace (negb (g_skip gE =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Kk0).
        assert (UgE : gz_used gE = x_pos (g_x gE) + g_skip gE).
        { unfold gz_used. rewrite (gz_ok_seek _ HgokE). replace (g_skip gE =? 0) with false
            by (symmetry; apply Z.eqb_neq; exact Kk0). reflexivity. }
        assert (Hrm : x_pos (g_x gE) + g_skip gE <= POS_MAX).
        { pose proof (Hroom g eq_refl) as Hr. fold (gz_used g) in Hr. lia. }
        eapply implM_post_evt_c3.
        { pose proof (Hzero gE file) as HZ. unfold gz_contract, call_contract in HZ. cbn [gzio_pc_u] in HZ.
          eapply HZ.
          - pose proof HgokE as Hgsk. unfold gz_ok in Hgsk.
            destruct Hgsk as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & _). lia.
          - exact HmwE.
          - exact Hrm.
          - exact HfreshE.
          - exact HmsgE.
          - exact HoutE.
          - exact HsrcE.
          - exact HroomE.
          - exact HenvE.
          - split; [split; [exact HfE | reflexivity] |].
            rewrite EfdE. exact (Hwr_frame _ _ _ _ _ _ _ _ HfrE (Hwok g eq_refl Hmw)).
          - rewrite Esp. lia.
          - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
            rewrite Z.mod_add by lia. exact Hsp.
          - exact HfcE. }
        intros r st' ms' Hpost.
        destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 &
                           Ems & Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
        subst ms'. destruct HR3 as (((He0 & Hf3) & Hfr3' & Hmsg3 & Hout3) & Hwb3 & Hused3 & Hr01 & _ & Hxp3 & _ & _ & _
                                    & _ & Hs03).
        replace (ret_pc (Z_to_bv 64 124136)) with (Z_to_bv 64 124136) by (apply bv_eq; vm_compute; reflexivity).
        destruct (w2_call c s stE st' m _ m3 sp _ ra s0 s1 HfrE Hfr3 FRE HabE Esp) as (Hfr4 & FR4 & Hab4).
        assert (Hw3 : w_ok g (fst r)).
        { eapply (w_ok_back g gE (fst r)); [exact HwE | exact Hfr3' | exact Hmsg3 | exact Hout3 | exact Hwb3 | lia
                                           | exact Hxp3 | exact (fun _ H => False_ind _ (H Hs03))]. }
        rewrite gzw_wz in He0. subst e0.
        (* li a2,-1; mv a1,a0; mv a0,s0; beq a1,a2 *)
        destruct Hr01 as [Er|Er]; rewrite Er.
        + (* gz_zero done: 0x17d00 *)
          do 4 zstep. first [if_lit | brf Kr].
          apply evt_done. unfold pc_J. rewrite Er. change (0 =? -1) with false. cbv iota.
          unfold pc_at. do 22 eexists. split; [reflexivity|].
          split; [split; [reflexivity | split; reflexivity]|].
          split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
          split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hw3|]. exact Hab4.
        + (* gz_zero failed: 0x17d98 *)
          do 4 zstep. first [if_lit | brf Kr].
          apply evt_done. unfold pc_J. rewrite Er. change (-1 =? -1) with true. cbv iota.
          unfold pc_at. do 22 eexists. split; [reflexivity|].
          split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
          split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hw3|]. exact Hab4. }
  intros [g1 r1] st1 ms1 HJ1. unfold pc_J in HJ1. cbn [fst snd] in HJ1. cbv beta iota.
  destruct (r1 =? -1) eqn:E1.
  { (* gz_zero's error: -1 *)
    rewrite gret_mret. apply implM_ret.
    apply (pc_exit ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file _ g (-1) g1 st1 ms1 Henv Hlo32 Hlo0).
    - unfold in_int. lia.
    - revert HJ1. apply pc_at_mono. apply w_ok_wk. }
  (* 0x17bb4: size, then avail_in *)
  destruct HJ1 as (ra2 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 &
                   F2 & fc2 & m2 & jk2 & -> & (Eq8 & Eq9 & Ed0) & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hw2 & Hab2).
  subst q8 q9 d0.
  pose proof Hw2 as (Hapi2 & Emd2 & _ & Efd2 & Hused2 & Hxw2).
  destruct (Hapi2 g1 eq_refl) as (Hsrc2 & Hwa2 & _).
  assert (Hmw2 : g_mode g1 = GZ_WRITE) by (rewrite Emd2; exact Hmw).
  destruct (Hwa2 Hmw2) as (Hfresh2 & Hroom2 & Hsi2 & Hmsg2 & Hout2 & Hflat2 & Hsw2).
  assert (Hwok1 : wr_ok st1 (g_fd g1))
    by (rewrite Efd2; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 (Hwok g eq_refl Hmw))).
  pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] Hok2]. destruct (Hok2 g1 eq_refl) as [Hgok2 [Hnz2 Hhi2]].
  pose proof Hgok2 as Hgo2. gz_ok_parts Hgo2.
  destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2
                     & pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
  pose proof Hfields2 as Hfd2. destruct Hfd2 as (Hfin2 & _ & _ & _ & _ & _ & Hfni2 & _).
  pose proof (keep_intro _ Hfields2) as Kfields2. pose proof (keep_intro _ Hmem2) as Kmem2.
  pose proof (keep_intro _ Hz2) as Kz2. pose proof (keep_intro _ FR2) as KFR2. pose proof (keep_intro _ Hab2) as KHab2.
  pose proof (keep_intro _ Hf2) as KHf2.
  clear Hfields2 Hmem2 Hz2 FR2 Hab2 Hf2.
  unfold gz_head in Hhead2. unfold zs_head, GZ_OFF_STRM in Hzs2.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
  cbv zeta.
  unfold implM. apply impl_from_evt.
  zstep. rewrite sx32_wz by lia. zstep. zstep. brf Ks.
  { (* size = 0: gz_write *)
    assert (Es : g_size g1 = 0) by (first [lia | kclean Ks; lia]).
    ileave. replace (negb (g_size g1 =? 0)) with false by (rewrite Es; reflexivity). cbv iota.
    unfold keep in KFR2, KHab2, KHf2.
    apply (pc_slow ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file _ g g1 ch st1 _ Henv Hlo Hlo0 Hsp
             Hroom Hwok1).
    unfold pc_at. do 22 eexists. split; [reflexivity|]. split; [split; reflexivity|].
    split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|]. split; [exact KFR2|]. split; [exact KHf2|].
    split; [exact Hw2|]. exact KHab2. }
  assert (Hs0 : g_size g1 <> 0) by (first [lia | kclean Ks; lia]).
  clear Ks.
  destruct (Hfin2 Hs0) as (pin2 & Epin2 & Einp2).
  assert (Hin_rng2 : 0 < inp2 /\ inp2 + zlen (b_data (g_in g1)) < 2 ^ 63).
  { pose proof Hrng2 as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (owned_split_c3 dblocks iblocks g1 pin2 Hs0 Epin2) in R.
    cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
    rewrite <- Einp2 in R. lia. }
  assert (Hdl2 : zlen (b_data (g_in g1)) = 2 * g_size g1)
    by (lazymatch goal with H : g_size g1 <> 0 -> zlen (b_data (g_in g1)) = _ |- _ =>
          rewrite (H Hs0), Hmw2; reflexivity end).
  zstep. rewrite zx32_wz_c3 by lia. zstep. brf Ka.
  { (* nothing pending: next_in = in (0x1def4) *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (munch_refl [(file + 136, file + 184)] mm) as MUz; pose proof (wmono_refl usegs mm) as WMz end.
    zstep. zstep.
    set (g2 := set_src (SrcIn 0) g1).
    unfold keep in Kfields2, Kmem2, Kz2, KFR2, KHab2.
    lazymatch goal with Hz' : rw_cells _ ?mm (file + 136) (C8 (Z_to_bv 64 inp2) :: _) |- _ =>
      assert (Hrel3 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm (addr (g_self g1)) g2);
      [ eapply (gz_rel_hz usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
                  m2 mm g1 g2 nxt2 inp2 outp2 start2 skip2 ni2 inp2 no2 ti2 to2 how2 eof2 past2 rst2 ao2 pad02 pad12
                  p12 p22 nxt2 start2 skip2 no2 how2 eof2 past2 rst2 ao2);
        [ exact Kfields2 | exact Kmem2 | rewrite <- Hfile2; exact Kz2 | exact Hdisj2 | exact Hrng2
        | unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB; rewrite <- Hfile2; eapply munch_weaken; [| exact MUz];
          intros x Hx; cbn in Hx |- *; split; [lia | exact I]
        | exact WMz
        | rewrite <- Hfile2; unfold gz_head; exact Hhead2
        | rewrite <- Hfile2; unfold zs_head, GZ_OFF_STRM; exact Hz'
        | destruct Kfields2 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9);
          refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8 _)))))))); cbn;
          [ intros C; exfalso; apply C; exact Ka
          | intros Hm; exact (pin_in0_c3 g2 inp2 eq_refl Ka Hm) ]
        | exact Ka
        | .. ]; reflexivity
      | ];
      assert (Hf3 : gzf' st1 mm file (Some g2));
      [ split; [split; [exact Hfile2 | rewrite Hfile2; exact Hrel3] |];
        intros g' E; inversion E; subst g'; split; [exact Hgok2 | split; [exact Hnz2 | exact Hhi2]]
      | ];
      destruct (w2_own c s st1 m m2 mm (owned dblocks iblocks (Some g1)) sp tp lo [(file + 136, file + 184)] jk2
                  ra s0 s1 Henv2 Hfr2 KFR2 KHab2 Esp MUz) as (Henv3 & Hfr3 & FR3 & Hab3);
      [ intros x Hx; cbn [owned gz_allocs fp_of map fst snd outside] in Hx; destruct Hx as [Hx _];
        rewrite <- Hfile2 in Hx; unfold GZ_STATE_SIZE in Hx; cbn; split; [lia | exact I]
      | exact WMz | assumption | ];
      pose proof (rw_cells_hd_c3 _ _ _ _ Hz') as Hni3
    end.
    lazymatch goal with |- context [Z_to_bv 64 (s_ain (g_strm g1))] =>
      replace (Z_to_bv 64 (s_ain (g_strm g1))) with (Z_to_bv 64 0) by (rewrite Ka; reflexivity) end.
    (* next = next_in + avail_in, checked (UBSan): no wrap, not NULL; then have = next - in *)
    zstep. zstep. ubrx KT1. zstep. zstep. zstep. zstep. ubrx KT2.
    zstep. zstep. zstep.
    lazymatch goal with |- context [bv_swrap 32 (?x - ?x)] =>
      replace (bv_swrap 32 (x - x)) with 0 by (rewrite Z.sub_diag; reflexivity) end.
    br Kb.
    (* 0x1df20 *)
    ileave.
    replace (negb (g_size g1 =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hs0).
    replace (s_ain (g_strm g1) =? 0) with true by (rewrite Ka; reflexivity).
    cbv iota.
    replace (in_off g2 + s_ain (g_strm g2) <? g_size g2) with true
      by (symmetry; apply Z.ltb_lt; unfold g2, in_off; cbn; lia).
    cbv iota. rewrite gret_mret. apply implM_ret.
    apply (pc_fast ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file _ g g2 ch st1 _ Henv Hlo32 Hlo0 Hroom).
    - exact Hs0.
    - exists 0. reflexivity.
    - unfold g2, in_off. cbn. lia.
    - unfold g2, in_off. cbn. lia.
    - intros _. unfold g2, in_off. cbn. reflexivity.
    - unfold pc_at. do 22 eexists. split; [reflexivity|].
      split.
      { split; [reflexivity|]. split; [reflexivity|].
        unfold in_addr. change (b_ptr (g_in g2)) with (b_ptr (g_in g1)). rewrite Epin2. cbv beta iota.
        rewrite <- Einp2. split; [reflexivity|].
        change (in_off g2) with 0. change (s_ain (g_strm g2)) with (s_ain (g_strm g1)). rewrite Ka. f_equal; lia. }
      split; [exact Hfc2|]. split; [exact Henv3|]. split; [exact Hfr3|]. split; [exact FR3|].
      split; [exact Hf3|].
      split; [|exact Hab3].
      split; [|split; [exact Emd2|split; [exact Hmw|split; [exact Efd2|split; [exact Hused2|exact Hxw2]]]]].
      apply api_of_w; [exact Hmw2 | split; [intros E; exfalso; exact (Hs0 E) | exact (proj2 Hfresh2)]
                      | exact Hmsg2 | exact Hout2
                      | intros _; exists 0; reflexivity | intros _ _; unfold g2, in_off; cbn; lia
                      | intros _; unfold g2, in_off; cbn; reflexivity
                      | exists 0; reflexivity | exact Hsw2].
    - unfold ni_at. cbn [ms_mem MS]. replace (in_addr addr g2 + in_off g2) with inp2; [exact Hni3|].
      unfold in_addr, in_off. cbn. rewrite Epin2. cbn. lia. }
  (* input pending (0x1deec): have = next_in + avail_in - in, next checked (UBSan) *)
  destruct (Hsrc2 Ka) as [off Eoff].
  assert (Hio : in_off g1 = off) by (unfold in_off; rewrite Eoff; reflexivity).
  specialize (Hfni2 Ka). rewrite Eoff in Hfni2.
  pose proof Kmem2 as Hm2. unfold keep in Hm2. destruct Hm2 as (_ & _ & Hus & _). specialize (Hus Ka). rewrite Eoff in Hus.
  pose proof (Hroom2 Hs0 Ka) as Hrm2. unfold in_off in Hrm2. rewrite Eoff in Hrm2.
  zstep. zstep. zstep. ubrx KT1.
  zstep. zstep. zstep. zstep. ubrx KT2.
  zstep. zstep. zstep.
  lazymatch goal with |- context [bv_swrap 32 ?e] =>
    replace (bv_swrap 32 e) with (in_off g1 + s_ain (g_strm g1))
      by (rewrite <- (swrap32_small_c2w (in_off g1 + s_ain (g_strm g1))) by (unfold in_off; rewrite Eoff; lia);
          apply swrap32_mod_c3; f_equal;
          try (change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia; rewrite ?Z.mod_small by lia);
          unfold in_off; rewrite Eoff; lia)
  end.
  brf Kh.
  { (* have >= size: gz_write *)
    assert (Hge : g_size g1 <= in_off g1 + s_ain (g_strm g1)) by (first [lia | kclean Kh; lia]).
    ileave.
    replace (negb (g_size g1 =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hs0).
    replace (s_ain (g_strm g1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ka).
    cbv iota.
    replace (in_off g1 + s_ain (g_strm g1) <? g_size g1) with false by (symmetry; apply Z.ltb_ge; lia).
    cbv iota.
    unfold keep in KFR2, KHab2, KHf2.
    apply (pc_slow ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file _ g g1 ch st1 _ Henv Hlo Hlo0 Hsp
             Hroom Hwok1).
    unfold pc_at. do 22 eexists. split; [reflexivity|]. split; [split; reflexivity|].
    split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|]. split; [exact KFR2|]. split; [exact KHf2|].
    split; [exact Hw2|]. exact KHab2. }
  (* have < size: into [in] *)
  assert (Hlt : in_off g1 + s_ain (g_strm g1) < g_size g1) by (first [lia | kclean Kh; lia]).
  ileave.
  replace (negb (g_size g1 =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hs0).
  replace (s_ain (g_strm g1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ka).
  cbv iota.
  replace (in_off g1 + s_ain (g_strm g1) <? g_size g1) with true by (symmetry; apply Z.ltb_lt; exact Hlt).
  cbv iota. rewrite gret_mret. apply implM_ret.
  unfold keep in KFR2, KHab2, KHf2.
  apply (pc_fast ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file _ g g1 ch st1 _ Henv Hlo32 Hlo0 Hroom).
  - exact Hs0.
  - exists off. exact Eoff.
  - unfold in_off. rewrite Eoff. lia.
  - exact Hlt.
  - intros E. exfalso. exact (Ka E).
  - unfold pc_at. do 22 eexists. split; [reflexivity|].
    split.
    { split; [reflexivity|]. split; [reflexivity|].
      unfold in_addr. rewrite Epin2. cbv beta iota. rewrite <- Einp2. split; [reflexivity|].
      unfold in_off. rewrite Eoff. f_equal. lia. }
    split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|]. split; [exact KFR2|]. split; [exact KHf2|].
    split; [exact Hw2|]. exact KHab2.
  - unfold ni_at. cbn [ms_mem MS]. replace (in_addr addr g1 + in_off g1) with ni2; [exact (rw_cells_hd_c3 _ _ _ _ Hzs2)|].
    unfold in_addr, in_off. rewrite Epin2, Eoff. cbv beta iota. lia.
 }
  (* beqz a1 (err) *)
  zstep. brf K2.
  - (* no error: 0x17ccc *)
    assert (Hew : g_err g = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K2. rewrite Z.land_ones in K2 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K2); lia. }
    apply TAIL. unfold not_writing. rewrite Hmw, Hew. reflexivity.
  - (* an error: again, lw a1,76(a0); beqz a1 *)
    zstep. rewrite sx32_wz by lia. zstep. brf K4.
    + (* not a retry: -1 at 0x17d98 *)
      ileave.
      unfold gzputc. replace (not_writing g) with true.
      2:{ symmetry. unfold not_writing. apply orb_true_intro. right. apply andb_true_intro. split.
          - apply negb_true_iff. apply Z.eqb_neq. unfold Z_OK. intros E. apply K2. rewrite E. reflexivity.
          - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in K4. rewrite Z.land_ones in K4 by lia.
            apply (mod64_int_eq_l _ _ K4); lia. }
      rewrite gret_mret. apply implM_ret.
      apply (pc_exit ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file _ g (-1) g s _ Henv Hlo32 Hlo0).
      * unfold in_int. lia.
      * unfold pc_at. do 22 eexists. split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
        split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|]. split; [exact FR|].
        split; [exact Hf1|]. split; [exact (w_ok_wk g g Hw0)|]. exact Hab1.
    + (* a retry pending: 0x17ccc *)
      apply TAIL. unfold not_writing. rewrite Hmw.
      replace (g_err g =? Z_OK) with false
        by (symmetry; apply Z.eqb_neq; unfold Z_OK; intros E; apply K2; rewrite E; reflexivity).
      replace (g_again g =? 0) with false
        by (symmetry; apply Z.eqb_neq; intros E; apply K4; rewrite E; reflexivity).
      reflexivity.
Qed.

End PC.
