(* SPDX-License-Identifier: MIT *)
(** * GzU.URRead — U4: gz_read (zlib 1.3.1 gzread.c) on gzio's UBSan image ([usegs]), the machine segments of
    the read handle's paths with [how = LOOK] and [avail_in = 0], from GzR.RRead

    gz_read at 0x185e4.  Its 80-byte frame (s6 .. s0, ra at sp + 16 .. sp + 72) is pushed first; the low 16 bytes hold
    the round's byte count [n] at sp + 12.  Callee-saved: s0 = state, s1 = len left, s2 = got, s3 = buf, s4 = -1,
    s5 = 0xffffffff, s6 = 1.  [len] is below 2^31, so [n = len] in every round.  On the UBSan image gz_skip is a call
    (GzR.RRead walks it inlined):
    - [grd_len0]: len = 0: return 0 (before the state's alignment check);
    - [grd_noseek]: no seek pending: the copy loop at 0x18664; [grd_seek_pre] / [grd_seek_skip]: a seek pending: seek
      cleared, then gz_skip(state, skip); [grd_skip_err] / [grd_skip_ok]: gz_skip returned -1 (return 0) or 0 (the
      copy loop);
    - the copy loop: bytes in [out] are copied out by memcpy ([grm_to_memcpy], [grm_cpy_more], [grm_cpy_done]); [out]
      empty ([grm_to_zero], [n] stored): at the end [past = 1] ([grm_past]), or gz_fetch ([grm_to_fetch],
      [grm_fetch_err], [grm_fetch_ok]).
    UBSan's checks: the state's alignment ([A mod 16 = 0]); [next + n] and [buf + n] neither wrap nor are NULL; [pos + n]
    does not overflow. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGiPcs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_GRD_SEEK : Z := 0x188c8.     (* a skip pending: the call of gz_skip *)
Definition PC_GRD_SKIPRET : Z := 0x188d0.  (* return from gz_skip *)
Definition PC_GRD_MAIN : Z := 0x188e8.     (* the copy loop *)
Definition PC_GRD_MFETCH : Z := 0x189e0.   (* return from gz_fetch in the copy loop *)
Definition PC_GRD_MCPY : Z := 0x18924.     (* return from memcpy *)
Definition PC_GRD_ZERO : Z := 0x189b0.     (* [out] empty: the test of [eof] *)
Definition PC_GRD_EXIT : Z := 0x18a40.
Definition PC_GRD_MDEC : Z := 0x18a28.     (* return from gz_decomp *)
Definition GRD_DECOMP : Z := 0x19884.     (* the loop left: the [eof] / [past] epilogue *)

(* UBSan's wrap / NULL checks ([add], then [bltu]; [snez] / [seqz] of two pointers, [xor]ed) and signed-overflow checks,
   as GzU/URAvail and GzU/URSkip close them *)
Local Ltac utrap_cmp K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].
Lemma land_ones64_r : forall v, Z.land v 18446744073709551615 = v mod 18446744073709551616.
Proof. intros v. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_ones32_r : forall v, Z.land v 4294967295 = v mod 4294967296.
Proof. intros v. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. Qed.
Local Ltac upre K := rewrite ?land_ones64_r, ?land_ones32_r in K; rewrite ?zb_lxor_ones in K by lia.
Local Ltac utrap_slt K := exfalso; upre K; slt_norm K; lia.
Local Ltac utrap_lin K := exfalso; upre K; lia.
Local Ltac ubrx := let K := fresh "K" in brf K; try first [utrap_close K | utrap_cmp K | utrap_slt K | utrap_lin K];
  try clear K.

(** The frame's low 16 bytes after the store of [n]: one junk cell again. *)
Lemma grd_merge16 : forall m A c1 c2 rest, cells_size [c1; c2] = 16%nat ->
  rw_cells usegs m A (c1 :: c2 :: rest) -> exists j, rw_cells usegs m A (CB 16 j :: rest).
Proof.
  intros m A c1 c2 rest Hs H. exists (cells_bytes [c1; c2]).
  pose proof (rw_cells_merge usegs m A [] [c1; c2] rest H) as M. cbn [app] in M. rewrite Hs in M. exact M.
Qed.

Lemma grd_merge16_3 : forall m A c1 c2 c3 rest, cells_size [c1; c2; c3] = 16%nat ->
  rw_cells usegs m A (c1 :: c2 :: c3 :: rest) -> exists j, rw_cells usegs m A (CB 16 j :: rest).
Proof.
  intros m A c1 c2 c3 rest Hs H. exists (cells_bytes [c1; c2; c3]).
  pose proof (rw_cells_merge usegs m A [] [c1; c2; c3] rest H) as M. cbn [app] in M. rewrite Hs in M. exact M.
Qed.

Ltac br_vt := let K := fresh "K" in if_cases K; [clear K | exfalso; revert K; vm_compute; discriminate].
Ltac br_vf := let K := fresh "K" in if_cases K; [exfalso; revert K; vm_compute; discriminate | clear K].

Ltac frame16 FR :=
  first [ eapply grd_merge16; [| exact FR]; reflexivity | eapply grd_merge16_3; [| exact FR]; reflexivity ].

Section Read.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct how start eof level strategy reset skip err msg : Z).
Variables (pad0 pad1 : list byte) (ni ti no ao to : Z) (zp1 zp2 : list byte).

Local Notation hd have nxt pos seek past :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).
Local Notation zpub := (zs_head ni 0 ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : 0x3fae0 <= lo.

(** gz_read's frame: s6 .. s0, ra (the low 16 bytes junk). *)
Definition grd_frame (m : mem) (sp ra s0 s1 s2 s3 s4 s5 s6 : word) : Prop :=
  exists j, rw_cells usegs m (bv_unsigned sp + -80) [CB 16 j; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** ... with the round's [n] at sp + 12. *)
Definition grd_frame_n (m : mem) (sp ra s0 s1 s2 s3 s4 s5 s6 : word) (n : Z) : Prop :=
  exists j, rw_cells usegs m (bv_unsigned sp + -80)
              [CB 12 j; C4 (wz n); C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** At the copy loop: [len] left, the next byte to [buf], [got] so far. *)
Definition grd_main (len buf got : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
                  (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz PC_GRD_MAIN) fc None m' (seg_rom usegs)
    /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 /\ stk usegs m' lo (bv_unsigned sp + -80) /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

(** gz_read's return with result [r]. *)
Definition grd_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp) /\ P m'.

(* ------------------------------------------------------------------------- *)
(* Entry                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma grd_len0 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 -> mem_inv usegs m ->
  evt usegs (grd_ret 0 [(lo, bv_unsigned sp)] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RD) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros STK LO1 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold GZ_RD. carve_frame 80%nat STK.
  do 10 zs. br_true. do 12 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact I].
Qed.

Lemma grd_noseek : forall (len buf have nxt pos past : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos 0 past) -> skip = 0 -> 0 < len < 2^31 -> mem_inv usegs m ->
  evt usegs (grd_main len buf 0 [(lo, bv_unsigned sp)] (fun m' => rw_cells usegs m' A (hd have nxt pos 0 past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZ_RD) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros HAal STK LO1 SP63 GH HK0 HL MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. rewrite HK0 in GH.
  unfold GZ_RD. carve_frame 80%nat STK.
  do 10 zs. br_false. do 3 zs. ubrx. do 4 zs. br_true. do 4 zs. rewrite <- HK0 in GH.
  apply evt_done. unfold grd_main. do 17 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** A seek pending: the frame pushed, at the [skip] load (the head not yet written). *)
Lemma grd_seek_pre : forall (len buf have nxt pos past sk : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos sk past) -> skip <> 0 -> 0 <= skip < 2^63 ->
  0 < len < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1 a0 a1 a2 a3 a4 a5 a6 a7
                             (wz len) (wz buf) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GRD_SEEK) fc None m' (seg_rom usegs)
               /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 /\ stk usegs m' lo (bv_unsigned sp + -80)
               /\ rw_cells usegs m' A (hd have nxt pos sk past)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZ_RD) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros HAal STK LO1 SP63 GH HS HSr HL MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_RD. carve_frame 80%nat STK.
  do 10 zs. br_false. do 3 zs. ubrx. do 4 zs. br_false.
  apply evt_done. do 16 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** Seek cleared, gz_skip(state, skip). *)
Lemma grd_seek_skip : forall (len buf have nxt pos past sk : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos sk past) -> 0 <= skip < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR (wz PC_GRD_SKIPRET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1
                             (wz A) a1 a2 a3 a4 a5 a6 a7 (wz len) (wz buf) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_SKIP_PC_U) fc None m' (seg_rom usegs)
               /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 /\ stk usegs m' lo (bv_unsigned sp + -80)
               /\ rw_cells usegs m' A (hd have nxt pos sk past)
               /\ munch [(A, A + 128)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ m' = m)
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1 a0 a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_SEEK) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH HK MI.
  pose proof (munch_refl [(A, A + 128)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_SEEK. do 2 zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| split; [eassumption| reflexivity]].
Qed.

(** gz_skip failed: gz_read returns 0. *)
Lemma grd_skip_err : forall (len buf : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 -> mem_inv usegs m ->
  evt usegs (grd_ret 0 [] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GRD_SKIPRET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_SKIPRET) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros [j FR] STK LO1 SP63 MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold PC_GRD_SKIPRET. do 2 zs. br_true. do 12 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact I].
Qed.

(** gz_skip returned 0: the copy loop. *)
Lemma grd_skip_ok : forall (len buf : Z)
    (sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt usegs (fun ms' => exists a1, ms' = MS (mkR (wz PC_GRD_SKIPRET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A)
                                                (wz 0) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz len) (wz buf) (wz (-1))
                                                (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                           F (wz PC_GRD_MAIN) fc None m (seg_rom usegs))
    (MS (mkR (wz PC_GRD_SKIPRET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_SKIPRET) fc None m (seg_rom usegs)).
Proof using.
  intros until m.
  unfold PC_GRD_SKIPRET. do 2 zs. br_false. do 4 zs.
  apply evt_done. eexists. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The copy loop                                                             *)
(* ------------------------------------------------------------------------- *)

(** Bytes in [out]: [n = min(len, have)] stored at sp + 12, then memcpy(buf, next, n). *)
Lemma grm_to_memcpy : forall (len buf got have nxt pos sk past : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos sk past) -> 0 < have < 2^31 -> 0 < len < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got)
                             (wz buf) (wz nxt) (wz (Z.min len have)) a3 a4 a5 a6 a7 (wz len) (wz buf) (wz (-1))
                             (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GI_MEMCPY) fc None m' (seg_rom usegs)
               /\ grd_frame_n m' sp ra s0 s1 s2 s3 s4 s5 s6 (Z.min len have)
               /\ stk usegs m' lo (bv_unsigned sp + -80) /\ rw_cells usegs m' A (hd have nxt pos sk past)
               /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros [j FR] STK LO1 SP63 GH HH HL MI.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN. do 2 zs. br_true. do 3 zs. br_false. do 2 zs.
  destruct (Z_lt_le_dec have len) as [E|E].
  - br_false. do 7 zs. rewrite ?(Z.mod_small have 4294967296) by lia. rewrite (Z.min_r len have) by lia.
    apply evt_done. do 13 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_true. do 5 zs. rewrite ?(Z.mod_small len 4294967296) by lia. rewrite (Z.min_l len have) by lia.
    apply evt_done. do 13 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** memcpy returned, [len - k <> 0]: next, have, pos stepped by [k]; the copy loop again. *)
Lemma grm_cpy_more : forall (len buf got k have nxt pos sk past : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame_n m sp ra s0 s1 s2 s3 s4 s5 s6 k -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos sk past) -> 0 < k <= have -> have < 2^31 -> k < len < 2^31 ->
  0 < nxt -> nxt + k < 2^63 -> - 2^63 <= pos -> pos + k < 2^63 -> 0 < buf -> buf + k < 2^63 -> 0 <= got < 2^31 ->
  err = 0 -> mem_inv usegs m ->
  evt usegs (grd_main (len - k) (buf + k) (got + k) [(A, A + 128)]
               (fun m' => rw_cells usegs m' A (hd (have - k) (nxt + k) (pos + k) sk past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MCPY) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HH HL HN0 HN HP0 HP HB0 HB HG HE0 MI.
  pose proof (munch_refl [(A, A + 128)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. rewrite HE0 in GH |- *.
  unfold PC_GRD_MCPY.
  do 4 zs. ubrx. do 4 zs. ubrx. do 11 zs. ubrx. do 4 zs. ubrx. do 5 zs. ubrx. do 5 zs. br_false. zs. br_vt.
  rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
  apply evt_done. unfold grd_main. do 17 eexists. split; [reflexivity|].
  split; [unfold grd_frame; frame16 FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** memcpy returned, [len = k]: gz_read returns [got + len]. *)
Lemma grm_cpy_done : forall (len buf got have nxt pos sk past : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame_n m sp ra s0 s1 s2 s3 s4 s5 s6 len -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos sk past) -> 0 < len <= have -> have < 2^31 ->
  0 < nxt -> nxt + len < 2^63 -> - 2^63 <= pos -> pos + len < 2^63 -> 0 < buf -> buf + len < 2^63 -> 0 <= got < 2^31 ->
  mem_inv usegs m ->
  evt usegs (grd_ret (got + len) [(A, A + 128)] (fun m' => rw_cells usegs m' A (hd (have - len) (nxt + len) (pos + len) sk past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MCPY) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HH HN0 HN HP0 HP HB0 HB HG MI.
  pose proof (munch_refl [(A, A + 128)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MCPY.
  do 4 zs. ubrx. do 4 zs. ubrx. do 11 zs. ubrx. do 4 zs. ubrx. do 5 zs. ubrx. do 5 zs. br_true.
  zs. br_true. do 10 zs. release_frame FR STK (bv_unsigned sp). zs.
  rewrite ?(Z.mod_small len 4294967296) in GH by lia. rewrite ?(Z.mod_small len 4294967296) by lia.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

(** [out] empty: [n] stored at sp + 12, at the test of [eof]. *)
Lemma grm_to_zero : forall (len buf got have nxt pos sk past : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos sk past) -> have = 0 -> 0 < len < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) (wz len)
                             a1 a2 a3 a4 a5 a6 a7 (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1)
                             s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GRD_ZERO) fc None m' (seg_rom usegs)
               /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 /\ stk usegs m' lo (bv_unsigned sp + -80)
               /\ rw_cells usegs m' A (hd have nxt pos sk past)
               /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros [j FR] STK LO1 SP63 GH H0 HL MI. subst have.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN. do 2 zs. br_true. do 3 zs. br_true.
  rewrite ?(Z.mod_small len 18446744073709551616) by lia.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [unfold grd_frame; frame16 FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** [out] empty and the file at its end: [past = 1], gz_read returns [got]. *)
Lemma grm_past : forall (len buf got have nxt pos sk past : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos sk past) -> rw_cells usegs m (A + GZ_OFF_STRM) zpub ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> how <> 2 -> - 2^31 <= how < 2^31 -> 0 <= got < 2^31 -> mem_inv usegs m ->
  evt usegs (grd_ret got [(A, A + 128)] (fun m' => rw_cells usegs m' A (hd have nxt pos sk 1))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_ZERO) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH ZP HE HEr HW HWr HG MI.
  pose proof (munch_refl [(A, A + 128)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_OFF_STRM in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_ZERO. do 2 zs. br_false. do 2 zs. br_true. do 3 zs. ubrx.
  do 2 zs. br_false. do 12 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

(** [out] empty, [eof] set, [avail_in = 0], and not (gzip without error): on to 0x18a18 (the exit's eof test). *)
Lemma grm_eof_skip : forall (len buf got have nxt pos sk past : Z)
    (ra' sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos sk past) -> rw_cells usegs m (A + GZ_OFF_STRM) zpub ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> (how <> 2 \/ err <> 0) -> - 2^31 <= how < 2^31 -> - 2^31 <= err < 2^31 ->
  evt usegs (fun ms' => exists a0 a1, ms' = MS (mkR ra' sp gp tp t0 t1 t2 (wz A) s1 a0 a1 a2 a3 a4 a5 a6 a7
                                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                   F (wz 0x18a44) fc None m (seg_rom usegs))
    (MS (mkR ra' sp gp tp t0 t1 t2 (wz A) s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_ZERO) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros GH ZP HE HEr Hhe HW HWr.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_OFF_STRM in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_ZERO. do 2 zs. br_false. do 2 zs. br_true. do 3 zs.
  destruct (Z.eq_dec how 2) as [E2|N2].
  - assert (Herr : err <> 0) by (destruct Hhe; [contradiction| assumption]).
    first [br_false | ubrx]. do 2 zs. first [br_true | ubrx]. apply evt_done. do 2 eexists. reflexivity.
  - first [br_true | ubrx]. apply evt_done. do 2 eexists. reflexivity.
Qed.

(** memcpy returned, [len = k] or a deferred error: on to the exit at PC_GRD_EXIT. *)
Lemma grm_cpy_exit : forall (len buf got k have nxt pos sk past : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame_n m sp ra s0 s1 s2 s3 s4 s5 s6 k -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos sk past) -> 0 < k <= have -> have < 2^31 -> k <= len < 2^31 ->
  0 < nxt -> nxt + k < 2^63 -> - 2^63 <= pos -> pos + k < 2^63 -> 0 < buf -> buf + k < 2^63 -> 0 <= got < 2^31 ->
  (len - k = 0 \/ err <> 0) -> - 2^31 <= err < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (got + k)) a0 a1 a2 a3 a4 a5 a6 a7
                  (wz (len - k)) (wz (buf + k)) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz PC_GRD_EXIT) fc None m' (seg_rom usegs)
    /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 /\ stk usegs m' lo (bv_unsigned sp + -80)
    /\ rw_cells usegs m' A (hd (have - k) (nxt + k) (pos + k) sk past)
    /\ munch [(A, A + 128)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MCPY) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HH HL HN0 HN HP0 HP HB0 HB HG HX HEr MI.
  pose proof (munch_refl [(A, A + 128)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MCPY.
  do 4 zs. ubrx. do 4 zs. ubrx. do 11 zs. ubrx. do 4 zs. ubrx. do 5 zs.
  ubrx. do 4 zs.
  destruct (Z.eq_dec (len - k) 0) as [E0|E0].
  - rewrite ?(Z.mod_small k 4294967296) by lia. zs. br_true.
    rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
    apply evt_done. do 17 eexists. split; [reflexivity|].
    split; [unfold grd_frame; frame16 FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - assert (Herr : err <> 0) by (destruct HX; [contradiction| assumption]).
    zs. br_false. zs. first [br_false | ubrx]. zs.
    lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "PCDBG" pc end.
    rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
    apply evt_done. do 17 eexists. split; [reflexivity|].
    split; [unfold grd_frame; frame16 FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** [out] empty, [eof] set, [avail_in = 0], gzip without error: the call of gz_error(state, Z_BUF_ERROR, msg). *)
Lemma grm_eof_err : forall (have nxt pos sk past : Z)
    (ra' sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos sk past) -> rw_cells usegs m (A + GZ_OFF_STRM) zpub ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> how = 2 -> err = 0 ->
  evt usegs (fun ms' => exists a3, ms' = MS (mkR (wz 0x18aa8) sp gp tp t0 t1 t2 (wz A) s1 (wz A) (wz (-5)) (wz 0x102b0)
                                        a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                   F (wz 0x17c8c) fc None m (seg_rom usegs))
    (MS (mkR ra' sp gp tp t0 t1 t2 (wz A) s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_ZERO) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros GH ZP HE HEr Hh He.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_OFF_STRM in ZP. unfold GZ_STATE_SIZE in HAlo.
  subst how err.
  unfold PC_GRD_ZERO. do 2 zs. br_false. do 2 zs. br_true. do 3 zs.
  first [br_false | ubrx]. do 2 zs. first [br_false | ubrx]. do 5 zs.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_error's return: on to 0x18a18. *)
Lemma grm_err_ret : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt usegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz 0x18a44) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x18aa8) fc None m (seg_rom usegs)).
Proof using.
  intros. zs. apply evt_done. reflexivity.
Qed.

(** [out] empty, [eof] not set, [how = LOOK]: gz_fetch. *)
Lemma grm_to_fetch : forall (len buf got have nxt pos sk past : Z)
    (ra' sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos sk past) -> eof = 0 -> 0 < len < 2^31 -> 0 <= size < 2^31 ->
  (how = 0 \/ (how <> 0 /\ - 2^31 <= how < 2^31 /\ len < size * 2)) ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1)
                             s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m (seg_rom usegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) (wz len) a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_ZERO) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros GH HE HL HS HW. subst eof.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_ZERO. do 2 zs. br_true. do 2 zs.
  destruct HW as [HW|[HW HW2]].
  - subst how. br_true. do 2 zs.
    apply evt_done. do 14 eexists. reflexivity.
  - br_false. do 4 zs. if_cases KQ; [exfalso; rewrite Z.shiftl_mul_pow2 in KQ by lia; change (2^1) with 2 in KQ| clear KQ].
    { destruct (Z_lt_le_dec size (2^30)) as [S1|S1].
      - rewrite (bv_swrap32_id (size * 2)) in KQ by lia. br_norm KQ. lia.
      - rewrite (bv_swrap32_eqm (size * 2) (size * 2 - 2^32)) in KQ
          by (replace (size * 2 - (size * 2 - 2^32)) with (1 * 2^32) by lia; apply Z.mod_mul; lia).
        rewrite (bv_swrap32_id (size * 2 - 2^32)) in KQ by lia. br_norm KQ.
        replace ((size * 2 - 4294967296) mod 18446744073709551616) with (size * 2 - 4294967296 + 18446744073709551616) in KQ
          by (apply Z.mod_unique with (q := -1); lia). lia. }
    do 2 zs.
    apply evt_done. do 14 eexists. reflexivity.
Qed.
(** [out] empty, [eof] clear, GZIP and [2 size <= len]: next_out = buf, avail_out = len, gz_decomp(state). *)
Lemma grm_to_gzip : forall (len buf got have nxt pos sk past no ao : Z)
    (ra' sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos sk past) -> rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to zp1 zp2) ->
  eof = 0 -> how <> 0 -> how <> 1 -> - 2^31 <= how < 2^31 -> 0 <= size < 2^30 -> 2 * size <= len < 2^31 ->
  0 <= buf < 2^64 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a1 a2 a3 m',
               ms' = MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1)
                             s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GRD_DECOMP) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (hd have nxt pos sk past)
               /\ rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head ni 0 ti buf len to zp1 zp2)
               /\ munch [(A + 136, A + 184)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) (wz len) a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_ZERO) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros GH ZP HE Hw0 Hw1 Hw Hsz HL HB MI. subst eof.
  pose proof (munch_refl [(A + 136, A + 184)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_OFF_STRM in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_ZERO, PC_GRD_MDEC, GRD_DECOMP.
  do 2 zs. br_true. do 2 zs. br_false. do 4 zs.
  if_cases KQ; [clear KQ| exfalso; rewrite Z.shiftl_mul_pow2 in KQ by lia; change (2^1) with 2 in KQ;
                rewrite (bv_swrap32_id (size * 2)) in KQ by lia; br_norm KQ; lia].
  zs. br_true. do 4 zs.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [unfold gz_head; exact GH|].
  split; [unfold zs_head, GZ_OFF_STRM; rewrite ?(Z.mod_small len 4294967296) in ZP by lia; exact ZP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_decomp returned 0 with [k = have < len] bytes in the caller's buffer: have = 0, pos += k; the copy loop again. *)
Lemma grm_dec_more : forall (len buf got k nxt pos sk past : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd k nxt pos sk past) -> 0 <= k < len -> len < 2^31 ->
  - 2^63 <= pos -> pos + k < 2^63 -> 0 < buf -> buf + len < 2^63 -> 0 <= got < 2^31 -> mem_inv usegs m ->
  evt usegs (grd_main (len - k) (buf + k) (got + k) [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)]
               (fun m' => rw_cells usegs m' A (hd 0 nxt (pos + k) sk past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MDEC) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HL HP0 HP HB0 HB HG MI.
  pose proof (munch_refl [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MDEC.
  do 4 zs. do 4 zs. ubrx. do 4 zs. ubrx. do 5 zs. ubrx. do 5 zs. br_false. zs. br_true.
  rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
  apply evt_done. unfold grd_main. do 17 eexists. split; [reflexivity|].
  split; [unfold grd_frame; frame16 FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_decomp returned [r] with [k = have] bytes in the caller's buffer, and [k = len] or [r = -1]: the epilogue. *)
Lemma grm_dec_stop : forall (len buf got k nxt pos sk past r : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd k nxt pos sk past) -> 0 <= k <= len -> len < 2^31 -> (k = len \/ r = -1) -> (r = 0 \/ r = -1) ->
  - 2^63 <= pos -> pos + k < 2^63 -> 0 < buf -> buf + len < 2^63 -> 0 <= got < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0 a1 a2 a3 a4 a5 m',
               ms' = MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (got + k)) a0
                             a1 a2 a3 a4 a5 a6 a7 (wz (len - k)) (wz (buf + k)) (wz (-1)) (wz 4294967295) (wz 1)
                             s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GRD_EXIT) fc None m' (seg_rom usegs)
               /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 /\ stk usegs m' lo (bv_unsigned sp + -80)
               /\ rw_cells usegs m' A (hd 0 nxt (pos + k) sk past)
               /\ munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m' /\ wmono usegs m m'
               /\ mem_inv usegs m')
    (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MDEC) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HL HC HR HP0 HP HB0 HB HG MI.
  pose proof (munch_refl [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MDEC.
  do 4 zs. do 4 zs. ubrx. do 4 zs. ubrx. do 5 zs. ubrx. do 5 zs.
  rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
  destruct (Z.eq_dec k len) as [E|E].
  - subst k. br_true.
    apply evt_done. do 7 eexists. split; [reflexivity|].
    split; [unfold grd_frame; frame16 FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_false. destruct HC as [HC|HC]; [lia|]. subst r. zs. br_vf. zs.
    apply evt_done. do 7 eexists. split; [reflexivity|].
    split; [unfold grd_frame; frame16 FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma grm_dec_more0 : forall (len buf got k nxt pos sk past : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd k nxt pos sk past) -> 0 <= k < len -> len < 2^31 ->
  - 2^63 <= pos -> pos + k < 2^63 -> 0 <= buf < 2^63 -> k = 0 -> 0 <= got < 2^31 -> mem_inv usegs m ->
  evt usegs (grd_main (len - k) (buf + k) (got + k) [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)]
               (fun m' => rw_cells usegs m' A (hd 0 nxt (pos + k) sk past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MDEC) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HL HP0 HP HB0 HB HG MI.
  assert (Hk0 : 0 <= k <= 0) by lia. clear HB.
  destruct (Z.eq_dec buf 0) as [Eb|Eb].
  { subst buf.
  pose proof (munch_refl [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MDEC.
  do 4 zs. do 4 zs. ubrx. do 4 zs. ubrx. do 5 zs. ubrx. do 5 zs. br_false. zs. br_true.
  rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
  apply evt_done. unfold grd_main. do 17 eexists. split; [reflexivity|].
  split; [unfold grd_frame; frame16 FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
  }
  { assert (HB0' : 0 < buf) by lia.
  pose proof (munch_refl [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MDEC.
  do 4 zs. do 4 zs. ubrx. do 4 zs. ubrx. do 5 zs. ubrx. do 5 zs. br_false. zs. br_true.
  rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
  apply evt_done. unfold grd_main. do 17 eexists. split; [reflexivity|].
  split; [unfold grd_frame; frame16 FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
  }
Qed.

Lemma grm_dec_stop0 : forall (len buf got k nxt pos sk past r : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd k nxt pos sk past) -> 0 <= k <= len -> len < 2^31 -> (k = len \/ r = -1) -> (r = 0 \/ r = -1) ->
  - 2^63 <= pos -> pos + k < 2^63 -> 0 <= buf < 2^63 -> k = 0 -> 0 <= got < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0 a1 a2 a3 a4 a5 m',
               ms' = MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (got + k)) a0
                             a1 a2 a3 a4 a5 a6 a7 (wz (len - k)) (wz (buf + k)) (wz (-1)) (wz 4294967295) (wz 1)
                             s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GRD_EXIT) fc None m' (seg_rom usegs)
               /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 /\ stk usegs m' lo (bv_unsigned sp + -80)
               /\ rw_cells usegs m' A (hd 0 nxt (pos + k) sk past)
               /\ munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m' /\ wmono usegs m m'
               /\ mem_inv usegs m')
    (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MDEC) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HL HC HR HP0 HP HB0 HB HG MI.
  assert (Hk0 : 0 <= k <= 0) by lia. clear HB.
  destruct (Z.eq_dec buf 0) as [Eb|Eb].
  { subst buf.
  pose proof (munch_refl [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MDEC.
  do 4 zs. do 4 zs. ubrx. do 4 zs. ubrx. do 5 zs. ubrx. do 5 zs.
  rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
  destruct (Z.eq_dec k len) as [E|E].
  - subst k. br_true.
    apply evt_done. do 7 eexists. split; [reflexivity|].
    split; [unfold grd_frame; frame16 FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_false. destruct HC as [HC|HC]; [lia|]. subst r. zs. br_vf. zs.
    apply evt_done. do 7 eexists. split; [reflexivity|].
    split; [unfold grd_frame; frame16 FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  }
  { assert (HB0' : 0 < buf) by lia.
  pose proof (munch_refl [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MDEC.
  do 4 zs. do 4 zs. ubrx. do 4 zs. ubrx. do 5 zs. ubrx. do 5 zs.
  rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
  destruct (Z.eq_dec k len) as [E|E].
  - subst k. br_true.
    apply evt_done. do 7 eexists. split; [reflexivity|].
    split; [unfold grd_frame; frame16 FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_false. destruct HC as [HC|HC]; [lia|]. subst r. zs. br_vf. zs.
    apply evt_done. do 7 eexists. split; [reflexivity|].
    split; [unfold grd_frame; frame16 FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  }
Qed.

(** gz_fetch returned -1 with [out] empty: the loop is left (at the epilogue). *)
Lemma grm_fetch_err : forall (len buf got nxt pos sk past : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd 0 nxt pos sk past) -> 0 < len < 2^31 ->
  evt usegs (fun ms' => exists a0 a1 a2 a3, ms' = MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0
                                      a1 a2 a3 a4 a5 a6 a7 (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1)
                                      s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz PC_GRD_EXIT) fc None m (seg_rom usegs))
    (MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MFETCH) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros GH HL. unfold gz_head in GH.
  unfold PC_GRD_MFETCH. zs. br_true. do 4 zs. zs. br_false. zs. br_vf. zs.
  apply evt_done. do 4 eexists. reflexivity.
Qed.

(** gz_fetch returned -1 with bytes in [out]: the copy loop again. *)
Lemma grm_fetch_err_more : forall (len buf got have nxt pos sk past : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos sk past) -> have <> 0 -> 0 <= have < 2^31 -> 0 < len < 2^31 ->
  evt usegs (fun ms' => exists a0 a1 a2 a3, ms' = MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0
                                      a1 a2 a3 a4 a5 a6 a7 (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1)
                                      s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz PC_GRD_MAIN) fc None m (seg_rom usegs))
    (MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MFETCH) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros GH HH HHr HL. unfold gz_head in GH.
  unfold PC_GRD_MFETCH. zs. br_true. do 4 zs. zs. br_false. zs. ubrx.
  apply evt_done. do 4 eexists. reflexivity.
Qed.

(** gz_fetch returned 0: the copy loop again. *)
Lemma grm_fetch_ok : forall (len buf got : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 < len < 2^31 ->
  evt usegs (fun ms' => ms' = MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) (wz 0)
                                      a1 a2 a3 a4 a5 a6 a7 (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1)
                                      s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz PC_GRD_MAIN) fc None m (seg_rom usegs))
    (MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MFETCH) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros HL.
  unfold PC_GRD_MFETCH. zs. br_false. do 2 zs. zs. br_false. zs. br_true.
  apply evt_done. reflexivity.
Qed.

(** The epilogue, [eof] clear (or [len] spent): gz_read returns [got]. *)
Lemma grd_exit_noeof : forall (len buf got have nxt pos sk past : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 x4 x5 x6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos sk past) -> (len = 0 \/ eof = 0) -> 0 <= len < 2^31 ->
  - 2^31 <= eof < 2^31 -> mem_inv usegs m ->
  evt usegs (grd_ret got [] (fun m' => rw_cells usegs m' A (hd have nxt pos sk past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) x4 x5 x6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH HC HL HEr MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_EXIT. zs.
  destruct (Z.eq_dec len 0) as [E|E].
  - subst len. br_true.
    do 10 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
  - br_false. destruct HC as [HC|HC]; [lia|]. subst eof. do 2 zs. br_true.
    do 10 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

(** The epilogue, [len] left and [eof] set: [past = 1], gz_read returns [got]. *)
Lemma grd_exit_eof : forall (len buf got have nxt pos sk past : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 x4 x5 x6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos sk past) -> 0 < len < 2^31 ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> mem_inv usegs m ->
  evt usegs (grd_ret got [(A, A + 128)] (fun m' => rw_cells usegs m' A (hd have nxt pos sk 1))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) x4 x5 x6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH HL HE HEr MI.
  pose proof (munch_refl [(A, A + 128)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_EXIT. zs. br_false. do 2 zs. br_false.
  do 12 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

(** The same from 0x18a18 (reached from the eof test, past the [len] test). *)
Lemma grd_exit_eof18 : forall (len buf got have nxt pos sk past : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 x4 x5 x6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos sk past) -> 0 < len < 2^31 ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> mem_inv usegs m ->
  evt usegs (grd_ret got [(A, A + 128)] (fun m' => rw_cells usegs m' A (hd have nxt pos sk 1))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) x4 x5 x6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x18a44) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH HL HE HEr MI.
  pose proof (munch_refl [(A, A + 128)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  do 2 zs. br_false.
  do 12 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

End Read.
