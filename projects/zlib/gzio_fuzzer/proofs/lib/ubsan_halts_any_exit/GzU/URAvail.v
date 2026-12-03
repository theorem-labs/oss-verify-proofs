(* SPDX-License-Identifier: MIT *)
(** * GzU.URAvail — U4: gz_avail and gz_load (zlib 1.3.1 gzread.c) on gzio's UBSan image ([usegs]), the
    machine segments of the empty-file paths, from GzR.RAvail

    On the UBSan image gz_load is a function of its own ([GzPcU.GZ_LOAD_PC_U]); [GzR.RAvail] walks it inlined in
    gz_avail.
    gz_load at 0x19278 (its 48-byte frame holds s4..s0 and ra):
    - [gld_to_read]: the frame, [*have = 0], the alignment checks on [have] and on the state, the wrap / NULL check on
      [buf + *have]; then read(fd, buf, min(len, 2^30));
    - [gld_after_read0]: that read returned 0: [eof = 1]; return 0.
    gz_avail at 0x194fc (its 32-byte frame holds s0 and ra, and gz_load's [got] at sp + 12), with [avail_in = 0]
    (always so on an empty file):
    - [gau_fatal]: a serious error recorded: return -1;
    - [gau_eof]: [eof] set: return 0;
    - [gau_to_load]: otherwise the wrap / NULL check on [in + avail_in]; then gz_load(state, in, size, &got);
    - [gau_after_load0]: gz_load returned 0 and [got] is 0: [next_in = in], [avail_in = 0]; return 0.
    The state is the 128-byte head of [GzRel.gz_head] at [A] and the z_stream's public part at [A + 128].  The
    alignment checks close by [UTrap.utrap_close] from [A mod 16 = 0] and [H mod 4 = 0]; the wrap / NULL checks
    from the pointers' ranges. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGiPcs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_GLD_READ_RET : Z := 0x197f0.   (* return from read in gz_load *)
Definition PC_GAU_LOAD_RET : Z := 0x19b2c.   (* return from gz_load in gz_avail *)

(* UBSan's wrap / NULL checks ([add], then [bltu]; [snez] / [seqz] of two pointers, [xor]ed), as GzU/UGzVprintf
   closes them *)
Local Ltac utrap_cmp K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].
Lemma land_ones64_a : forall v, Z.land v 18446744073709551615 = v mod 18446744073709551616.
Proof. intros v. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_ones32_a : forall v, Z.land v 4294967295 = v mod 4294967296.
Proof. intros v. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. Qed.
Local Ltac upre K := rewrite ?land_ones64_a, ?land_ones32_a in K; rewrite ?zb_lxor_ones in K by lia.
Local Ltac utrap_slt K := exfalso; upre K; slt_norm K; lia.
Local Ltac utrap_lin K := exfalso; upre K; lia.
Local Ltac ubrx := let K := fresh "K" in brf K; try first [utrap_close K | utrap_cmp K | utrap_slt K | utrap_lin K]; try clear K.

Section Avail.
Variables (A lo : Z).
Variables (have nxt pos mode fd path size want inp outp direct how start past level strategy reset skip seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti no ao to : Z) (zp1 zp2 : list byte).

Local Notation head eof err := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level
                                       strategy reset skip seek err msg pad0 pad1).
(** 1.4: gz_load stores 0 into [again] (pad0's bytes [8,12)) first. *)
Local Notation headp eof err := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level
                                       strategy reset skip seek err msg (pad0_ag 0 pad0) pad1).
Local Notation zpub := (zs_head ni 0 ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : 0x3fae0 <= lo.

(* ------------------------------------------------------------------------- *)
(* gz_load                                                                   *)
(* ------------------------------------------------------------------------- *)

(** At read's entry from gz_load: a0 = fd, a1 = buf, a2 = min(len, 2^30), ra = the return into gz_load; gz_load's
    64-byte frame holds the callee-saved registers, [*have] is 0, [again] is 0, errno (tp - 164) is 0. *)
Definition gld_at_read (eof err H Bf len : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 x21 t3 t4 t5 t6 m' j,
    ms' = MS (mkR (wz PC_GLD_READ_RET) (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz A) (wz H) (wz fd) (wz Bf)
                  (wz (Z.min len GZ_MAXPUT)) a3 a4 a5 a6 a7 (wz (bv_unsigned tp + -164)) (wz len) (wz Bf) x21 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6)
             F (wz GI_READ) fc None m' (seg_rom usegs)
    /\ rw_cells usegs m' (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk usegs m' lo (bv_unsigned sp + -64)
    /\ rw_cells usegs m' A (headp eof err) /\ rw_cells usegs m' H [C4 (wz 0)]
    /\ rw_cells usegs m' (bv_unsigned tp + -164) [C4 (wz 0)]
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (H, H + 4); (A, A + 136); (bv_unsigned tp + -164, bv_unsigned tp + -160)]
             m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

Lemma gld_to_read : forall (eof err H Bf len : Z) (j : list byte) (ev : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  A mod 16 = 0 -> H mod 4 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  bv_unsigned sp <= H -> H + 4 < 2^63 ->
  rw_cells usegs m A (head eof err) -> rw_cells usegs m H [CB 4 j] ->
  rw_cells usegs m (bv_unsigned tp + -164) [C4 ev] -> 164 < bv_unsigned tp -> bv_unsigned tp mod 4 = 0 ->
  bv_unsigned tp + -160 <= lo -> (bv_unsigned tp + -160 <= A \/ A + GZ_STATE_SIZE <= bv_unsigned tp + -164) ->
  0 <= len < 2^31 -> 0 <= Bf < 2^64 -> 0 <= fd < 2^31 ->
  mem_inv usegs m ->
  evt usegs (gld_at_read eof err H Bf len ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len) (wz H) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZ_LOAD_PC_U) fc None m (seg_rom usegs)).
Proof using Hlo HAlo HA.
  intros until m. intros HAal HHal STK LO1 SP63 HH1 HH2 GH HC ER TP1 TP2 TP3 TP4 HL HB HFD MI.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (H, H + 4); (A, A + 136);
                          (bv_unsigned tp + -164, bv_unsigned tp + -160)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof ltac:(eapply gz_head_pad0_len; exact GH) as L12.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo, TP4.
  unfold GZ_LOAD_PC_U. carve_frame 64%nat STK.
  do 11 zs. ubrx.
  replace (Z.land A 7) with 0 by (rewrite land7_mod; lia).
  do 9 zs. ubrx. (tryif (let n := numgoals in guard n = 1) then idtac else fail 1 "chk1").
  do 3 zs. ubrx. (tryif (let n := numgoals in guard n = 1) then idtac else fail 1 "chk2").
  do 3 zs. ubrx. (tryif (let n := numgoals in guard n = 1) then idtac else fail 1 "chk3").
  replace (Z.land H 3) with 0 by (rewrite land3_mod; lia).
  do 6 zs. ubrx. (tryif (let n := numgoals in guard n = 1) then idtac else fail 1 "chk4").
  do 3 zs. ubrx.
  do 3 zs.
  let K := fresh "K" in brf K.
  - do 2 zs.
    replace (len - 0) with (Z.min len GZ_MAXPUT) by (unfold GZ_MAXPUT in *; lia).
    replace (0 + Bf) with Bf by lia.
    apply evt_done. unfold gld_at_read. do 15 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [eapply head_again_set; [exact L12| exact GH]|].
    split; [eassumption|]. split; [eassumption|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - do 3 zs.
    replace (wz 1073741824) with (wz (Z.min len GZ_MAXPUT)) by (f_equal; unfold GZ_MAXPUT in *; lia).
    replace (0 + Bf) with Bf by lia.
    apply evt_done. unfold gld_at_read. do 15 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [eapply head_again_set; [exact L12| exact GH]|].
    split; [eassumption|]. split; [eassumption|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** read returned 0: [eof] is set; gz_load returns 0. *)
Lemma gld_after_read0 : forall (eof err H : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 x18 x19 x20 x21 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -64) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (headp eof err) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(A, A + 136)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
               /\ stk usegs m' lo (bv_unsigned sp)
               /\ rw_cells usegs m' A (headp 1 err))
    (MS (mkR (wz PC_GLD_READ_RET) (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz A) (wz H) (wz 0) a1 a2 a3 a4 a5 a6 a7
             x18 x19 x20 x21 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLD_READ_RET) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros FR STK LO1 SP63 GH MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLD_READ_RET. do 2 zs. br_true. zs. br_false.
  do 4 zs.
  do 7 zs. release_frame FR STK (bv_unsigned sp). do 2 zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  unfold gz_head; exact GH.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_avail                                                                  *)
(* ------------------------------------------------------------------------- *)

(** The return of gz_avail with the head [hd] and result [r]: callee-saved registers back. *)
Definition gau_ret (hd : list cell) (r : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' A hd.

Lemma gau_eof : forall (eof err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head eof err) ->
  (err = Z_OK \/ err = Z_BUF_ERROR) -> eof <> 0 -> - 2^31 <= eof < 2^31 ->
  mem_inv usegs m ->
  evt usegs (gau_ret (head eof err) 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros HAal STK LO1 SP63 GH HE HEOF HEOFr MI.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in HE.
  unfold GZ_AVAIL. carve_frame 32%nat STK.
  destruct HE as [HE|HE]; subst err.
  - do 5 zs. ubrx. do 2 zs. br_true. do 2 zs. br_false. zs.
    do 3 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold gau_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold gz_head. exact GH.
  - do 5 zs. ubrx. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. zs.
    do 3 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold gau_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold gz_head. exact GH.
Qed.

Lemma gau_fatal : forall (eof err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head eof err) ->
  err <> Z_OK -> err <> Z_BUF_ERROR -> - 2^31 <= err < 2^31 ->
  mem_inv usegs m ->
  evt usegs (gau_ret (head eof err) (-1) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros HAal STK LO1 SP63 GH HE1 HE2 HEr MI.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in HE1, HE2.
  unfold GZ_AVAIL. carve_frame 32%nat STK.
  do 5 zs. ubrx. do 2 zs. br_false. do 2 zs. br_true. zs.
  do 3 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold gau_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold gz_head. exact GH.
Qed.

(** At gz_load's entry from gz_avail: a0 = the state, a1 = in, a2 = size, a3 = &got (sp + 12 of gz_avail's frame);
    gz_avail's frame holds s0 and ra. *)
Definition gau_at_load (err : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 m' j,
    ms' = MS (mkR (wz PC_GAU_LOAD_RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1 (wz A) (wz inp) (wz size)
                  (wz (bv_unsigned sp + -20)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GZ_LOAD_PC_U) fc None m' (seg_rom usegs)
    /\ rw_cells usegs m' (bv_unsigned sp + -32) [CB 16 j; C8 s0; C8 ra]
    /\ stk usegs m' lo (bv_unsigned sp + -32)
    /\ rw_cells usegs m' A (head 0 err) /\ rw_cells usegs m' (A + 136) zpub
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

Lemma gau_to_load : forall (err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head 0 err) -> rw_cells usegs m (A + 136) zpub ->
  (err = Z_OK \/ err = Z_BUF_ERROR) -> 0 < size < 2^30 -> 0 <= inp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (gau_at_load err ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros HAal STK LO1 SP63 GH ZP HE HS HIN MI.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in HE.
  unfold GZ_AVAIL. carve_frame 32%nat STK.
  destruct HE as [HE|HE]; subst err.
  - do 5 zs. ubrx. do 2 zs. br_true. do 2 zs. br_true. do 2 zs. br_true.
    do 4 zs. ubrx. do 4 zs. ubrx. do 5 zs. rewrite Z.sub_0_r.
    apply evt_done. unfold gau_at_load. do 13 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|]. split; [unfold zs_head; exact ZP|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - do 5 zs. ubrx. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true. do 2 zs. br_true.
    do 4 zs. ubrx. do 4 zs. ubrx. do 5 zs. rewrite Z.sub_0_r.
    apply evt_done. unfold gau_at_load. do 13 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|]. split; [unfold zs_head; exact ZP|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_load returned 0 and [got] is 0: [next_in = in], [avail_in] stays 0; gz_avail returns 0. *)
Lemma gau_after_load0 : forall (err : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 12 j; C4 (wz 0); C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head 1 err) -> rw_cells usegs m (A + 136) zpub ->
  0 <= inp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(A, A + 184)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
               /\ stk usegs m' lo (bv_unsigned sp)
               /\ rw_cells usegs m' A (head 1 err) /\ rw_cells usegs m' (A + 136) (zs_head inp 0 ti no ao to zp1 zp2))
    (MS (mkR (wz PC_GAU_LOAD_RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAU_LOAD_RET) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros FR STK LO1 SP63 GH ZP HIN MI.
  pose proof (munch_refl [(A, A + 184)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GAU_LOAD_RET. do 3 zs. br_false.
  do 7 zs.
  do 3 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [unfold gz_head; exact GH| unfold zs_head; exact ZP].
Qed.

End Avail.
