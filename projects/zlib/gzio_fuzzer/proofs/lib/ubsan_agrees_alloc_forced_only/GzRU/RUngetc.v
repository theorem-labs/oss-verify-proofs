(* SPDX-License-Identifier: MIT *)
(** * GzRU.RUngetc — gzungetc (zlib 1.4 gzread.c) on gzio_fuzzer's plain image: the machine segments

    gzungetc at 0x1fd7c (frame 32: s2, s1, s0, ra; s0 = the character, a C int; s1 = the state; s2 = -1 in the
    skip loop), with gz_skip inlined (its loop at 0x1fe40).  The segments run between its calls (gz_look, gz_error,
    gz_fetch); each starts at the entry, at a return address or at a join point and stops at the next call's entry,
    at a join point or at gzungetc's return:
    - [gun_null] (file NULL) and [gun_notread] (mode is not GZ_READ): -1;
    - [gun_to_look]: a fresh read state (how = LOOK, x.have = 0): gz_look(state), which returns to the entry test
      [GUN_J1]; [gun_entry_j1]: any other read state, to [GUN_J1];
    - at [GUN_J1], 1.4's entry test: [gun_j1_refused] (a serious error with no stall and no output buffer: -1),
      [gun_j1_go] (else on to the stall test [GUN_J2]);
    - at [GUN_J2]: [gun_j2_noag] (no stall: to the skip test [GUN_SK]), [gun_j2_unst] (gz_error(state, Z_OK, NULL),
      which returns to [GUN_SK]);
    - at [GUN_SK]: [gun_sk_none] (no skip pending: to the exit [GUN_EXIT]), [gun_sk_loop] (to the skip loop);
    - the skip loop at [GUN_L] (a0 = the bytes left to skip, the same as state->skip): [gun_L_done] / [gun_L_more]
      (x.have bytes skipped; out if that was all), [gun_L_fetch] / [gun_L_fetch_in] (gz_fetch(state)),
      [gun_L_eof_go] / [gun_L_eof_err] (the end of the input: gz_error(state, Z_BUF_ERROR, "unexpected end of
      file") inside a gzip member with no error yet; on to [PC_GUN_PAST]);
    - after gz_fetch: [gun_fetch_more] / [gun_fetch_done] (round again, or out), [gun_fetch_fail] (it failed with no
      output: -1);
    - at [PC_GUN_PAST]: past = 1, skip = 0, then [gun_past_push] (to the push) or [gun_past_neg] (c < 0: -1);
    - at [GUN_EXIT]: [gun_exit_neg] (c < 0: -1), [gun_exit_push];
    - at the push [GUN_PUSH]: [gun_push_empty] (the byte at the end of out), [gun_push_full] / [gun_after_err] (no
      room: gz_error(state, Z_DATA_ERROR, "out of room to push characters") unless a serious error is pending, -1),
      [gun_push_keep] (no room with a serious error pending: -1), [gun_push_insert] (the byte before x.next),
      [gun_push_to_slide] (x.next at out: on to the slide's byte loop [GUN_SL], walked in [GzRU.RUngSlide]).
    The state is [RLook.glk_hd] at [A] (again as a word) and the z_stream's public part ([GzRel.zs_head]) at
    [A + 136]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import RLook RFetch RDecomp14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Z_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_UNGETC : Z := 0x1fe80.
Definition GUN_J1 : Z := 0x1fec8.         (* the entry test; gz_look's return *)
Definition GUN_J2 : Z := 0x1fee8.         (* past the entry test: the stall test *)
Definition GUN_SK : Z := 0x1ff00.         (* the skip test; gz_error(Z_OK)'s return *)
Definition GUN_L : Z := 0x1ff44.          (* the skip loop's head *)
Definition PC_GUN_FETCH : Z := 0x1ff74.   (* return from gz_fetch, in the skip loop *)
Definition GUN_EXIT : Z := 0x1ff88.       (* the skip loop's exit: c < 0 ? *)
Definition GUN_PUSH : Z := 0x1ff8c.       (* the push *)
Definition PC_GUN_ERR : Z := 0x1ffc8.     (* return from gz_error(Z_DATA_ERROR) *)
Definition PC_GUN_PAST : Z := 0x20034.    (* the end of the input: past = 1, skip = 0 (gz_error's return) *)
Definition GUN_SL : Z := 0x20078.         (* the slide's byte loop *)
Definition A_MSG_NOROOM : Z := 0x104ae.   (* "out of room to push characters" *)

(** Branches on signed compares of [wz] values in the int64 range. *)
Ltac br_strue := let K := fresh "K" in if_cases K; br_norm K; rewrite ?Z_dkit.signed_wz in K by lia; [clear K | exfalso; lia].
Ltac br_sfalse := let K := fresh "K" in if_cases K; br_norm K; rewrite ?Z_dkit.signed_wz in K by lia; [exfalso; lia | clear K].

(** [sllw a0, a0, 1] of [size] (below 2^30): [2 size]. *)
Lemma gun_swrap2 : forall s, 0 <= s < 2^30 -> bv_swrap 32 (Z.shiftl s 1) mod 18446744073709551616 = 2 * s.
Proof.
  intros s Hs. rewrite Z.shiftl_mul_pow2 by lia.
  unfold bv_swrap, bv_wrap. replace (bv_half_modulus 32) with 2147483648 by reflexivity.
  replace (bv_modulus 32) with 4294967296 by reflexivity.
  rewrite (Z.mod_small (s * 2 ^ 1 + 2147483648) 4294967296) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

Ltac br_wtrue := let K := fresh "K" in if_cases K; br_norm K; rewrite ?gun_swrap2 in K by lia; [clear K | exfalso; lia].
Ltac br_wfalse := let K := fresh "K" in if_cases K; br_norm K; rewrite ?gun_swrap2 in K by lia; [exfalso; lia | clear K].

(** The byte [sb] stores of the character [c]. *)
Lemma gun_byte : forall c, 0 <= c < 2^31 -> Z_to_bv 8 (bv_unsigned (wz c)) = Z_to_bv 8 c.
Proof. intros c Hc. rewrite unsigned_lit by lia. reflexivity. Qed.

Section Ungetc.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct jk how ag start eof level strategy reset err msg : Z).
Variables (pa pd pad1 : list byte).

Local Notation head have nxt pos past skip :=
  (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err
          msg pa pd pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : 0x60000 <= lo.

(** gzungetc's frame: s2, s1, s0, ra. *)
Definition gun_frame (m : mem) (sp ra s0 s1 s2 : word) : Prop :=
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra].

(** In the body at [pc]: s0 = the character [cw], s1 = the state, s2 = [s2v]; the frame and the stack below it;
    [P] of the memory, written only inside [W]. *)
Definition gun_body (W : list (Z * Z)) (pc : Z) (cw s2v : word) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                  s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pc) fc None m' (seg_rom psegs)
    /\ gun_frame m' sp ra s0 s1 s2 /\ stk psegs m' lo (bv_unsigned sp + -32)
    /\ P m'
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

(** At the skip loop's head: a0 = [skip] (the bytes left, as in state->skip), s2 = -1. *)
Definition gun_loop (W : list (Z * Z)) (skip : Z) (cw : word) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) (wz skip) a1 a2 a3 a4 a5 a6 a7
                  (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GUN_L) fc None m' (seg_rom psegs)
    /\ gun_frame m' sp ra s0 s1 s2 /\ stk psegs m' lo (bv_unsigned sp + -32)
    /\ P m'
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

(** At a callee's entry from gzungetc: return address [ret], arguments a0..a2 as [args] says. *)
Definition gun_at (W : list (Z * Z)) (ret pc : Z) (args : word -> word -> word -> Prop) (cw s2v : word) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz ret) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                  s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pc) fc None m' (seg_rom psegs)
    /\ args a0 a1 a2
    /\ gun_frame m' sp ra s0 s1 s2 /\ stk psegs m' lo (bv_unsigned sp + -32)
    /\ P m'
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

(** At the slide's byte loop with nothing moved yet: a0 = out + 2 size, a2 = out + [have]. *)
Definition gun_sl (W : list (Z * Z)) (have : Z) (cw s2v : word) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists x1 t0 t1 t2 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) (wz (outp + 2 * size)) a1 (wz (outp + have))
                  a3 a4 a5 a6 a7 s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GUN_SL) fc None m' (seg_rom psegs)
    /\ gun_frame m' sp ra s0 s1 s2 /\ stk psegs m' lo (bv_unsigned sp + -32)
    /\ P m'
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

(** gzungetc's return with result [r]. *)
Definition gun_ret (W : list (Z * Z)) (r : Z) (P : mem -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ P m'.

Ltac gun_start W :=
  let MU := fresh "MU" in let WM := fresh "WM" in
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl W m) as MU; pose proof (wmono_refl psegs m) as WM
  end.

(** The return path from 0x1ff40 (li s0, -1): -1 in a0, the frame popped. *)
Ltac gun_pop FR STK sp :=
  do 7 zs; release_frame FR STK (bv_unsigned sp); zs.

Ltac gun_ret_done :=
  apply evt_done; unfold gun_ret; do 15 eexists; split; [reflexivity|].

Ltac gun_body_done FR STK :=
  apply evt_done; unfold gun_body; do 17 eexists; split; [reflexivity|];
  split; [exact FR|]; split; [exact STK|].

Ltac gun_loop_done FR STK :=
  apply evt_done; unfold gun_loop; do 16 eexists; split; [reflexivity|];
  split; [exact FR|]; split; [exact STK|].

Ltac gun_at_done FR STK :=
  apply evt_done; unfold gun_at; do 16 eexists; split; [reflexivity|];
  split; [repeat split; reflexivity|]; split; [exact FR|]; split; [exact STK|].

(* ------------------------------------------------------------------------- *)
(* Entry                                                                     *)
(* ------------------------------------------------------------------------- *)

(** file = NULL: -1 (the frame is pushed and popped first). *)
Lemma gun_null : forall (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  mem_inv psegs m ->
  evt psegs (gun_ret [(lo, bv_unsigned sp)] (-1) (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 cw (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_UNGETC) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 MI. gun_start [(lo, bv_unsigned sp)].
  unfold GZ_UNGETC. carve_frame 32%nat STK.
  do 6 zs. br_true. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  gun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact I].
Qed.

(** Not a read state: -1. *)
Lemma gun_notread : forall (have nxt pos past skip : Z) (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) ->
  - 2^31 <= mode < 2^31 -> mode <> GZ_READ ->
  mem_inv psegs m ->
  evt psegs (gun_ret [(lo, bv_unsigned sp)] (-1) (fun m' => rw_cells psegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 cw (wz A) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_UNGETC) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HM NR MI. gun_start [(lo, bv_unsigned sp)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_READ in NR.
  unfold GZ_UNGETC. carve_frame 32%nat STK.
  do 6 zs. br_false. do 6 zs. br_true. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  gun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

(** A fresh read state: gz_look(state), returning to the entry test. *)
Lemma gun_to_look : forall (nxt pos past skip : Z) (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head 0 nxt pos past skip) ->
  mode = GZ_READ -> how = LOOK ->
  mem_inv psegs m ->
  evt psegs (gun_at [(lo, bv_unsigned sp)] GUN_J1 GZ_LOOK (fun a0 _ _ => a0 = wz A) cw s2
               (fun m' => rw_cells psegs m' A (head 0 nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 cw (wz A) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_UNGETC) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH EM EH MI. gun_start [(lo, bv_unsigned sp)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. subst mode how. unfold GZ_READ, LOOK in GH.
  unfold GZ_UNGETC, GUN_J1, GZ_LOOK. carve_frame 32%nat STK.
  do 6 zs. br_false. do 6 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs.
  apply evt_done. unfold gun_at. do 16 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd, GZ_READ, LOOK; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** A read state that is not fresh: on to the entry test. *)
Lemma gun_entry_j1 : forall (have nxt pos past skip : Z) (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) ->
  mode = GZ_READ -> - 2^31 <= how < 2^31 -> - 2^31 <= have < 2^31 -> (how <> LOOK \/ have <> 0) ->
  mem_inv psegs m ->
  evt psegs (gun_body [(lo, bv_unsigned sp)] GUN_J1 cw s2 (fun m' => rw_cells psegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 cw (wz A) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_UNGETC) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH EM HH HV NF MI. gun_start [(lo, bv_unsigned sp)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. subst mode. unfold GZ_READ in GH. unfold LOOK in NF.
  unfold GZ_UNGETC, GUN_J1. carve_frame 32%nat STK.
  do 6 zs. br_false. do 6 zs. br_false. do 2 zs.
  destruct (Z.eq_dec how 0) as [E0|E0].
  - assert (have <> 0) by (destruct NF; [contradiction| assumption]).
    br_false. do 2 zs. br_true.
    gun_body_done FR STK. split; [unfold glk_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_true.
    gun_body_done FR STK. split; [unfold glk_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The entry test, the stall clear and the skip test                         *)
(* ------------------------------------------------------------------------- *)

(** The entry test passes: err is Z_OK or Z_BUF_ERROR, or a stall, or an output buffer; on to the stall test. *)
Lemma gun_j1_go : forall (have nxt pos past skip : Z) (cw x18 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) ->
  - 2^31 <= err < 2^31 -> - 2^31 <= ag < 2^31 -> - 2^31 <= size < 2^31 ->
  (err = Z_OK \/ err = Z_BUF_ERROR \/ ag <> 0 \/ size <> 0) ->
  mem_inv psegs m ->
  evt psegs (gun_body [] GUN_J2 cw x18 (fun m' => rw_cells psegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_J1) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HE HG HS OK MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in OK.
  unfold GUN_J1, GUN_J2. do 3 zs.
  destruct (Z.eq_dec err (-5)) as [E5|N5];
    [br_true
    | br_false; zs; destruct (Z.eq_dec err 0) as [E0|N0];
      [br_true
      | br_false; do 2 zs; destruct (Z.eq_dec ag 0) as [G0|G0];
        [assert (size <> 0) by (destruct OK as [E|[E|[E|E]]]; [contradiction|contradiction|contradiction|exact E]);
         br_false; do 2 zs; br_false
        | br_true]]].
  all: gun_body_done FR STK.
  all: split; [unfold glk_hd; exact GH|].
  all: split; [exact MU|]; split; [exact WM| eassumption].
Qed.

(** The entry test refuses (a serious error, no stall, no output buffer): -1. *)
Lemma gun_j1_refused : forall (have nxt pos past skip : Z) (cw x18 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) ->
  - 2^31 <= err < 2^31 -> err <> Z_OK -> err <> Z_BUF_ERROR -> ag = 0 -> size = 0 ->
  mem_inv psegs m ->
  evt psegs (gun_ret [] (-1) (fun m' => rw_cells psegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_J1) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HE N0 N5 G0 S0 MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in N0, N5. subst ag size.
  unfold gun_frame in FR. unfold GUN_J1.
  do 3 zs. br_false. zs. br_false. do 2 zs. br_false. do 2 zs. br_true. gun_pop FR STK sp.
  gun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

(** No stall: on to the skip test. *)
Lemma gun_j2_noag : forall (have nxt pos past skip : Z) (cw x18 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) -> ag = 0 ->
  mem_inv psegs m ->
  evt psegs (gun_body [] GUN_SK cw x18 (fun m' => rw_cells psegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_J2) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH G0 MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. subst ag.
  unfold GUN_J2, GUN_SK. do 2 zs. br_true.
  gun_body_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** A stall: gz_error(state, Z_OK, NULL), returning to the skip test. *)
Lemma gun_j2_unst : forall (have nxt pos past skip : Z) (cw x18 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) -> - 2^31 <= ag < 2^31 -> ag <> 0 ->
  mem_inv psegs m ->
  evt psegs (gun_at [] GUN_SK GZ_ERROR_FN (fun a0 a1 a2 => a0 = wz A /\ a1 = wz 0 /\ a2 = wz 0) cw x18
               (fun m' => rw_cells psegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_J2) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HG G0 MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GUN_J2, GUN_SK, GZ_ERROR_FN. do 2 zs. br_false. do 4 zs.
  gun_at_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** No skip pending: on to the exit. *)
Lemma gun_sk_none : forall (have nxt pos past : Z) (cw x18 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past 0) ->
  mem_inv psegs m ->
  evt psegs (gun_body [] GUN_EXIT cw x18 (fun m' => rw_cells psegs m' A (head have nxt pos past 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_SK) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GUN_SK, GUN_EXIT. do 2 zs. br_true.
  gun_body_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** A skip pending: s2 := -1, the skip loop. *)
Lemma gun_sk_loop : forall (have nxt pos past skip : Z) (cw x18 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) -> 0 < skip < 2^63 ->
  mem_inv psegs m ->
  evt psegs (gun_loop [] skip cw (fun m' => rw_cells psegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_SK) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HK MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GUN_SK, GUN_L. do 2 zs. br_false. do 2 zs.
  gun_loop_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The skip loop                                                             *)
(* ------------------------------------------------------------------------- *)

(** x.have covers what is left ([skip <= x.have]): skip that, out of the loop. *)
Lemma gun_L_done : forall (have nxt pos past skip : Z) (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) ->
  0 < skip <= have -> have < 2^31 -> 0 <= nxt < 2^63 -> - 2^62 <= pos < 2^62 ->
  mem_inv psegs m ->
  evt psegs (gun_body [(A, A + GZ_OFF_STRM)] GUN_EXIT cw (wz (-1))
               (fun m' => rw_cells psegs m' A (head (have - skip) (nxt + skip) (pos + skip) past 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) (wz skip) a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_L) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HK HH HN HP MI. gun_start [(A, A + GZ_OFF_STRM)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in MU. unfold gun_frame in FR.
  unfold GUN_L, GUN_EXIT.
  assert (HKm : skip mod 4294967296 = skip) by (apply Z.mod_small; lia).
  destruct (Z_lt_dec skip have) as [LT|GE].
  - do 2 zs. br_false. do 2 zs. br_strue. do 13 zs. rewrite ?HKm in *. rewrite ?Z.sub_diag in *. br_true.
    gun_body_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
  - assert (EK : skip = have) by lia. subst skip.
    do 2 zs. br_false. do 2 zs. br_sfalse. do 15 zs. rewrite ?HKm in *. rewrite ?Z.sub_diag in *. br_true.
    gun_body_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** More left than x.have ([x.have < skip]): skip x.have bytes, round again. *)
Lemma gun_L_more : forall (have nxt pos past skip : Z) (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) ->
  0 < have < skip -> have < 2^31 -> skip < 2^63 -> 0 <= nxt < 2^63 -> - 2^62 <= pos < 2^62 ->
  mem_inv psegs m ->
  evt psegs (gun_loop [(A, A + GZ_OFF_STRM)] (skip - have) cw
               (fun m' => rw_cells psegs m' A (head 0 (nxt + have) (pos + have) past (skip - have)))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) (wz skip) a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_L) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HH HH2 HK HN HP MI. gun_start [(A, A + GZ_OFF_STRM)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in MU. unfold gun_frame in FR.
  unfold GUN_L.
  assert (HHm : have mod 4294967296 = have) by (apply Z.mod_small; lia).
  do 2 zs. br_false. do 2 zs. br_sfalse. do 15 zs. rewrite ?HHm in *. rewrite ?Z.sub_diag in *. br_false.
  gun_loop_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** x.have = 0 and eof = 0: gz_fetch(state). *)
Lemma gun_L_fetch : forall (nxt pos past skip : Z) (cw a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head 0 nxt pos past skip) ->
  eof = 0 ->
  mem_inv psegs m ->
  evt psegs (gun_at [] PC_GUN_FETCH GZ_FETCH (fun a0 _ _ => a0 = wz A) cw (wz (-1))
               (fun m' => rw_cells psegs m' A (head 0 nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_L) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HE MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. subst eof.
  unfold GUN_L, PC_GUN_FETCH, GZ_FETCH. do 2 zs. br_true. do 2 zs. br_true. do 2 zs.
  apply evt_done. unfold gun_at. do 16 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** x.have = 0, eof set and input pending: gz_fetch(state). *)
Lemma gun_L_fetch_in : forall (nxt pos past skip ni ai ti no ao to : Z) (p1 p2 : list byte) (cw a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head 0 nxt pos past skip) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni ai ti no ao to p1 p2) ->
  - 2^31 <= eof < 2^31 -> eof <> 0 -> 0 < ai < 2^31 ->
  mem_inv psegs m ->
  evt psegs (gun_at [] PC_GUN_FETCH GZ_FETCH (fun a0 _ _ => a0 = wz A) cw (wz (-1))
               (fun m' => rw_cells psegs m' A (head 0 nxt pos past skip)
                          /\ rw_cells psegs m' (A + GZ_OFF_STRM) (zs_head ni ai ti no ao to p1 p2))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_L) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZS HEr HE HI MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold zs_head in ZS. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in ZS.
  unfold GUN_L, PC_GUN_FETCH, GZ_FETCH.
  do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_false. do 2 zs.
  apply evt_done. unfold gun_at. do 16 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact FR|]. split; [exact STK|].
  split; [unfold glk_hd, zs_head, GZ_OFF_STRM; split; [exact GH| exact ZS]|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** x.have = 0 at the end of the input, not a gzip member or an error already set: on to [PC_GUN_PAST]. *)
Lemma gun_L_eof_go : forall (nxt pos past skip ni ti no ao to : Z) (p1 p2 : list byte) (cw a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head 0 nxt pos past skip) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  - 2^31 <= eof < 2^31 -> eof <> 0 -> - 2^31 <= how < 2^31 -> - 2^31 <= err < 2^31 -> (how <> GZIP \/ err <> 0) ->
  mem_inv psegs m ->
  evt psegs (gun_body [] PC_GUN_PAST cw (wz (-1))
               (fun m' => rw_cells psegs m' A (head 0 nxt pos past skip)
                          /\ rw_cells psegs m' (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_L) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZS HEr HE HW HR HN MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold zs_head in ZS. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in ZS.
  unfold GZIP in HN. unfold GUN_L, PC_GUN_PAST.
  do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_true. do 3 zs.
  destruct (Z.eq_dec how 2) as [E2|N2].
  - assert (Hr : err <> 0) by (destruct HN as [N|N]; [contradiction| exact N]). subst how.
    br_false. do 2 zs. br_true.
    gun_body_done FR STK. split; [unfold glk_hd, zs_head, GZ_OFF_STRM; split; [exact GH| exact ZS]|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_true.
    gun_body_done FR STK. split; [unfold glk_hd, zs_head, GZ_OFF_STRM; split; [exact GH| exact ZS]|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** x.have = 0 at the end of the input inside a gzip member with no error yet: gz_error(state, Z_BUF_ERROR,
    "unexpected end of file"), returning to [PC_GUN_PAST]. *)
Lemma gun_L_eof_err : forall (nxt pos past skip ni ti no ao to : Z) (p1 p2 : list byte) (cw a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head 0 nxt pos past skip) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  - 2^31 <= eof < 2^31 -> eof <> 0 -> how = GZIP -> err = 0 ->
  mem_inv psegs m ->
  evt psegs (gun_at [] PC_GUN_PAST GZ_ERROR_FN (fun a0 a1 a2 => a0 = wz A /\ a1 = wz (-5) /\ a2 = wz GDC_MSG_EOF)
               cw (wz (-1))
               (fun m' => rw_cells psegs m' A (head 0 nxt pos past skip)
                          /\ rw_cells psegs m' (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_L) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZS HEr HE HW HR MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold zs_head in ZS. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in ZS.
  unfold GZIP in HW. subst how err.
  unfold GUN_L, PC_GUN_PAST, GZ_ERROR_FN, GDC_MSG_EOF.
  do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_true. do 3 zs. br_false. do 2 zs. br_false. do 5 zs.
  gun_at_done FR STK. split; [unfold glk_hd, zs_head, GZ_OFF_STRM; split; [exact GH| exact ZS]|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_fetch returned [r]: unless it failed with no output, round again while skip is left. *)
Lemma gun_fetch_more : forall (r have nxt pos past skip : Z) (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) ->
  - 2^31 <= r < 2^31 -> - 2^31 <= have < 2^31 -> (r <> -1 \/ have <> 0) -> 0 < skip < 2^63 ->
  mem_inv psegs m ->
  evt psegs (gun_loop [] skip cw (fun m' => rw_cells psegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GUN_FETCH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HR HH OK HK MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GUN_FETCH, GUN_L. zs.
  destruct (Z.eq_dec r (-1)) as [E1|N1].
  - assert (have <> 0) by (destruct OK; [contradiction| assumption]). subst r.
    br_false. do 2 zs. br_false. do 2 zs. br_true.
    gun_loop_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
  - br_true. do 2 zs. br_true.
    gun_loop_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_fetch returned [r], no skip left (state->skip is 0): out of the loop. *)
Lemma gun_fetch_done : forall (r have nxt pos past : Z) (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past 0) ->
  - 2^31 <= r < 2^31 -> - 2^31 <= have < 2^31 -> (r <> -1 \/ have <> 0) ->
  mem_inv psegs m ->
  evt psegs (gun_body [] GUN_EXIT cw (wz (-1)) (fun m' => rw_cells psegs m' A (head have nxt pos past 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GUN_FETCH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HR HH OK MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GUN_FETCH, GUN_EXIT. zs.
  destruct (Z.eq_dec r (-1)) as [E1|N1].
  - assert (have <> 0) by (destruct OK; [contradiction| assumption]). subst r.
    br_false. do 2 zs. br_false. do 2 zs. br_false.
    gun_body_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
  - br_true. do 2 zs. br_false.
    gun_body_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_fetch failed with no output: -1. *)
Lemma gun_fetch_fail : forall (nxt pos past skip : Z) (cw : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head 0 nxt pos past skip) ->
  mem_inv psegs m ->
  evt psegs (gun_ret [] (-1) (fun m' => rw_cells psegs m' A (head 0 nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GUN_FETCH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold gun_frame in FR.
  unfold PC_GUN_FETCH. zs. br_false. do 2 zs. br_true. gun_pop FR STK sp.
  gun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

(** At the end of the input (gz_error's return or straight on): past = 1, skip = 0; then c >= 0: the push. *)
Lemma gun_past_push : forall (have nxt pos past skip c : Z) (x18 a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) -> 0 <= c < 2^31 ->
  mem_inv psegs m ->
  evt psegs (gun_body [(A, A + GZ_OFF_STRM)] GUN_PUSH (wz c) x18
               (fun m' => rw_cells psegs m' A (head have nxt pos 1 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GUN_PAST) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HC MI. gun_start [(A, A + GZ_OFF_STRM)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in MU. unfold gun_frame in FR.
  unfold PC_GUN_PAST, GUN_PUSH. do 4 zs. br_strue.
  gun_body_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** At the end of the input: past = 1, skip = 0; then c < 0: -1. *)
Lemma gun_past_neg : forall (have nxt pos past skip c : Z) (x18 a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) -> - 2^31 <= c < 0 ->
  mem_inv psegs m ->
  evt psegs (gun_ret [(A, A + GZ_OFF_STRM)] (-1) (fun m' => rw_cells psegs m' A (head have nxt pos 1 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GUN_PAST) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HC MI. gun_start [(A, A + GZ_OFF_STRM)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in MU. unfold gun_frame in FR.
  unfold PC_GUN_PAST. do 4 zs. br_sfalse. gun_pop FR STK sp.
  gun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

(* ------------------------------------------------------------------------- *)
(* The exit and the push                                                     *)
(* ------------------------------------------------------------------------- *)

(** The exit, c < 0: -1. *)
Lemma gun_exit_neg : forall (P : mem -> Prop) (c : Z) (x18 a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  P m -> - 2^31 <= c < 0 ->
  mem_inv psegs m ->
  evt psegs (gun_ret [] (-1) P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_EXIT) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 HP HC MI. gun_start (@nil (Z * Z)).
  unfold gun_frame in FR. unfold GUN_EXIT. zs. br_strue. gun_pop FR STK sp.
  gun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact HP].
Qed.

(** The exit, c >= 0: on to the push. *)
Lemma gun_exit_push : forall (P : mem -> Prop) (c : Z) (x18 a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  P m -> 0 <= c < 2^31 ->
  mem_inv psegs m ->
  evt psegs (gun_body [] GUN_PUSH (wz c) x18 P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_EXIT) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 HP HC MI. gun_start (@nil (Z * Z)).
  unfold GUN_EXIT, GUN_PUSH. zs. br_sfalse.
  gun_body_done FR STK. split; [exact HP|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** [sb] of a byte into the out buffer [U] at index [IDX]: the store, then [U] updated. *)
Ltac gun_sb U IDX :=
  let SOK := fresh "SOK" in
  lazymatch type of U with u8arr _ ?mm ?Aa ?bs =>
    pose proof (u8arr_store_ok psegs mm Aa bs IDX _ U ltac:(lia) eq_refl) as SOK end;
  step;
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm ?a (le1 ?v)) _) =>
    lazymatch type of U with u8arr _ _ ?Aa ?bs =>
      replace (write_to_mem mm a (le1 v)) with (write_to_mem mm (wa (Aa + IDX)) [Z_to_bv 8 (bv_unsigned v)])
        by (f_equal; try reflexivity; unfold wa; f_equal; lia);
      let U' := fresh "U" in
      pose proof (u8arr_write psegs mm Aa bs IDX (Z_to_bv 8 (bv_unsigned v)) U ltac:(lia)) as U'
    end
  end;
  clear U; store_done; try clear SOK.

(** The push, x.have = 0: the byte at the end of out (x.have = 1, x.next = out + 2 size - 1), x.pos - 1,
    past = 0; returns c. *)
Lemma gun_push_empty : forall (nxt pos past skip c : Z) (ob : list byte) (x18 a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head 0 nxt pos past skip) ->
  u8arr psegs m outp ob -> Z.of_nat (length ob) = 2 * size ->
  0 < size < 2^30 -> 0 < outp -> outp + 2 * size <= lo -> (A + GZ_STATE_SIZE <= outp \/ outp + 2 * size <= A) ->
  - 2^62 <= pos <= 2^62 -> 0 <= c < 2^31 ->
  mem_inv psegs m ->
  evt psegs (gun_ret [(A, A + GZ_OFF_STRM); (outp, outp + 2 * size)] c
               (fun m' => rw_cells psegs m' A (head 1 (outp + 2 * size - 1) (pos - 1) 0 skip)
                          /\ u8arr psegs m' outp (upd ob (Z.to_nat (2 * size - 1)) (Z_to_bv 8 c)))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_PUSH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH U LOB HS HO HOlo HOA HP HC MI.
  gun_start [(A, A + GZ_OFF_STRM); (outp, outp + 2 * size)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HOA. unfold GZ_OFF_STRM in MU. unfold gun_frame in FR.
  unfold GUN_PUSH. do 2 zs. br_true. do 5 zs. rewrite shl33_shr32 by lia. do 5 zs.
  gun_sb U (2 * size - 1).
  do 11 zs. release_frame FR STK (bv_unsigned sp). zs.
  gun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  rewrite gun_byte in * by lia. split; [unfold glk_hd; exact GH| exact U0].
Qed.

(** The push, no room (x.have = 2 size) and err Z_OK or Z_BUF_ERROR: gz_error(state, Z_DATA_ERROR, "out of room to
    push characters"). *)
Lemma gun_push_full : forall (have nxt pos past skip : Z) (cw x18 a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) ->
  have = 2 * size -> 0 < size < 2^30 -> (err = Z_OK \/ err = Z_BUF_ERROR) ->
  mem_inv psegs m ->
  evt psegs (gun_at [] PC_GUN_ERR GZ_ERROR_FN (fun a0 a1 a2 => a0 = wz A /\ a1 = wz (-3) /\ a2 = wz A_MSG_NOROOM)
               cw x18 (fun m' => rw_cells psegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_PUSH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH EH HS HE MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in HE. subst have.
  unfold GUN_PUSH, PC_GUN_ERR, GZ_ERROR_FN, A_MSG_NOROOM.
  do 2 zs. br_false. do 4 zs. br_wfalse. do 2 zs.
  destruct HE as [E|E]; subst err.
  - br_true. do 5 zs.
    gun_at_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
  - br_false. do 2 zs. br_false. do 5 zs.
    gun_at_done FR STK. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** The push, no room and a serious error pending: -1 (the error kept). *)
Lemma gun_push_keep : forall (have nxt pos past skip : Z) (cw x18 a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) ->
  have = 2 * size -> 0 < size < 2^30 -> - 2^31 <= err < 2^31 -> err <> Z_OK -> err <> Z_BUF_ERROR ->
  mem_inv psegs m ->
  evt psegs (gun_ret [] (-1) (fun m' => rw_cells psegs m' A (head have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_PUSH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH EH HS HE N0 N5 MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in N0, N5. subst have.
  unfold gun_frame in FR. unfold GUN_PUSH.
  do 2 zs. br_false. do 4 zs. br_wfalse. do 2 zs. br_false. do 2 zs. br_true. gun_pop FR STK sp.
  gun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

(** gz_error returned: -1. *)
Lemma gun_after_err : forall (P : mem -> Prop) (cw x18 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  P m -> mem_inv psegs m ->
  evt psegs (gun_ret [] (-1) P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GUN_ERR) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 HP MI. gun_start (@nil (Z * Z)).
  unfold gun_frame in FR. unfold PC_GUN_ERR. do 8 zs. release_frame FR STK (bv_unsigned sp). zs.
  gun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact HP].
Qed.

(** The push, room and x.next not at out: the byte before x.next (x.have + 1, x.next - 1), x.pos - 1, past = 0;
    returns c. *)
Lemma gun_push_insert : forall (have nxt pos past skip c : Z) (ob : list byte) (x18 a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have nxt pos past skip) ->
  u8arr psegs m outp ob -> Z.of_nat (length ob) = 2 * size ->
  0 < size < 2^30 -> 0 < have < 2 * size -> outp < nxt <= outp + 2 * size ->
  0 < outp -> outp + 2 * size <= lo -> (A + GZ_STATE_SIZE <= outp \/ outp + 2 * size <= A) ->
  - 2^62 <= pos <= 2^62 -> 0 <= c < 2^31 ->
  mem_inv psegs m ->
  evt psegs (gun_ret [(A, A + GZ_OFF_STRM); (outp, outp + 2 * size)] c
               (fun m' => rw_cells psegs m' A (head (have + 1) (nxt - 1) (pos - 1) 0 skip)
                          /\ u8arr psegs m' outp (upd ob (Z.to_nat (nxt - 1 - outp)) (Z_to_bv 8 c)))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_PUSH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH U LOB HS HH HN HO HOlo HOA HP HC MI.
  gun_start [(A, A + GZ_OFF_STRM); (outp, outp + 2 * size)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HOA. unfold GZ_OFF_STRM in MU. unfold gun_frame in FR.
  unfold GUN_PUSH. do 2 zs. br_false. do 4 zs. br_wtrue. do 3 zs. br_false. do 6 zs.
  gun_sb U (nxt - 1 - outp).
  do 11 zs. release_frame FR STK (bv_unsigned sp). zs.
  gun_ret_done. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  rewrite gun_byte in * by lia. split; [unfold glk_hd; exact GH| exact U0].
Qed.

(** The push, room and x.next at out: on to the slide's byte loop (out + 2 size and out + x.have in a0 / a2). *)
Lemma gun_push_to_slide : forall (have pos past skip : Z) (cw x18 a0 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gun_frame m sp ra s0 s1 s2 ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head have outp pos past skip) ->
  0 < size < 2^30 -> 0 < have < 2 * size -> 0 < outp -> outp + 2 * size <= lo ->
  mem_inv psegs m ->
  evt psegs (gun_sl [] have cw x18 (fun m' => rw_cells psegs m' A (head have outp pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 cw (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_PUSH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HS HH HO HOlo MI. gun_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GUN_PUSH, GUN_SL. do 2 zs. br_false. do 4 zs. br_wtrue. do 3 zs. br_true. do 5 zs. br_false.
  rewrite gun_swrap2 by lia. rewrite (Z.mod_small (2 * size) 4294967296) by lia.
  apply evt_done. unfold gun_sl. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

End Ungetc.
