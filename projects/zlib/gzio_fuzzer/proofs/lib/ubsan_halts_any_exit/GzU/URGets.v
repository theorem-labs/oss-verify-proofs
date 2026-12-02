(* SPDX-License-Identifier: MIT *)
(** * GzU.URGets — U4: gzgets (zlib 1.3.1 gzread.c) on gzio_fuzzer's UBSan image, the machine segments

    Rewritten from projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzRU/RGets.v for the UBSan code.  gzgets at 0x18e8c keeps the plain build's 96-byte frame
    ([ugt_frame]: s9 .. s0, ra above 8 bytes it does not write) and its callee-saved roles, except:
    - len stays in a2 up to the seek test (0x18efc); [left] = len - 1 is in s6 from the main part (0x18f3c) on;
    - gz_skip is a function of its own: the seek arm calls it ([ugt_s_seek], s6 = len across the call) where the
      plain build inlines its loop, and the test len = 1 is made on each arm ([ugt_s_noseek_one],
      [ugt_after_skip_one]);
    - in the copy loop x.next is in s5 and the bytes copied in s4 (the plain build swaps them); after memcpy s4 is
      the next byte's address, and the exit (0x1900c) and the NUL store (0x19010) take it from s4;
    - UBSan's checks: the state's alignment after the len test (from [A mod 16 = 0]); after memcpy x.next + n
      (wrap, NULL), x.pos + n (signed) and buf + n (NULL, wrap).  Each trap is closed by [UTrap.utrap_close].
    The segments run between the calls (gz_skip, gz_fetch, memchr, memcpy):
    - entry: [ugt_null], [ugt_nobuf], [ugt_len0], [ugt_notread], [ugt_bad]: NULL; [ugt_good]: to the seek test;
    - the seek test: [ugt_s_noseek_one] (NULL), [ugt_s_noseek] (to the main part), [ugt_s_seek] (seek := 0,
      gz_skip(state, skip)); after gz_skip [ugt_after_skip_err], [ugt_after_skip_one] (NULL),
      [ugt_after_skip_ok] (to the main part);
    - the main part: [ugm_start] (to the copy loop at 0x18f48);
    - the copy loop: [ugl_to_memchr], [ugl_to_memcpy], [ugl_more] / [ugl_out] (memcpy returned: the state
      updated; round again, or to the exit), [ugl_to_fetch] / [ugl_fetch_err] / [ugl_past_null] / [ugl_past_mark];
    - the exit: [ugx_null] (nothing copied: NULL), [ugx_to_nul] then [ugx_nul] (the NUL after the bytes, and
      buf). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import RLook RFetch.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGiPcs URLook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition UGZ_GETS : Z := 0x19260.
Definition UPC_GGT_SEEK : Z := 0x19300.    (* the seek test *)
Definition UPC_GGT_SKIP : Z := 0x19310.    (* return from gz_skip *)
Definition UPC_GGT_MAIN : Z := 0x19324.    (* the main part: left = len - 1 in s7 *)
Definition UPC_GGT_LOOP : Z := 0x19330.    (* the copy loop *)
Definition UPC_GGT_BODY : Z := 0x19350.    (* the loop body: x.have <> 0 *)
Definition UPC_GGT_MFETCH : Z := 0x1933c.  (* return from gz_fetch *)
Definition UPC_GGT_CHR : Z := 0x19370.     (* return from memchr *)
Definition UPC_GGT_CPY : Z := 0x1939c.     (* return from memcpy *)
Definition UPC_GGT_EXIT : Z := 0x1941c.    (* the exit: NULL, or the NUL and buf *)
Definition UPC_GGT_NUL : Z := 0x19428.     (* the NUL store *)
Definition UGG_MEMCHR : Z := 0x2ef74.
Definition UGG_MEMCPY : Z := 0x2f040.

(** [sb] of a byte into the array [U] at index [IDX]: the store, then [U] updated. *)
Ltac ugt_sb U IDX :=
  let SOK := fresh "SOK" in
  lazymatch type of U with u8arr _ ?mm ?Aa ?bs =>
    pose proof (u8arr_store_ok usegs mm Aa bs IDX _ U ltac:(lia) eq_refl) as SOK end;
  step;
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm ?a (le1 ?v)) _) =>
    lazymatch type of U with u8arr _ _ ?Aa ?bs =>
      replace (write_to_mem mm a (le1 v)) with (write_to_mem mm (wa (Aa + IDX)) [Z_to_bv 8 (bv_unsigned v)])
        by (f_equal; try reflexivity; unfold wa; f_equal; lia);
      let U' := fresh "U" in
      pose proof (u8arr_write usegs mm Aa bs IDX (Z_to_bv 8 (bv_unsigned v)) U ltac:(lia)) as U'
    end
  end;
  clear U; store_done; try clear SOK.

Section Gets.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct how start eof level strategy reset skip err msg : Z).
Variables (pad0 pad1 : list byte).

Local Notation hd have nxt pos seek past :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : 0x3fae0 <= lo.

(** Branches on signed compares of [wz] values in the int64 range. *)
Local Ltac br_ge_true := let K := fresh "K" in if_cases K; [apply negb_true_iff in K | apply negb_false_iff in K];
  unfold bv_lts in K; [apply Z.ltb_ge in K | apply Z.ltb_lt in K]; rewrite ?Z_dkit.signed_wz in K by lia;
  [clear K | exfalso; lia].
Local Ltac br_ge_false := let K := fresh "K" in if_cases K; [apply negb_true_iff in K | apply negb_false_iff in K];
  unfold bv_lts in K; [apply Z.ltb_ge in K | apply Z.ltb_lt in K]; rewrite ?Z_dkit.signed_wz in K by lia;
  [exfalso; lia | clear K].
Local Ltac br_lt_false := let K := fresh "K" in if_cases K;
  unfold bv_lts in K; [apply Z.ltb_lt in K | apply Z.ltb_ge in K]; rewrite ?Z_dkit.signed_wz in K by lia;
  [exfalso; lia | clear K].

(** UBSan's checks: the trap on the branch's taken side ([br_trap]). *)
Local Ltac br_trap := let K := fresh "K" in if_cases K; br_norm K; [utrap_close K | clear K].

(** gzgets' frame: s10 .. s0, ra. *)
Definition ugt_frame (m : mem) (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : word) : Prop :=
  exists _ : unit, rw_cells usegs m (bv_unsigned sp + -96)
    [C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** At the seek test (0x192d4): the frame pushed, buf in s0, len in s1, the state in s2. *)
Definition ugt_seekst (buf len : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz UPC_GGT_SEEK) fc None m' (seg_rom usegs)
    /\ ugt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 /\ stk usegs m' lo (bv_unsigned sp + -96) /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

(** At gz_skip's entry from gzgets: a0 = the state; s0 = buf, s1 = len, s2 = the state. *)
Definition ugt_skipcall (buf len : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz UPC_GGT_SKIP) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz A) a1 a2 a3 a4 a5 a6 a7
                  (wz A) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GZ_SKIP_PC_U) fc None m' (seg_rom usegs)
    /\ ugt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 /\ stk usegs m' lo (bv_unsigned sp + -96) /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

(** The main part (0x192f8): [left] = len - 1 bytes of room, in s7. *)
Definition ugt_main (buf len left : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x24 x25 x26 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
                  x19 x20 x21 x22 (wz left) x24 x25 x26 s11 t3 t4 t5 t6)
             F (wz UPC_GGT_MAIN) fc None m' (seg_rom usegs)
    /\ ugt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 /\ stk usegs m' lo (bv_unsigned sp + -96) /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

(** The copy loop (pc 0x19304) or its body (0x19324): the string from [str], the next byte at [bp], [left] bytes of
    room, x.have = [have]. *)
Definition ugt_loop_at (pc str len bp left have : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
                  (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz have) x26 s11 t3 t4 t5 t6)
             F (wz pc) fc None m' (seg_rom usegs)
    /\ ugt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 /\ stk usegs m' lo (bv_unsigned sp + -96) /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

Definition ugt_loop := ugt_loop_at UPC_GGT_LOOP.
Definition ugt_body := ugt_loop_at UPC_GGT_BODY.

(** The exit (0x193f0), or the NUL store (0x193fc): the string from [str], the next byte at [ep] (in s5). *)
Definition ugt_exit_at (pc str len ep : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x22 x23 x24 x25 x26 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
                  x19 x20 (wz ep) x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
             F (wz pc) fc None m' (seg_rom usegs)
    /\ ugt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 /\ stk usegs m' lo (bv_unsigned sp + -96) /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

(** gzgets' return with result [r]. *)
Definition ugt_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp) /\ P m'.

Ltac ugt_ret_done MU WM STK :=
  apply evt_done; unfold ugt_ret; do 15 eexists; split; [reflexivity|];
  split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK|].

(* ------------------------------------------------------------------------- *)
(* Entry                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma ugt_null : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 -> mem_inv usegs m ->
  evt usegs (ugt_ret 0 [(lo, bv_unsigned sp)] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGZ_GETS) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros STK LO1 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold UGZ_GETS. carve_frame 96%nat STK.
  do 16 zs. br_true. do 13 zs. release_frame FR STK (bv_unsigned sp). zs.
  ugt_ret_done MU WM STK. exact I.
Qed.

Lemma ugt_len0 : forall (buf len : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  0 < buf < 2^63 -> - 2^31 <= len <= 0 -> mem_inv usegs m ->
  evt usegs (ugt_ret 0 [(lo, bv_unsigned sp)] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGZ_GETS) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros STK LO1 SP63 HB HL MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold GZ_STATE_SIZE in HAlo.
  unfold UGZ_GETS. carve_frame 96%nat STK.
  do 16 zs. br_false. do 2 zs. br_false. do 2 zs. br_ge_true. do 13 zs. release_frame FR STK (bv_unsigned sp). zs.
  ugt_ret_done MU WM STK. exact I.
Qed.

(** Not a read state: NULL. *)
Lemma ugt_notread : forall (buf len have nxt pos seek past : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos seek past) ->
  0 < buf < 2^63 -> 0 < len < 2^31 -> - 2^31 <= mode < 2^31 -> mode <> GZ_READ -> mem_inv usegs m ->
  evt usegs (ugt_ret 0 [(lo, bv_unsigned sp)] (fun m' => rw_cells usegs m' A (hd have nxt pos seek past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGZ_GETS) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros HAal STK LO1 SP63 GH HB HL HM NR MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_READ in NR.
  unfold UGZ_GETS. carve_frame 96%nat STK.
  do 16 zs. br_false. do 2 zs. br_false. do 2 zs. br_ge_false. do 2 zs. br_trap. do 4 zs. br_true. do 15 zs.
  release_frame FR STK (bv_unsigned sp). zs.
  ugt_ret_done MU WM STK. unfold gz_head; exact GH.
Qed.

(** A fatal error with nothing buffered: NULL. *)
Lemma ugt_bad : forall (buf len have nxt pos seek past : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos seek past) ->
  0 < buf < 2^63 -> 0 < len < 2^31 -> mode = GZ_READ -> - 2^31 <= err < 2^31 -> err <> Z_OK -> err <> Z_BUF_ERROR ->
  have = 0 -> firstn 4 (skipn 8 pad0) = le4 (wz 0) -> mem_inv usegs m ->
  evt usegs (ugt_ret 0 [(lo, bv_unsigned sp)] (fun m' => rw_cells usegs m' A (hd have nxt pos seek past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGZ_GETS) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros HAal STK LO1 SP63 GH HB HL EM HE N0 N5 H0 HG MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. subst mode have. unfold GZ_READ in GH. rewrite HG in GH.
  unfold Z_OK, Z_BUF_ERROR in N0, N5.
  unfold UGZ_GETS. carve_frame 96%nat STK.
  do 16 zs. br_false. do 2 zs. br_false. do 2 zs. br_ge_false. do 2 zs. br_trap. do 4 zs. br_false.
  do 3 zs. br_false. zs. br_false. do 2 zs. br_false. do 2 zs. br_true. do 13 zs.
  release_frame FR STK (bv_unsigned sp). zs.
  ugt_ret_done MU WM STK. unfold gz_head, GZ_READ; rewrite HG; exact GH.
Qed.

(** A read state that is not blocked: the frame pushed, on to the seek test. *)
Lemma ugt_good : forall (buf len have nxt pos seek past : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos seek past) ->
  0 < buf < 2^63 -> 0 < len < 2^31 -> mode = GZ_READ -> firstn 4 (skipn 8 pad0) = le4 (wz 0) -> - 2^31 <= err < 2^31 -> 0 <= have < 2^31 ->
  (err = Z_OK \/ err = Z_BUF_ERROR \/ have <> 0) -> mem_inv usegs m ->
  evt usegs (ugt_seekst buf len [(lo, bv_unsigned sp)] (fun m' => rw_cells usegs m' A (hd have nxt pos seek past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGZ_GETS) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros HAal STK LO1 SP63 GH HB HL EM HG HE HV HC MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. subst mode. unfold GZ_READ in GH. rewrite HG in GH.
  unfold UGZ_GETS. carve_frame 96%nat STK.
  do 16 zs. br_false. do 2 zs. br_false. do 2 zs. br_ge_false. do 2 zs. br_trap. do 4 zs. br_false.
  destruct (Z.eq_dec err Z_OK) as [E|E]; [subst err; unfold Z_OK in *|].
  - do 3 zs. br_false. zs. br_true. do 2 zs. br_true.
    apply evt_done. unfold ugt_seekst. do 17 eexists. split; [reflexivity|].
    split; [exists tt; exact FR|]. split; [exact STK|]. split; [unfold gz_head, GZ_READ; rewrite HG; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - destruct (Z.eq_dec err Z_BUF_ERROR) as [E2|E2]; [subst err; unfold Z_BUF_ERROR in *|].
    + do 3 zs. br_true. do 2 zs. br_true.
      apply evt_done. unfold ugt_seekst. do 17 eexists. split; [reflexivity|].
      split; [exists tt; exact FR|]. split; [exact STK|]. split; [unfold gz_head, GZ_READ; rewrite HG; exact GH|].
      split; [exact MU|]. split; [exact WM| eassumption].
    + assert (Hh : have <> 0) by tauto. unfold Z_OK, Z_BUF_ERROR in E, E2.
      do 3 zs. br_false. zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
      apply evt_done. unfold ugt_seekst. do 17 eexists. split; [reflexivity|].
      split; [exists tt; exact FR|]. split; [exact STK|]. split; [unfold gz_head, GZ_READ; rewrite HG; exact GH|].
      split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The seek test, gz_skip                                                    *)
(* ------------------------------------------------------------------------- *)

(** No skip pending, len = 1: the NUL store at buf (the empty string). *)
Lemma ugt_s_noseek_one : forall (buf have nxt pos seek past : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos seek past) -> skip = 0 -> mem_inv usegs m ->
  evt usegs (ugt_exit_at UPC_GGT_NUL buf 1 buf [] (fun m' => rw_cells usegs m' A (hd have nxt pos seek past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz 1) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_SEEK) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK LO1 SP63 GH Sk MI. subst skip.
  unfold ugt_frame in FR; destruct FR as [? FR].
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold UPC_GGT_SEEK. do 2 zs. br_true. do 3 zs. br_true.
  apply evt_done. unfold ugt_exit_at. do 24 eexists. split; [reflexivity|].
  split; [exists tt; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** No skip pending, len >= 2: left = len - 1, on to the main part. *)
Lemma ugt_s_noseek : forall (buf len have nxt pos seek past : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos seek past) -> skip = 0 -> 1 < len < 2^31 -> mem_inv usegs m ->
  evt usegs (ugt_main buf len (len - 1) [] (fun m' => rw_cells usegs m' A (hd have nxt pos seek past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_SEEK) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK LO1 SP63 GH Sk HL MI. subst skip.
  unfold ugt_frame in FR; destruct FR as [? FR].
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold UPC_GGT_SEEK. do 2 zs. br_true. do 3 zs. br_false.
  apply evt_done. unfold ugt_main. do 24 eexists. split; [reflexivity|].
  split; [exists tt; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** A skip pending: gz_skip(state), with s1 = len. *)
Lemma ugt_s_seek : forall (buf len have nxt pos seek past : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos seek past) -> 0 < skip < 2^63 -> mem_inv usegs m ->
  evt usegs (ugt_skipcall buf len [] (fun m' => rw_cells usegs m' A (hd have nxt pos seek past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_SEEK) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros FR STK LO1 SP63 GH HK MI.
  unfold ugt_frame in FR; destruct FR as [? FR].
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold UPC_GGT_SEEK. do 2 zs. br_false. do 2 zs.
  apply evt_done. unfold ugt_skipcall. do 15 eexists. split; [reflexivity|].
  split; [exists tt; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_skip returned -1: NULL. *)
Lemma ugt_after_skip_err : forall (buf len : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 -> mem_inv usegs m ->
  evt usegs (ugt_ret 0 [] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz UPC_GGT_SKIP) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             (wz A) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_SKIP) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK LO1 SP63 MI.
  unfold ugt_frame in FR; destruct FR as [? FR].
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold UPC_GGT_SKIP. do 2 zs. br_true. do 15 zs. release_frame FR STK (bv_unsigned sp). zs.
  ugt_ret_done MU WM STK. exact I.
Qed.

(** gz_skip returned 0, len = 1: the NUL store at buf. *)
Lemma ugt_after_skip_one : forall (buf : Z) (P : mem -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  P m -> mem_inv usegs m ->
  evt usegs (ugt_exit_at UPC_GGT_NUL buf 1 buf [] P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz UPC_GGT_SKIP) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz 1) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz A) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_SKIP) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK HP MI.
  unfold ugt_frame in FR; destruct FR as [? FR].
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold UPC_GGT_SKIP. do 2 zs. br_false. do 3 zs. br_true.
  apply evt_done. unfold ugt_exit_at. do 24 eexists. split; [reflexivity|].
  split; [exists tt; exact FR|]. split; [exact STK|]. split; [exact HP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_skip returned 0, len >= 2: left = len - 1, on to the main part. *)
Lemma ugt_after_skip_ok : forall (buf len : Z) (P : mem -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  P m -> 1 < len < 2^31 -> mem_inv usegs m ->
  evt usegs (ugt_main buf len (len - 1) [] P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz UPC_GGT_SKIP) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz A) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_SKIP) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK HP HL MI.
  unfold ugt_frame in FR; destruct FR as [? FR].
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold UPC_GGT_SKIP. do 2 zs. br_false. do 3 zs. br_false.
  apply evt_done. unfold ugt_main. do 24 eexists. split; [reflexivity|].
  split; [exists tt; exact FR|]. split; [exact STK|]. split; [exact HP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The main part                                                             *)
(* ------------------------------------------------------------------------- *)

(** The main part: x.have into s9, -1 into s8, buf into s3; the copy loop. *)
Lemma ugm_start : forall (buf len left have nxt pos seek past : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x19 x20 x21 x22 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos seek past) -> 0 <= have < 2^31 -> 0 < left < 2^31 -> mem_inv usegs m ->
  evt usegs (ugt_loop buf len buf left have [] (fun m' => rw_cells usegs m' A (hd have nxt pos seek past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             x19 x20 x21 x22 (wz left) x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_MAIN) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK LO1 SP63 GH HH HL MI.
  unfold ugt_frame in FR; destruct FR as [? FR].
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold UPC_GGT_MAIN. do 3 zs.
  apply evt_done. unfold ugt_loop, ugt_loop_at. do 21 eexists. split; [reflexivity|].
  split; [exists tt; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The copy loop                                                             *)
(* ------------------------------------------------------------------------- *)

(** The loop top, x.have <> 0: on to the body. *)
Lemma ugl_top_have : forall (str len bp left have : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 < have < 2^31 ->
  evt usegs (eq (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz have) x26 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_BODY) fc None m (seg_rom usegs)))
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz have) x26 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_LOOP) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros HH.
  unfold UPC_GGT_LOOP. zs. br_true.
  apply evt_done. reflexivity.
Qed.

(** x.have <> 0: memchr(x.next, '\n', n), n = min(x.have, left); x.next in s6. *)
Lemma ugl_to_memchr : forall (str len bp left have nxt pos seek past : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos seek past) -> 0 < have < 2^31 -> 0 < left < 2^31 -> 0 <= nxt < 2^64 ->
  evt usegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz UPC_GGT_CHR) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len)
                             (wz nxt) (wz 10) (wz (Z.min have left)) a3 a4 a5 a6 a7 (wz A)
                             (wz bp) x20 x21 (wz nxt) (wz left)
                             (wz (-1)) (wz (Z.min have left)) x26 s11 t3 t4 t5 t6)
                        F (wz UGG_MEMCHR) fc None m (seg_rom usegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz have) x26 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_BODY) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros GH HH HL HN.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold UPC_GGT_BODY. zs.
  destruct (Z_lt_le_dec have left) as [E|E].
  - br_true. do 6 zs. rewrite ?(Z.mod_small have 4294967296) by lia. rewrite (Z.min_l have left) by lia.
    apply evt_done. do 12 eexists. reflexivity.
  - br_false. do 7 zs. rewrite ?(Z.mod_small left 4294967296) by lia. rewrite (Z.min_r have left) by lia.
    apply evt_done. do 12 eexists. reflexivity.
Qed.

(** memchr returned [r]: memcpy(bp, x.next, n'), [n'] = n if r = NULL, else the bytes through the newline; n'
    (zero-extended) in s5. *)
Definition ugt_n' (r nxt n : Z) : Z := if r =? 0 then n else r - nxt + 1.

Lemma ugl_to_memcpy : forall (str len bp left n nxt r : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x26 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 < n < 2^31 -> 0 < nxt < 2^63 -> (r = 0 \/ nxt <= r < nxt + n) ->
  evt usegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz UPC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len)
                             (wz bp) (wz nxt) (wz (ugt_n' r nxt n)) a3 a4 a5 a6 a7 (wz A)
                             (wz bp) (wz r) (wz (ugt_n' r nxt n))
                             (wz nxt) (wz left) (wz (-1)) (wz n) (wz (ugt_n' r nxt n)) s11 t3 t4 t5 t6)
                        F (wz UGG_MEMCPY) fc None m (seg_rom usegs))
    (MS (mkR (wz UPC_GGT_CHR) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 (wz nxt) (wz left) (wz (-1)) (wz n) x26 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_CHR) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros HN HX HR.
  unfold UPC_GGT_CHR, ugt_n'. do 3 zs.
  destruct HR as [E|E].
  - subst r. br_true. replace (0 =? 0) with true by reflexivity.
    do 6 zs. rewrite ?(Z.mod_small n 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
  - assert (Er : r <> 0) by lia. br_false. replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact Er).
    do 2 zs. do 6 zs.
    rewrite ?(Z.mod_small (r - nxt + 1) 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
Qed.

Lemma ugt_byte0 : Z_to_bv 8 (bv_unsigned (wz 0)) = Z_to_bv 8 0.
Proof using. rewrite unsigned_lit by lia. reflexivity. Qed.

(** memcpy returned, memchr found no newline and [n' < left]: the state updated (UBSan's checks on x.next + n',
    x.pos + n' and bp + n'), the copy loop again. *)
Lemma ugl_more : forall (str len bp left n n' have nxt pos seek past : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos seek past) -> 0 < n' <= have -> have < 2^31 -> n' < left < 2^31 ->
  0 < nxt -> nxt + n' < 2^63 -> - 2^62 <= pos < 2^62 -> 0 < bp -> bp + n' < 2^63 -> mem_inv usegs m ->
  evt usegs (ugt_loop str len (bp + n') (left - n') (have - n') [(A, A + 136)]
               (fun m' => rw_cells usegs m' A (hd (have - n') (nxt + n') (pos + n') seek past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz UPC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             (wz bp) (wz 0) (wz n') (wz nxt) (wz left) (wz (-1)) (wz n) (wz n') s11 t3 t4 t5 t6)
        F (wz UPC_GGT_CPY) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros FR STK LO1 SP63 GH HK HH HL HN HN' HP HB HB' MI. unfold ugt_frame in FR; destruct FR as [? FR].
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold UPC_GGT_CPY. do 6 zs. br_trap. do 4 zs. br_trap. do 6 zs. br_trap. do 3 zs. br_trap. zs. br_trap.
  zs. br_false. do 3 zs. br_true.
  rewrite ?(Z.mod_small n' 4294967296) in GH by lia. rewrite ?(Z.mod_small n' 4294967296) by lia.
  try replace (n' + nxt) with (nxt + n') in GH by lia. try replace (n' + bp) with (bp + n') by lia.
  apply evt_done. unfold ugt_loop, ugt_loop_at. do 21 eexists. split; [reflexivity|].
  split; [exists tt; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** memcpy returned, memchr found the newline or [n' = left]: the state updated, to the exit. *)
Lemma ugl_out : forall (str len bp left n n' r have nxt pos seek past : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos seek past) -> 0 < n' <= have -> have < 2^31 -> n' <= left < 2^31 ->
  (0 < r < 2^63 \/ (r = 0 /\ n' = left)) -> 1 < len < 2^31 ->
  0 < nxt -> nxt + n' < 2^63 -> - 2^62 <= pos < 2^62 -> 0 < bp -> bp + n' < 2^63 -> mem_inv usegs m ->
  evt usegs (ugt_exit_at UPC_GGT_EXIT str len (bp + n') [(A, A + 136)]
               (fun m' => rw_cells usegs m' A (hd (have - n') (nxt + n') (pos + n') seek past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz UPC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             (wz bp) (wz r) (wz n') (wz nxt) (wz left) (wz (-1)) (wz n) (wz n') s11 t3 t4 t5 t6)
        F (wz UPC_GGT_CPY) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros FR STK LO1 SP63 GH HK HH HL HR HLen HN HN' HP HB HB' MI. unfold ugt_frame in FR; destruct FR as [? FR].
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold UPC_GGT_CPY. do 6 zs. br_trap. do 4 zs. br_trap. do 6 zs. br_trap. do 3 zs. br_trap. zs. br_trap.
  zs.
  try replace (n' + nxt) with (nxt + n') in GH by lia. try replace (n' + bp) with (bp + n') by lia.
  destruct HR as [Hr|[Hr Hl]].
  - br_true. do 2 zs. br_ge_true.
    rewrite ?(Z.mod_small n' 4294967296) in GH by lia.
    apply evt_done. unfold ugt_exit_at. do 24 eexists. split; [reflexivity|].
    split; [exists tt; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - subst r left. br_false. do 3 zs. br_false. do 2 zs. br_ge_true.
    rewrite ?(Z.mod_small n' 4294967296) in GH by lia.
    apply evt_done. unfold ugt_exit_at. do 24 eexists. split; [reflexivity|].
    split; [exists tt; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** x.have = 0: gz_fetch(state). *)
Lemma ugl_to_fetch : forall (str len bp left : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz UPC_GGT_MFETCH) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz A) (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz 0) x26 s11
                             t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m (seg_rom usegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz 0) x26 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_LOOP) fc None m (seg_rom usegs)).
Proof using.
  intros until m.
  unfold UPC_GGT_LOOP. zs. br_false. do 2 zs.
  apply evt_done. do 14 eexists. reflexivity.
Qed.

(** gz_fetch returned [r] (0 or -1) with x.have = [have] <> 0: on to the body. *)
Lemma ugl_fetch_have : forall (str len bp left r have : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (nxt pos seek past : Z),
  rw_cells usegs m A (hd have nxt pos seek past) -> 0 < have < 2^31 -> (r = 0 \/ r = -1) ->
  evt usegs (fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 t3 t4 t5 t6,
               ms' = MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
                             (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz have) x26 s11 t3 t4 t5 t6)
                        F (wz UPC_GGT_BODY) fc None m (seg_rom usegs))
    (MS (mkR (wz UPC_GGT_MFETCH) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz 0) x26 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_MFETCH) fc None m (seg_rom usegs)).
Proof using.
  intros until past. intros GH HH HR.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold UPC_GGT_MFETCH. zs.
  destruct HR as [E|E]; subst r.
  - zs. br_false. zs. br_true. apply evt_done. do 20 eexists. reflexivity.
  - zs. br_true. zs. br_false. apply evt_done. do 20 eexists. reflexivity.
Qed.

(** gz_fetch returned -1 with nothing in out: to the exit (no past), ep = bp. *)
Lemma ugl_fetch_end : forall (str bp left have nxt pos seek past : Z) (len : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x20 x21 x22 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos seek past) -> have = 0 -> 1 < len < 2^31 -> mem_inv usegs m ->
  evt usegs (ugt_exit_at UPC_GGT_EXIT str len bp [] (fun m' => rw_cells usegs m' A (hd have nxt pos seek past))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz UPC_GGT_MFETCH) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz 0) x26 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_MFETCH) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros FR STK LO1 SP63 GH H0 HL MI. unfold ugt_frame in FR; destruct FR as [? FR]. subst have.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold UPC_GGT_MFETCH. do 2 zs. br_true. zs. br_true. do 3 zs. br_lt_false.
  apply evt_done. unfold ugt_exit_at. do 24 eexists. split; [reflexivity|].
  split; [exists tt; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_fetch returned 0 with out still empty: past = 1, to the exit, ep = bp. *)
Lemma ugl_past : forall (str bp left have nxt pos seek past : Z) (len : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x20 x21 x22 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos seek past) -> have = 0 -> 1 < len < 2^31 -> mem_inv usegs m ->
  evt usegs (ugt_exit_at UPC_GGT_EXIT str len bp [(A, A + 136)] (fun m' => rw_cells usegs m' A (hd have nxt pos seek 1))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz UPC_GGT_MFETCH) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz 0) x26 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_MFETCH) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros FR STK LO1 SP63 GH H0 HL MI. unfold ugt_frame in FR; destruct FR as [? FR]. subst have.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold UPC_GGT_MFETCH. do 2 zs. br_false. zs. br_false. do 3 zs. do 3 zs. br_lt_false.
  apply evt_done. unfold ugt_exit_at. do 24 eexists. split; [reflexivity|].
  split; [exists tt; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The exit                                                                  *)
(* ------------------------------------------------------------------------- *)

(** The exit, nothing copied: NULL. *)
Lemma ugx_null : forall (str len : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x19 x20 x22 x23
     x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 -> mem_inv usegs m ->
  evt usegs (ugt_ret 0 [] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             x19 x20 (wz str) x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_EXIT) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK LO1 SP63 MI. unfold ugt_frame in FR; destruct FR as [? FR].
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold UPC_GGT_EXIT. zs. br_false. do 15 zs. release_frame FR STK (bv_unsigned sp). zs.
  ugt_ret_done MU WM STK. exact I.
Qed.

(** The exit, bytes copied: to the NUL store. *)
Lemma ugx_to_nul : forall (str len ep : Z) (P : mem -> Prop)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x19 x20 x22 x23
     x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  P m -> 0 < str < ep -> ep < 2^63 -> mem_inv usegs m ->
  evt usegs (ugt_exit_at UPC_GGT_NUL str len ep [] P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             x19 x20 (wz ep) x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_EXIT) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK HP Hstr Hbp MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold UPC_GGT_EXIT. zs. br_true.
  apply evt_done. unfold ugt_exit_at. do 24 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [exact HP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** The NUL at [ep] (inside the caller's array [bs] at [Bf]), and [str]. *)
Lemma ugx_nul : forall (str len ep Bf i : Z) (bs : list byte)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x19 x20 x22 x23
     x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ugt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk usegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  u8arr usegs m Bf bs -> (Bf + Z.of_nat (length bs) <= lo \/ bv_unsigned sp <= Bf) -> ep = Bf + i ->
  0 <= i < Z.of_nat (length bs) -> 0 < Bf -> Bf + Z.of_nat (length bs) < 2^63 -> 0 < str < 2^63 -> mem_inv usegs m ->
  evt usegs (ugt_ret str [(Bf, Bf + Z.of_nat (length bs))] (fun m' => u8arr usegs m' Bf (upd bs (Z.to_nat i) (Z_to_bv 8 0)))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             x19 x20 (wz ep) x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz UPC_GGT_NUL) fc None m (seg_rom usegs)).
Proof using.
  intros until m. intros FR STK LO1 SP63 U HBS Eep Hi HB0 HB63 Hstr MI. unfold ugt_frame in FR; destruct FR as [? FR]. subst ep.
  pose proof (munch_refl [(Bf, Bf + Z.of_nat (length bs))] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold UPC_GGT_NUL.
  ugt_sb U i.
  zs. do 13 zs. release_frame FR STK (bv_unsigned sp). zs.
  ugt_ret_done MU WM STK. rewrite ?ugt_byte0 in *. exact U0.
Qed.

End Gets.
