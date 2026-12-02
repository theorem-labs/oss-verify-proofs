(* SPDX-License-Identifier: MIT *)
(** * GzRU.RGets: gzgets (zlib 1.4 gzread.c l.613-681, gz_skip inlined) on gzio_fuzzer's +PR image, the machine
    segments

    gzgets at 0x202e0, frame 96 (ra, s0 .. s10, no junk word).  s0 = buf, s1 = len, s2 = the state; in the skip loop
    s3 = -1 and a0 = the skip left; in the copy loop s3 = the next byte's address in buf, s4 = memchr's result,
    s5 = x.next, s6 = the bytes copied (zero-extended), s7 = left, s8 = -1, s9 = x.have, then n, s10 = n' (n, or up
    to the newline).  s11 is never touched.  The head is [GzRel.gz_head] at [A] (the entry tests that read again
    use [RLook.glk_hd]), the z_stream's public part at [A + 136].
    - entry: [ggt_null] (file NULL), [ggt_nobuf] (buf NULL), [ggt_len0] (len <= 0), [ggt_notread] (mode),
      [ggt_blocked] (a serious error, no stall, x.have = 0): NULL; [ggt_good0] (reading, again = 0: to the skip
      test at [PC_GGT_SKT]); [ggt_unstall] (reading, again <> 0: gz_error(state, Z_OK, NULL), returning there);
    - the skip test: [ggt_s_noskip] (to the main part), [ggt_s_skip] (the skip loop at [PC_GGT_SKIP]);
    - the skip loop: [ggs_done] / [ggs_more] (bytes in out), [ggs_eof_err] / [ggs_eof_skip] (the end of the input:
      gz_error(Z_BUF_ERROR, "unexpected end of file") when how is GZIP and err Z_OK, then [PC_GGT_SPAST]:
      [ggs_past_loop] / [ggs_past_nul], past = 1, skip = 0), [ggs_to_fetch] (gz_fetch; after it [ggs_fetch_m1]
      NULL, [ggs_fetch_loop] / [ggs_fetch_main]);
    - the main part at [PC_GGT_MAIN]: [ggm_left0] (len = 1: the empty string), [ggm_start] (the copy loop);
    - the copy loop at [PC_GGT_LOOP]: [ggl_to_memchr] (x.have <> 0), [ggl_to_fetch] (x.have = 0; after it
      [ggl_fetch_have], [ggl_past_null] / [ggl_past_mark] (out still empty: past = 1), [ggl_fetch_m1] (a failed
      fetch that left nothing: the exit)), [ggl_to_memcpy] (memchr returned), [ggl_more] / [ggl_out] (memcpy
      returned);
    - the exit at [PC_GGT_EXIT]: [ggx_null] (nothing copied: NULL), [ggx_to_nul] then [ggx_nul] (the NUL at
      [PC_GGT_NUL], and buf).
    The path with input pending in the skip loop ([eof <> 0], [avail_in <> 0]) is not walked: a plain read handle
    has [avail_in = 0] there. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import RLook RDecomp14 RFetch.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Z_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_GETS : Z := 0x20310.
Definition PC_GGT_SKT : Z := 0x203a8.     (* the skip test (gz_error's return after a stall) *)
Definition PC_GGT_SKIP : Z := 0x203ec.    (* the skip loop *)
Definition PC_GGT_SFETCH : Z := 0x2041c.  (* return from gz_fetch in the skip loop *)
Definition PC_GGT_SPAST : Z := 0x20524.   (* the skip loop at the end of the input: past = 1 (gz_error's return) *)
Definition PC_GGT_MAIN : Z := 0x20430.    (* after the skip: left = len - 1 *)
Definition PC_GGT_LOOP : Z := 0x20448.    (* the copy loop *)
Definition PC_GGT_MFETCH : Z := 0x20454.  (* return from gz_fetch in the copy loop *)
Definition PC_GGT_CHR : Z := 0x20488.     (* return from memchr *)
Definition PC_GGT_CPY : Z := 0x204b4.     (* return from memcpy *)
Definition PC_GGT_EXIT : Z := 0x204e8.    (* the exit test: NULL, or the NUL *)
Definition PC_GGT_NUL : Z := 0x20550.     (* the NUL and buf *)
Definition GG_MEMCHR : Z := 0x2b8d4.
Definition GG_MEMCPY : Z := 0x2b9a0.

Lemma ggt_signed : forall x, 0 <= x < 2^63 -> bv_signed (wz x) = x.
Proof.
  intros x H. rewrite zb_signed, unsigned_lit by lia. destruct (Z.ltb_spec0 x (2^63)); lia.
Qed.

(** Branches on a signed compare of small nonnegative values. *)
Ltac br_true_s := let K := fresh "K" in if_cases K; br_norm K; rewrite ?ggt_signed in K by lia; [clear K | exfalso; lia].
Ltac br_false_s := let K := fresh "K" in if_cases K; br_norm K; rewrite ?ggt_signed in K by lia; [exfalso; lia | clear K].
(** [blez] / [bge] on int values (the 1.3.1 walk's tactics). *)
Ltac br_ge_true := let K := fresh "K" in if_cases K; [apply negb_true_iff in K | apply negb_false_iff in K]; unfold bv_lts in K;
  [apply Z.ltb_ge in K | apply Z.ltb_lt in K]; rewrite ?Z_dkit.signed_wz in K by lia; [clear K | exfalso; lia].
Ltac br_ge_false := let K := fresh "K" in if_cases K; [apply negb_true_iff in K | apply negb_false_iff in K]; unfold bv_lts in K;
  [apply Z.ltb_ge in K | apply Z.ltb_lt in K]; rewrite ?Z_dkit.signed_wz in K by lia; [exfalso; lia | clear K].

(** [sb] of a byte into the array [U] at index [IDX]: the store, then [U] updated. *)
Ltac ggt_sb U IDX :=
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

Section Gets.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct how start level strategy reset seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti to : Z) (zp1 zp2 : list byte).
Variables (jk : Z) (pa pd : list byte).

Local Notation hd have nxt pos eof past skip err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).
Local Notation ghd have nxt pos eof past skip err ag :=
  (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err
          msg pa pd pad1).
Local Notation zpub no ao := (zs_head ni 0 ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : 0x60000 <= lo.

(** gzgets' frame: s10 .. s0, ra. *)
Definition ggt_frame (m : mem) (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : word) : Prop :=
  rw_cells psegs m (bv_unsigned sp + -96)
    [C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** Inside gzgets at [pc]: buf in s0, len in s1, the state in s2, the rest free (s11 the caller's). *)
Definition ggt_at (pc buf len : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
                  (wz A) x19 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
             F (wz pc) fc None m' (seg_rom psegs)
    /\ ggt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 /\ stk psegs m' lo (bv_unsigned sp + -96) /\ P m'
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

(** The skip loop (0x203bc): [rem] bytes still to skip, in a0; s3 = -1. *)
Definition ggt_skip (buf len rem : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
                  (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
             F (wz PC_GGT_SKIP) fc None m' (seg_rom psegs)
    /\ ggt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 /\ stk psegs m' lo (bv_unsigned sp + -96) /\ P m'
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

(** The copy loop (0x20418): the string from [str], the next byte at [bp], [left] bytes of room, x.have = [have]. *)
Definition ggt_loop (str len bp left have : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
                  (wz A) (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz have) x26 s11 t3 t4 t5 t6)
             F (wz PC_GGT_LOOP) fc None m' (seg_rom psegs)
    /\ ggt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 /\ stk psegs m' lo (bv_unsigned sp + -96) /\ P m'
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

(** At [pc] with the string from [str] and the next byte at [bp] (s3): the exit test, or the NUL store. *)
Definition ggt_bp (pc str len bp : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
                  (wz A) (wz bp) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
             F (wz pc) fc None m' (seg_rom psegs)
    /\ ggt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 /\ stk psegs m' lo (bv_unsigned sp + -96) /\ P m'
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

(** gzgets' return with result [r]. *)
Definition ggt_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ P m'.

(** At gz_error's entry from the stall test: gz_error(state, Z_OK, NULL), returning to [PC_GGT_SKT]. *)
Definition ggt_unst_call (buf len : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz PC_GGT_SKT) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz A) (wz 0) (wz 0)
                  a3 a4 a5 a6 a7 (wz A) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GZ_ERROR_FN) fc None m' (seg_rom psegs)
    /\ ggt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 /\ stk psegs m' lo (bv_unsigned sp + -96) /\ P m'
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Ltac ggt_ret_done MU WM STK :=
  apply evt_done; unfold ggt_ret; do 15 eexists; split; [reflexivity|];
  split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK|].

Ltac ggt_at_done FR STK MU WM :=
  apply evt_done; unfold ggt_at; do 25 eexists; split; [reflexivity|];
  split; [exact FR|]; split; [exact STK|].

(* ------------------------------------------------------------------------- *)
(* Entry                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma ggt_null : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 -> mem_inv psegs m ->
  evt psegs (ggt_ret 0 [(lo, bv_unsigned sp)] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_GETS) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold GZ_GETS. carve_frame 96%nat STK.
  do 16 zs. br_true. do 13 zs. release_frame FR STK (bv_unsigned sp). zs.
  ggt_ret_done MU WM STK. exact I.
Qed.

Lemma ggt_nobuf : forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 -> mem_inv psegs m ->
  evt psegs (ggt_ret 0 [(lo, bv_unsigned sp)] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_GETS) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_GETS. carve_frame 96%nat STK.
  do 16 zs. br_false. do 2 zs. br_true. do 13 zs. release_frame FR STK (bv_unsigned sp). zs.
  ggt_ret_done MU WM STK. exact I.
Qed.

Lemma ggt_len0 : forall (buf len : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  0 < buf < 2^63 -> - 2^31 <= len <= 0 -> mem_inv psegs m ->
  evt psegs (ggt_ret 0 [(lo, bv_unsigned sp)] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_GETS) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 HB HL MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_GETS. carve_frame 96%nat STK.
  do 16 zs. br_false. do 2 zs. br_false. do 2 zs. br_ge_true. do 13 zs. release_frame FR STK (bv_unsigned sp). zs.
  ggt_ret_done MU WM STK. exact I.
Qed.

(** Not a read state: NULL. *)
Lemma ggt_notread : forall (buf len have nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos eof past skip err) ->
  0 < buf < 2^63 -> 0 < len < 2^31 -> - 2^31 <= mode < 2^31 -> mode <> GZ_READ -> mem_inv psegs m ->
  evt psegs (ggt_ret 0 [(lo, bv_unsigned sp)] (fun m' => rw_cells psegs m' A (hd have nxt pos eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_GETS) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HB HL HM NR MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_READ in NR.
  unfold GZ_GETS. carve_frame 96%nat STK.
  do 16 zs. br_false. do 2 zs. br_false. do 2 zs. br_ge_false. do 4 zs. br_true. do 15 zs.
  release_frame FR STK (bv_unsigned sp). zs.
  ggt_ret_done MU WM STK. unfold gz_head; exact GH.
Qed.

(** A serious error, no stall, nothing buffered: NULL. *)
Lemma ggt_blocked : forall (buf len nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (ghd 0 nxt pos eof past skip err 0) ->
  0 < buf < 2^63 -> 0 < len < 2^31 -> mode = GZ_READ -> - 2^31 <= err < 2^31 -> err <> Z_OK -> err <> Z_BUF_ERROR ->
  mem_inv psegs m ->
  evt psegs (ggt_ret 0 [(lo, bv_unsigned sp)] (fun m' => rw_cells psegs m' A (ghd 0 nxt pos eof past skip err 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_GETS) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HB HL EM HE N0 N5 MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. subst mode. unfold GZ_READ in GH.
  unfold Z_OK, Z_BUF_ERROR in N0, N5.
  unfold GZ_GETS. carve_frame 96%nat STK.
  do 16 zs. br_false. do 2 zs. br_false. do 2 zs. br_ge_false. do 4 zs. br_false. do 3 zs. br_false. zs. br_false.
  do 2 zs. br_false. do 2 zs. br_true. do 13 zs. release_frame FR STK (bv_unsigned sp). zs.
  ggt_ret_done MU WM STK. unfold glk_hd, GZ_READ; exact GH.
Qed.

(** Reading (err Z_OK / Z_BUF_ERROR, or something buffered), no stall: the frame pushed, to the skip test. *)
Lemma ggt_good0 : forall (buf len have nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (ghd have nxt pos eof past skip err 0) ->
  0 < buf < 2^63 -> 0 < len < 2^31 -> mode = GZ_READ -> - 2^31 <= err < 2^31 -> 0 <= have < 2^31 ->
  (err = Z_OK \/ err = Z_BUF_ERROR \/ have <> 0) -> mem_inv psegs m ->
  evt psegs (ggt_at PC_GGT_SKT buf len [(lo, bv_unsigned sp)]
               (fun m' => rw_cells psegs m' A (ghd have nxt pos eof past skip err 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_GETS) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HB HL EM HE HH HR MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. subst mode. unfold GZ_READ in GH.
  unfold Z_OK, Z_BUF_ERROR in HR.
  unfold GZ_GETS. carve_frame 96%nat STK.
  do 16 zs. br_false. do 2 zs. br_false. do 2 zs. br_ge_false. do 4 zs. br_false. do 3 zs.
  destruct (Z.eq_dec err (-5)) as [E5|N5]; [| destruct (Z.eq_dec err 0) as [E0|N0]].
  - subst err. br_true. do 2 zs. br_true.
    ggt_at_done FR STK MU WM. split; [unfold glk_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - subst err. br_false. zs. br_true. do 2 zs. br_true.
    ggt_at_done FR STK MU WM. split; [unfold glk_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - assert (Hh : have <> 0) by lia.
    br_false. zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
    ggt_at_done FR STK MU WM. split; [unfold glk_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** Reading with a stall pending: the frame pushed, gz_error(state, Z_OK, NULL), returning to the skip test. *)
Lemma ggt_unstall : forall (buf len have nxt pos eof past skip err ag : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (ghd have nxt pos eof past skip err ag) ->
  0 < buf < 2^63 -> 0 < len < 2^31 -> mode = GZ_READ -> - 2^31 <= err < 2^31 -> - 2^31 <= ag < 2^31 -> ag <> 0 ->
  mem_inv psegs m ->
  evt psegs (ggt_unst_call buf len [(lo, bv_unsigned sp)]
               (fun m' => rw_cells psegs m' A (ghd have nxt pos eof past skip err ag))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_GETS) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HB HL EM HE HG NG MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. subst mode. unfold GZ_READ in GH.
  unfold GZ_GETS, GZ_ERROR_FN, PC_GGT_SKT. carve_frame 96%nat STK.
  do 16 zs. br_false. do 2 zs. br_false. do 2 zs. br_ge_false. do 4 zs. br_false. do 3 zs.
  destruct (Z.eq_dec err (-5)) as [E5|N5]; [| destruct (Z.eq_dec err 0) as [E0|N0]].
  - subst err. br_true. do 2 zs. br_false. do 4 zs.
    apply evt_done. unfold ggt_unst_call. do 13 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - subst err. br_false. zs. br_true. do 2 zs. br_false. do 4 zs.
    apply evt_done. unfold ggt_unst_call. do 13 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_false. zs. br_false. do 2 zs. br_true. do 2 zs. br_false. do 4 zs.
    apply evt_done. unfold ggt_unst_call. do 13 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The skip test                                                             *)
(* ------------------------------------------------------------------------- *)

(** No skip pending: on to the main part. *)
Lemma ggt_s_noskip : forall (buf len have nxt pos eof past err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos eof past 0 err) -> mem_inv psegs m ->
  evt psegs (ggt_at PC_GGT_MAIN buf len [] (fun m' => rw_cells psegs m' A (hd have nxt pos eof past 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) x19 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SKT) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_SKT. do 2 zs. br_true.
  ggt_at_done FR STK MU WM. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** A skip pending: the skip loop with [rem = skip]. *)
Lemma ggt_s_skip : forall (buf len have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos eof past skip err) -> 0 < skip < 2^63 -> mem_inv psegs m ->
  evt psegs (ggt_skip buf len skip [] (fun m' => rw_cells psegs m' A (hd have nxt pos eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) x19 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SKT) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HS MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_SKT. do 2 zs. br_false. do 2 zs.
  apply evt_done. unfold ggt_skip. do 23 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The skip loop                                                             *)
(* ------------------------------------------------------------------------- *)

(** [rem <= have]: skip [rem] bytes of out (skip becomes 0), then the main part. *)
Lemma ggs_done : forall (buf len rem have nxt pos eof past err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos eof past rem err) -> 0 < have < 2^31 -> 0 < rem <= have ->
  0 <= nxt -> nxt + have < 2^64 -> - 2^63 <= pos -> pos + have < 2^63 -> mem_inv psegs m ->
  evt psegs (ggt_at PC_GGT_MAIN buf len [(A, A + 136)]
               (fun m' => rw_cells psegs m' A (hd (have - rem) (nxt + rem) (pos + rem) eof past 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SKIP) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HH HR HN1 HN2 HP1 HP2 MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_SKIP. do 2 zs. br_false. do 2 zs.
  destruct (Z.eq_dec rem have) as [E|E].
  - subst rem. br_false_s. do 15 zs. br_true.
    rewrite ?(Z.mod_small have 4294967296) in GH by lia. rewrite ?(Z.mod_small have 4294967296) by lia.
    rewrite ?Z.sub_diag in GH |- *.
    ggt_at_done FR STK MU WM. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_true_s. do 13 zs. br_true.
    rewrite ?(Z.mod_small rem 4294967296) in GH by lia. rewrite ?(Z.mod_small rem 4294967296) by lia.
    rewrite ?Z.sub_diag in GH |- *.
    ggt_at_done FR STK MU WM. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** [rem > have]: skip all of out, then the skip loop again with [rem - have]. *)
Lemma ggs_more : forall (buf len rem have nxt pos eof past err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos eof past rem err) -> 0 < have < 2^31 -> have < rem < 2^63 ->
  0 <= nxt -> nxt + have < 2^64 -> - 2^63 <= pos -> pos + have < 2^63 -> mem_inv psegs m ->
  evt psegs (ggt_skip buf len (rem - have) [(A, A + 136)]
               (fun m' => rw_cells psegs m' A (hd (have - have) (nxt + have) (pos + have) eof past (rem - have) err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SKIP) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HH HR HN1 HN2 HP1 HP2 MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_SKIP. do 2 zs. br_false. do 2 zs. br_false_s. do 15 zs. br_false.
  rewrite ?(Z.mod_small have 4294967296) in GH by lia. rewrite ?(Z.mod_small have 4294967296) by lia.
  apply evt_done. unfold ggt_skip. do 23 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** out empty at the end of the input, how GZIP and err Z_OK: gz_error(state, Z_BUF_ERROR, "unexpected end of
    file"), returning to [PC_GGT_SPAST]. *)
Lemma ggs_eof_err : forall (buf len rem nxt pos eof past skip no ao : Z)
    (ra' sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hd 0 nxt pos eof past skip 0) -> rw_cells psegs m (A + 136) (zpub no ao) ->
  how = 2 -> eof <> 0 -> - 2^31 <= eof < 2^31 ->
  evt psegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz PC_GGT_SPAST) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz A)
                             (wz (-5)) (wz GDC_MSG_EOF) a3 a4 a5 a6 a7 (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11
                             t3 t4 t5 t6)
                        F (wz GZ_ERROR_FN) fc None m (seg_rom psegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SKIP) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH ZP Hw HE HEr. subst how.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_SKIP, PC_GGT_SPAST, GZ_ERROR_FN, GDC_MSG_EOF.
  do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_true. do 3 zs. br_false. do 2 zs. br_false. do 5 zs.
  apply evt_done. do 12 eexists. reflexivity.
Qed.

(** out empty at the end of the input, how not GZIP or err set: on to [PC_GGT_SPAST]. *)
Lemma ggs_eof_skip : forall (buf len rem nxt pos eof past skip err no ao : Z)
    (ra' sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hd 0 nxt pos eof past skip err) -> rw_cells psegs m (A + 136) (zpub no ao) ->
  (how <> 2 \/ err <> 0) -> - 2^31 <= how < 2^31 -> - 2^31 <= err < 2^31 ->
  eof <> 0 -> - 2^31 <= eof < 2^31 ->
  evt psegs (fun ms' => exists a0 a1,
               ms' = MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
                             (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
                        F (wz PC_GGT_SPAST) fc None m (seg_rom psegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SKIP) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH ZP Hhe Hw Her HE HEr.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_SKIP, PC_GGT_SPAST.
  do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_true. do 3 zs.
  destruct (Z.eq_dec how 2) as [E2|N2].
  - assert (Hr : err <> 0) by (destruct Hhe as [N|N]; [contradiction| exact N]). subst how.
    br_false. do 2 zs. br_true.
    apply evt_done. do 2 eexists. reflexivity.
  - br_true.
    apply evt_done. do 2 eexists. reflexivity.
Qed.

(** At [PC_GGT_SPAST], len >= 2: past = 1, skip = 0, left = len - 1, the copy loop. *)
Lemma ggs_past_loop : forall (buf len have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos eof past skip err) -> 0 <= have < 2^31 -> 1 < len < 2^31 ->
  mem_inv psegs m ->
  evt psegs (ggt_loop buf len buf (len - 1) have [(A, A + 136)]
               (fun m' => rw_cells psegs m' A (hd have nxt pos eof 1 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) x19 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SPAST) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HH HL MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_SPAST. do 6 zs. br_true. do 3 zs.
  apply evt_done. unfold ggt_loop. do 21 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** At [PC_GGT_SPAST], len = 1: past = 1, skip = 0, to the NUL with nothing copied. *)
Lemma ggs_past_nul : forall (buf have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos eof past skip err) -> mem_inv psegs m ->
  evt psegs (ggt_bp PC_GGT_NUL buf 1 buf [(A, A + 136)] (fun m' => rw_cells psegs m' A (hd have nxt pos eof 1 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz 1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) x19 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SPAST) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_SPAST, PC_GGT_NUL. do 6 zs. br_false. zs.
  apply evt_done. unfold ggt_bp. do 24 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** out empty, eof not set: gz_fetch(state). *)
Lemma ggs_to_fetch : forall (buf len rem nxt pos past skip err : Z)
    (ra' sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hd 0 nxt pos 0 past skip err) ->
  evt psegs (fun ms' => exists a1,
               ms' = MS (mkR (wz PC_GGT_SFETCH) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m (seg_rom psegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SKIP) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_SKIP, PC_GGT_SFETCH, GZ_FETCH. do 2 zs. br_true. do 2 zs. br_true. do 2 zs.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_fetch returned -1 with out empty: NULL. *)
Lemma ggs_fetch_m1 : forall (buf len nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd 0 nxt pos eof past skip err) -> mem_inv psegs m ->
  evt psegs (ggt_ret 0 [] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GGT_SFETCH) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SFETCH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_SFETCH. zs. br_false. do 2 zs. br_true. do 13 zs. release_frame FR STK (bv_unsigned sp). zs.
  ggt_ret_done MU WM STK. exact I.
Qed.

(** gz_fetch returned 0 (or -1 leaving bytes in out), a skip still pending: the skip loop again. *)
Lemma ggs_fetch_loop : forall (buf len r have nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos eof past skip err) -> (r = 0 \/ (r = -1 /\ have <> 0)) ->
  0 <= have < 2^31 -> 0 < skip < 2^63 -> mem_inv psegs m ->
  evt psegs (ggt_skip buf len skip [] (fun m' => rw_cells psegs m' A (hd have nxt pos eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GGT_SFETCH) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SFETCH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH Hr HH HS MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_SFETCH, PC_GGT_SKIP.
  destruct Hr as [->|[-> Hh]].
  - zs. br_true. do 2 zs. br_true.
    apply evt_done. unfold ggt_skip. do 23 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
    apply evt_done. unfold ggt_skip. do 23 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_fetch returned 0 (or -1 leaving bytes in out), the skip done: the main part. *)
Lemma ggs_fetch_main : forall (buf len r have nxt pos eof past err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos eof past 0 err) -> (r = 0 \/ (r = -1 /\ have <> 0)) ->
  0 <= have < 2^31 -> mem_inv psegs m ->
  evt psegs (ggt_at PC_GGT_MAIN buf len [] (fun m' => rw_cells psegs m' A (hd have nxt pos eof past 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GGT_SFETCH) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SFETCH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH Hr HH MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_SFETCH, PC_GGT_MAIN.
  destruct Hr as [->|[-> Hh]].
  - zs. br_true. do 2 zs. br_false.
    ggt_at_done FR STK MU WM. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - zs. br_false. do 2 zs. br_false. do 2 zs. br_false.
    ggt_at_done FR STK MU WM. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The main part                                                             *)
(* ------------------------------------------------------------------------- *)

(** len = 1: no room for a byte: the empty string (to the NUL at buf). *)
Lemma ggm_left0 : forall (buf : Z) (P : mem -> Prop)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  P m -> mem_inv psegs m ->
  evt psegs (ggt_bp PC_GGT_NUL buf 1 buf [] P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz 1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) x19 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_MAIN) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK HP MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold PC_GGT_MAIN, PC_GGT_NUL. do 3 zs. br_true.
  apply evt_done. unfold ggt_bp. do 24 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [exact HP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** len >= 2: left = len - 1, the copy loop. *)
Lemma ggm_start : forall (buf len have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos eof past skip err) -> 0 <= have < 2^31 -> 1 < len < 2^31 -> mem_inv psegs m ->
  evt psegs (ggt_loop buf len buf (len - 1) have [] (fun m' => rw_cells psegs m' A (hd have nxt pos eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz buf) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) x19 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_MAIN) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HH HL MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_MAIN. do 3 zs. br_false. do 3 zs.
  apply evt_done. unfold ggt_loop. do 21 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The copy loop                                                             *)
(* ------------------------------------------------------------------------- *)

(** x.have <> 0: memchr(x.next, '\n', n), n = min(x.have, left). *)
Lemma ggl_to_memchr : forall (str len bp left have nxt pos eof past skip err : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hd have nxt pos eof past skip err) -> 0 < have < 2^31 -> 0 < left < 2^31 -> 0 <= nxt < 2^64 ->
  evt psegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz PC_GGT_CHR) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len)
                             (wz nxt) (wz 10) (wz (Z.min have left)) a3 a4 a5 a6 a7 (wz A) (wz bp) x20 (wz nxt) x22
                             (wz left) (wz (-1)) (wz (Z.min have left)) x26 s11 t3 t4 t5 t6)
                        F (wz GG_MEMCHR) fc None m (seg_rom psegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz have) x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_LOOP) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH HH HL HN.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_LOOP. zs. br_true.
  destruct (Z_lt_le_dec have left) as [E|E].
  - zs. br_true. do 6 zs. rewrite ?(Z.mod_small have 4294967296) by lia. rewrite (Z.min_l have left) by lia.
    apply evt_done. do 12 eexists. reflexivity.
  - zs. br_false. do 7 zs. rewrite ?(Z.mod_small left 4294967296) by lia. rewrite (Z.min_r have left) by lia.
    apply evt_done. do 12 eexists. reflexivity.
Qed.

(** x.have = 0: gz_fetch(state). *)
Lemma ggl_to_fetch : forall (str len bp left : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt psegs (fun ms' => exists a1,
               ms' = MS (mkR (wz PC_GGT_MFETCH) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz A) (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz 0) x26 s11
                             t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m (seg_rom psegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz 0) x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_LOOP) fc None m (seg_rom psegs)).
Proof.
  intros until m.
  unfold PC_GGT_LOOP, PC_GGT_MFETCH, GZ_FETCH. zs. br_false. do 2 zs.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_fetch returned 0 or -1 with bytes in out: memchr as at the loop's head. *)
Lemma ggl_fetch_have : forall (str len bp left r have nxt pos eof past skip err : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x25 x26 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hd have nxt pos eof past skip err) -> (r = 0 \/ r = -1) ->
  0 < have < 2^31 -> 0 < left < 2^31 -> 0 <= nxt < 2^64 ->
  evt psegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz PC_GGT_CHR) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len)
                             (wz nxt) (wz 10) (wz (Z.min have left)) a3 a4 a5 a6 a7 (wz A) (wz bp) x20 (wz nxt) x22
                             (wz left) (wz (-1)) (wz (Z.min have left)) x26 s11 t3 t4 t5 t6)
                        F (wz GG_MEMCHR) fc None m (seg_rom psegs))
    (MS (mkR (wz PC_GGT_MFETCH) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 (wz left) (wz (-1)) x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_MFETCH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH Hr HH HL HN.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_MFETCH.
  destruct Hr as [->| ->]; do 2 zs; [br_false; zs; br_true | br_true; zs; br_false];
    (destruct (Z_lt_le_dec have left) as [E|E];
     [ zs; br_true; do 6 zs; rewrite ?(Z.mod_small have 4294967296) by lia; rewrite (Z.min_l have left) by lia;
       apply evt_done; do 12 eexists; reflexivity
     | zs; br_false; do 7 zs; rewrite ?(Z.mod_small left 4294967296) by lia; rewrite (Z.min_r have left) by lia;
       apply evt_done; do 12 eexists; reflexivity ]).
Qed.

(** gz_fetch returned 0 with out still empty, nothing copied: past = 1, NULL. *)
Lemma ggl_past_null : forall (str len left nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd 0 nxt pos eof past skip err) -> 1 < len < 2^31 -> 0 <= str < 2^64 -> mem_inv psegs m ->
  evt psegs (ggt_ret 0 [(A, A + 136)] (fun m' => rw_cells psegs m' A (hd 0 nxt pos eof 1 skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GGT_MFETCH) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz str) x20 x21 x22 (wz left) (wz (-1)) x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_MFETCH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HL HS MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_MFETCH. do 2 zs. br_false. zs. br_false. do 5 zs. br_ge_true. zs. br_false.
  do 15 zs. release_frame FR STK (bv_unsigned sp). zs.
  ggt_ret_done MU WM STK. unfold gz_head; exact GH.
Qed.

(** gz_fetch returned 0 with out still empty, bytes copied: past = 1, to the NUL. *)
Lemma ggl_past_mark : forall (str len bp left nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd 0 nxt pos eof past skip err) -> 1 < len < 2^31 -> 0 < str < bp -> bp < 2^63 ->
  mem_inv psegs m ->
  evt psegs (ggt_bp PC_GGT_NUL str len bp [(A, A + 136)] (fun m' => rw_cells psegs m' A (hd 0 nxt pos eof 1 skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GGT_MFETCH) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 (wz left) (wz (-1)) x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_MFETCH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HL Hstr Hbp MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_MFETCH, PC_GGT_NUL. do 2 zs. br_false. zs. br_false. do 5 zs. br_ge_true. zs. br_true.
  apply evt_done. unfold ggt_bp. do 24 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_fetch returned -1 with out still empty: the exit. *)
Lemma ggl_fetch_m1 : forall (str len bp left nxt pos eof past skip err : Z) (P : mem -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  rw_cells psegs m A (hd 0 nxt pos eof past skip err) -> P m -> mem_inv psegs m ->
  evt psegs (ggt_bp PC_GGT_EXIT str len bp [] P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GGT_MFETCH) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 (wz left) (wz (-1)) x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_MFETCH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK GH HP MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_MFETCH, PC_GGT_EXIT. do 2 zs. br_true. zs. br_true.
  apply evt_done. unfold ggt_bp. do 24 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [exact HP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** memchr returned [r]: memcpy(bp, x.next, n'), [n'] = n if r = NULL, else the bytes through the newline. *)
Definition ggt_n' (r nxt n : Z) : Z := if r =? 0 then n else r - nxt + 1.

Lemma ggl_to_memcpy : forall (str len bp left n nxt r : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x22 x26 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 < n < 2^31 -> 0 < nxt < 2^63 -> (r = 0 \/ nxt <= r < nxt + n) ->
  evt psegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz PC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len)
                             (wz bp) (wz nxt) (wz (ggt_n' r nxt n)) a3 a4 a5 a6 a7 (wz A) (wz bp) (wz r) (wz nxt)
                             (wz (ggt_n' r nxt n)) (wz left) (wz (-1)) (wz n) (wz (ggt_n' r nxt n)) s11 t3 t4 t5 t6)
                        F (wz GG_MEMCPY) fc None m (seg_rom psegs))
    (MS (mkR (wz PC_GGT_CHR) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 (wz nxt) x22 (wz left) (wz (-1)) (wz n) x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_CHR) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros HN HX HR.
  unfold PC_GGT_CHR, GG_MEMCPY, ggt_n'. do 3 zs.
  destruct HR as [E|E].
  - subst r. br_true. replace (0 =? 0) with true by reflexivity.
    do 6 zs. rewrite ?(Z.mod_small n 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
  - assert (Er : r <> 0) by lia. br_false. replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact Er).
    do 2 zs. do 6 zs.
    rewrite ?(Z.mod_small (r - nxt + 1) 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
Qed.

Lemma ggt_byte0 : Z_to_bv 8 (bv_unsigned (wz 0)) = Z_to_bv 8 0.
Proof. rewrite unsigned_lit by lia. reflexivity. Qed.

(** memcpy returned, memchr found no newline and [n' < left]: the state updated, the copy loop again. *)
Lemma ggl_more : forall (str len bp left n n' have nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos eof past skip err) -> 0 < n' <= have -> have < 2^31 -> n' < left < 2^31 ->
  0 < nxt -> nxt + n' < 2^63 -> - 2^62 <= pos < 2^62 -> 0 < bp -> bp + n' < 2^63 -> mem_inv psegs m ->
  evt psegs (ggt_loop str len (bp + n') (left - n') (have - n') [(A, A + 136)]
               (fun m' => rw_cells psegs m' A (hd (have - n') (nxt + n') (pos + n') eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) (wz 0) (wz nxt) (wz n') (wz left) (wz (-1)) (wz n) (wz n') s11 t3 t4 t5 t6)
        F (wz PC_GGT_CPY) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HK HH HL HN HN' HP HB HB' MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_CPY. do 11 zs. br_false. do 2 zs. br_true.
  rewrite ?(Z.mod_small n' 4294967296) in GH by lia. rewrite ?(Z.mod_small n' 4294967296) by lia.
  apply evt_done. unfold ggt_loop. do 21 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** memcpy returned, memchr found the newline or [n' = left]: the state updated, to the exit. *)
Lemma ggl_out : forall (str len bp left n n' r have nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hd have nxt pos eof past skip err) -> 0 < n' <= have -> have < 2^31 -> n' <= left < 2^31 ->
  (0 < r < 2^63 \/ (r = 0 /\ n' = left)) ->
  0 < nxt -> nxt + n' < 2^63 -> - 2^62 <= pos < 2^62 -> 0 < bp -> bp + n' < 2^63 -> mem_inv psegs m ->
  evt psegs (ggt_bp PC_GGT_EXIT str len (bp + n') [(A, A + 136)]
               (fun m' => rw_cells psegs m' A (hd (have - n') (nxt + n') (pos + n') eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) (wz r) (wz nxt) (wz n') (wz left) (wz (-1)) (wz n) (wz n') s11 t3 t4 t5 t6)
        F (wz PC_GGT_CPY) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HK HH HL HR HN HN' HP HB HB' MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GGT_CPY, PC_GGT_EXIT. do 11 zs.
  destruct HR as [Hr|[Hr Hl]].
  - br_true.
    rewrite ?(Z.mod_small n' 4294967296) in GH by lia.
    apply evt_done. unfold ggt_bp. do 24 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - subst r left. br_false. do 2 zs. br_false.
    rewrite ?(Z.mod_small n' 4294967296) in GH by lia.
    apply evt_done. unfold ggt_bp. do 24 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The exit                                                                  *)
(* ------------------------------------------------------------------------- *)

(** The exit, nothing copied: NULL. *)
Lemma ggx_null : forall (str len : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 -> 1 < len < 2^31 -> mem_inv psegs m ->
  evt psegs (ggt_ret 0 [] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz str) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_EXIT) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 HL MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold PC_GGT_EXIT. do 2 zs. br_false_s. zs. br_false. do 15 zs. release_frame FR STK (bv_unsigned sp). zs.
  ggt_ret_done MU WM STK. exact I.
Qed.

(** The exit, bytes copied: to the NUL. *)
Lemma ggx_to_nul : forall (str len bp : Z) (P : mem -> Prop)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  P m -> 1 < len < 2^31 -> 0 < str < bp -> bp < 2^63 -> mem_inv psegs m ->
  evt psegs (ggt_bp PC_GGT_NUL str len bp [] P ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_EXIT) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK HP HL Hstr Hbp MI.
  try unfold ggt_frame in FR. pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold PC_GGT_EXIT, PC_GGT_NUL. do 2 zs. br_false_s. zs. br_true.
  apply evt_done. unfold ggt_bp. do 24 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [exact HP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** The NUL at [bp] (inside the caller's array [bs] at [Bf]), and [str]. *)
Lemma ggx_nul : forall (str len bp Bf i : Z) (bs : list byte)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x21 x22 x23 x24 x25 x26 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> stk psegs m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  u8arr psegs m Bf bs -> (Bf + Z.of_nat (length bs) <= lo \/ bv_unsigned sp <= Bf) -> bp = Bf + i ->
  0 <= i < Z.of_nat (length bs) -> 0 < Bf -> Bf + Z.of_nat (length bs) < 2^63 -> 0 < str < 2^63 -> mem_inv psegs m ->
  evt psegs (ggt_ret str [(Bf, Bf + Z.of_nat (length bs))] (fun m' => u8arr psegs m' Bf (upd bs (Z.to_nat i) (Z_to_bv 8 0)))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz str) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_NUL) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 U HBS Ebp Hi HB0 HB63 Hstr MI. subst bp.
  try unfold ggt_frame in FR. pose proof (munch_refl [(Bf, Bf + Z.of_nat (length bs))] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold PC_GGT_NUL.
  ggt_sb U i.
  zs. do 13 zs. release_frame FR STK (bv_unsigned sp). zs.
  ggt_ret_done MU WM STK. rewrite ?ggt_byte0 in *. exact U0.
Qed.

End Gets.
