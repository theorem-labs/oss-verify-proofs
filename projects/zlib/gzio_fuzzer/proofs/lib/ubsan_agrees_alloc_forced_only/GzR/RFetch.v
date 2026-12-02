(* SPDX-License-Identifier: MIT *)
(** * GzR.RFetch — gz_fetch and gzdirect (zlib 1.4 gzread.c l.255-289 and gzdirect) on gzio_fuzzer's plain image:
    the machine segments

    gz_fetch at 0x2048c, frame 48 (ra, s0 .. s3; s0 = state, s1 = the result, s2 = 2 = GZIP, s3 the caller's):
    - [gft_entry_m1]: err neither Z_OK nor Z_BUF_ERROR and again = 0: -1 at once;
    - [gft_entry_go]: else the loop head [PC_GFT_HEAD];
    - at the head: [gft_head_look] (how = LOOK: gz_look), [gft_head_gzip] (how = GZIP: next_out = out,
      avail_out = size << 1, then gz_decomp);
    - after gz_look ([PC_GFT_LOOK]): [gft_look_m1] (-1), [gft_look_look] (how still LOOK: 0), [gft_look_go] (else the
      loop test, s1 = -1);
    - after gz_decomp ([PC_GFT_DECOMP]): [gft_dc_m1] (-1), [gft_dc_go] (else the loop test, s1 = -1);
    - the loop test [PC_GFT_TEST]: [gft_test_ret] (x.have <> 0, or eof with avail_in = 0: 0), [gft_test_loop] (else
      the head).
    The COPY arm and the default arm are not walked: a plain read handle is at LOOK or GZIP.
    gzdirect at 0x20634: [gdr_null] (NULL: 0), [gdr_nolook] (not a fresh read state: direct == 1), [gdr_to_look] and
    [gdr_after_look] (gz_look, then 1.4's gz_skip_have inline, then direct == 1). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import RAvail RLook RDecomp14.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_FETCH : Z := 0x20590.
Definition PC_GFT_HEAD : Z := 0x205c8.     (* the loop head: switch (state->how) *)
Definition PC_GFT_DECOMP : Z := 0x205f0.   (* return from gz_decomp in gz_fetch *)
Definition PC_GFT_LOOK : Z := 0x20604.     (* return from gz_look in gz_fetch *)
Definition PC_GFT_TEST : Z := 0x20614.     (* while (state->x.have == 0 && (!state->eof || strm->avail_in)) *)
Definition GZ_DIRECT : Z := 0x20738.
Definition PC_GDR_LOOK : Z := 0x20770.     (* return from gz_look in gzdirect *)

(** gzdirect's result: [direct - 1 == 0], as seqz computes it. *)
Lemma gdr_res : forall d, - 2 ^ 31 <= d < 2 ^ 31 ->
  wz (Z.b2z ((d + -1) mod 18446744073709551616 <? 1)) = wz (if d =? 1 then 1 else 0).
Proof.
  intros d H. destruct (Z.eq_dec d 1) as [->|N]; [reflexivity|].
  replace (d =? 1) with false by (symmetry; apply Z.eqb_neq; exact N).
  replace ((d + -1) mod 18446744073709551616 <? 1) with false by (symmetry; apply Z.ltb_ge; Z.div_mod_to_equations; lia).
  reflexivity.
Qed.

Section Fetch.
Variables (A lo : Z) (gp tp : word).
Variables (pos mode fd path size want inp outp direct ag start past level strategy reset skip err msg : Z).
Variables (pa pd pad1 : list byte) (ti to : Z) (zp1 zp2 : list byte).

Local Notation head have nxt jk how eof :=
  (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err msg
          pa pd pad1).
Local Notation zpub ni ain no ao := (zs_head ni ain ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : 0x60000 <= lo.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2 ^ 63.

(** gz_fetch's frame: the callee-saved registers it pushed (the low 8 bytes unused). *)
Local Notation frm j s3 s2 s1 s0 ra := [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The register file in the loop: s0 = state, [s1v] the result so far, s2 = 2. *)
Local Notation FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 :=
  (mkR ra' sp gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 (wz 2) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).

(** A serious error and no stall: -1 at once. *)
Lemma gft_entry_m1 : forall (have nxt jk how eof : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells psegs m A (head have nxt jk how eof) ->
  err <> -5 -> err <> 0 -> ag = 0 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
               /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' A (head have nxt jk how eof))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_FETCH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH Hm5 Hm0 Hag Herr MI. subst ag.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_FETCH. carve_frame 48%nat STK.
  do 10 zs. br_false. zs. br_false. do 2 zs. br_true. do 2 zs.
  do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

(** Z_OK, Z_BUF_ERROR or a stall: the frame pushed, to the loop head. *)
Lemma gft_entry_go : forall (have nxt jk how eof : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells psegs m A (head have nxt jk how eof) ->
  (err = -5 \/ err = 0 \/ ag <> 0) -> - 2 ^ 31 <= err < 2 ^ 31 -> - 2 ^ 31 <= ag < 2 ^ 31 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists a0 a1 m' j,
               ms' = MS (FR ra (wz (bv_unsigned sp + -48)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1 s3 s4 s5 s6 s7 s8 s9 s10
                            s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' (bv_unsigned sp + -48) (frm j s3 s2 s1 s0 ra)
               /\ stk psegs m' lo (bv_unsigned sp + -48)
               /\ rw_cells psegs m' A (head have nxt jk how eof)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_FETCH) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH Hgo Herr Hag MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_FETCH, PC_GFT_HEAD. carve_frame 48%nat STK.
  do 10 zs.
  destruct (Z.eq_dec err (-5)) as [E5|N5].
  - br_true. zs.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_false. zs. destruct (Z.eq_dec err 0) as [E0|N0].
    + br_true. zs.
      apply evt_done. do 4 eexists. split; [reflexivity|].
      split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
      split; [exact MU|]. split; [exact WM| eassumption].
    + br_false. do 2 zs. assert (Hag0 : ag <> 0) by (destruct Hgo as [E|[E|E]]; [contradiction| contradiction| exact E]).
      br_false. zs.
      apply evt_done. do 4 eexists. split; [reflexivity|].
      split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
      split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** The head at LOOK: gz_look(state). *)
Lemma gft_head_look : forall (have nxt jk eof : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (head have nxt jk 0 eof) -> mem_inv psegs m ->
  evt psegs (fun ms' => ms' = MS (FR (wz PC_GFT_LOOK) sp t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9
                                     s10 s11 t3 t4 t5 t6) F (wz GZ_LOOK) fc None m (seg_rom psegs))
    (MS (FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc
        None m (seg_rom psegs)).
Proof.
  intros until m. intros GH MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_HEAD, PC_GFT_LOOK, GZ_LOOK.
  do 2 zs. br_true. do 2 zs.
  apply evt_done. reflexivity.
Qed.

(** The head at GZIP: next_out = out, avail_out = size << 1, gz_decomp(state). *)
Lemma gft_head_gzip : forall (have nxt jk eof ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (head have nxt jk 2 eof) -> rw_cells psegs m (A + 136) (zpub ni ain no ao) ->
  0 <= size < 2 ^ 30 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a1 m',
               ms' = MS (FR (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11
                            t3 t4 t5 t6) F (wz GDC_DECOMP) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' A (head have nxt jk 2 eof)
               /\ rw_cells psegs m' (A + 136) (zpub ni ain outp (size * 2))
               /\ munch [(A + 136, A + 184)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc
        None m (seg_rom psegs)).
Proof.
  intros until m. intros GH ZP Hsz MI.
  pose proof (munch_refl [(A + 136, A + 184)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_HEAD, PC_GFT_DECOMP, GDC_DECOMP.
  do 2 zs. br_false. zs. br_false. do 7 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|].
  split; [unfold zs_head; rewrite Z.shiftl_mul_pow2 in ZP by lia; exact ZP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_fetch's return from inside its frame with s1 = [r]. *)
Lemma gft_ret : forall (r have nxt jk how eof : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -48) (frm j s3 s2 s1 s0 ra) ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells psegs m A (head have nxt jk how eof) ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
               /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' A (head have nxt jk how eof))
    (MS (FR ra' (wz (bv_unsigned sp + -48)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz r) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
            t6) F (wz 0x206dc) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FRm STK LO1 SP63 GH MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  do 7 zs. release_frame FRm STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

(** gz_look returned -1: to the return, s1 = -1. *)
Lemma gft_look_m1 : forall (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  mem_inv psegs m ->
  evt psegs (fun ms' => ms' = MS (FR (wz PC_GFT_LOOK) sp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 (wz (-1)) s3 s4 s5 s6
                                     s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x206dc) fc None m (seg_rom psegs))
    (MS (FR (wz PC_GFT_LOOK) sp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (wz PC_GFT_LOOK) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros MI. unfold PC_GFT_LOOK.
  do 2 zs. br_true.
  apply evt_done. reflexivity.
Qed.

(** gz_look returned 0 with how still LOOK: to the return, s1 = 0. *)
Lemma gft_look_look : forall (have nxt jk eof : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (head have nxt jk 0 eof) -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a0, ms' = MS (FR (wz PC_GFT_LOOK) sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz 0) s3 s4 s5 s6
                                                s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x206dc) fc None m (seg_rom psegs))
    (MS (FR (wz PC_GFT_LOOK) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (wz PC_GFT_LOOK) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_LOOK.
  do 2 zs. br_false. do 2 zs. br_true. do 2 zs.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_look returned 0 with how GZIP (or COPY): to the loop test, s1 = -1. *)
Lemma gft_look_go : forall (have nxt jk how eof : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (head have nxt jk how eof) -> how <> 0 -> - 2 ^ 31 <= how < 2 ^ 31 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a0, ms' = MS (FR (wz PC_GFT_LOOK) sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (-1)) s3 s4 s5
                                                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc None m
                                         (seg_rom psegs))
    (MS (FR (wz PC_GFT_LOOK) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (wz PC_GFT_LOOK) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH Hh Hhr MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_LOOK, PC_GFT_TEST.
  do 2 zs. br_false. do 2 zs. br_false.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_decomp returned -1: to the return, s1 = -1. *)
Lemma gft_dc_m1 : forall (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv psegs m ->
  evt psegs (fun ms' => ms' = MS (FR (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 (wz (-1)) s3 s4 s5 s6
                                     s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x206dc) fc None m (seg_rom psegs))
    (MS (FR (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFT_DECOMP) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros MI. unfold PC_GFT_DECOMP.
  do 2 zs. br_false. zs.
  apply evt_done. reflexivity.
Qed.

(** gz_decomp returned 0: to the loop test, s1 = -1. *)
Lemma gft_dc_go : forall (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv psegs m ->
  evt psegs (fun ms' => ms' = MS (FR (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (-1)) s3 s4 s5 s6
                                     s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc None m (seg_rom psegs))
    (MS (FR (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFT_DECOMP) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros MI. unfold PC_GFT_DECOMP, PC_GFT_TEST.
  do 2 zs. br_true.
  apply evt_done. reflexivity.
Qed.

(** The loop test, done: x.have <> 0, or eof with avail_in = 0: to the return, s1 = 0. *)
Lemma gft_test_ret : forall (have nxt jk how eof ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (head have nxt jk how eof) -> rw_cells psegs m (A + 136) (zpub ni ain no ao) ->
  (have <> 0 \/ (eof <> 0 /\ ain = 0)) -> - 2 ^ 31 <= have < 2 ^ 31 -> - 2 ^ 31 <= eof < 2 ^ 31 ->
  0 <= ain < 2 ^ 32 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a0, ms' = MS (FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz 0) s3 s4 s5 s6 s7 s8 s9 s10
                                                s11 t3 t4 t5 t6) F (wz 0x206dc) fc None m (seg_rom psegs))
    (MS (FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc
        None m (seg_rom psegs)).
Proof.
  intros until m. intros GH ZP Hc Hhv Hef Hai MI.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_TEST.
  do 2 zs. destruct (Z.eq_dec have 0) as [H0|H0].
  - br_false. destruct Hc as [Hc|[He Ha]]; [contradiction|].
    do 2 zs. br_false. do 2 zs. br_false. do 2 zs.
    apply evt_done. eexists. reflexivity.
  - br_true. do 2 zs.
    apply evt_done. eexists. reflexivity.
Qed.

(** The loop test, again: x.have = 0 and (no eof or input left): to the head. *)
Lemma gft_test_loop : forall (nxt jk how eof ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (head 0 nxt jk how eof) -> rw_cells psegs m (A + 136) (zpub ni ain no ao) ->
  (eof = 0 \/ ain <> 0) -> - 2 ^ 31 <= eof < 2 ^ 31 -> 0 <= ain < 2 ^ 31 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a0, ms' = MS (FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10
                                                s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc None m (seg_rom psegs))
    (MS (FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc
        None m (seg_rom psegs)).
Proof.
  intros until m. intros GH ZP Hc Hef Hai MI.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_TEST, PC_GFT_HEAD.
  do 2 zs. br_false. do 2 zs. destruct (Z.eq_dec eof 0) as [E0|E0].
  - br_true. apply evt_done. eexists. reflexivity.
  - br_false. destruct Hc as [Hc|Hc]; [contradiction|]. do 2 zs. br_true.
    apply evt_done. eexists. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* gzdirect                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma gdr_null : forall (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                      s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_DIRECT) fc None m (seg_rom psegs)).
Proof.
  intros. unfold GZ_DIRECT. zs. br_true. zs. apply evt_done. reflexivity.
Qed.

(** Not a fresh read state: gzdirect returns direct == 1. *)
Lemma gdr_nolook : forall (have nxt jk how eof : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (head have nxt jk how eof) ->
  - 2 ^ 31 <= mode < 2 ^ 31 -> (mode = GZ_READ -> - 2 ^ 31 <= how < 2 ^ 31) -> - 2 ^ 31 <= have < 2 ^ 31 ->
  - 2 ^ 31 <= direct < 2 ^ 31 ->
  (mode <> GZ_READ \/ how <> LOOK \/ have <> 0) -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a1 a2, ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (if direct =? 1 then 1 else 0)) a1 a2
                                                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                         F (ret_pc ra) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_DIRECT) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH Hm Hh Hv Hd HN MI.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold GZ_READ, LOOK in HN.
  unfold GZ_DIRECT. zs. br_false. do 4 zs.
  destruct (Z.eq_dec mode 7247) as [Em|Em].
  - specialize (Hh ltac:(unfold GZ_READ; exact Em)).
    br_false. do 2 zs. destruct (Z.eq_dec how 0) as [Eh|Eh].
    + br_false. do 2 zs. br_true. do 4 zs. apply evt_done. do 2 eexists. rewrite (gdr_res direct Hd). reflexivity.
    + br_true. do 4 zs. apply evt_done. do 2 eexists. rewrite (gdr_res direct Hd). reflexivity.
  - br_true. do 4 zs. apply evt_done. do 2 eexists. rewrite (gdr_res direct Hd). reflexivity.
Qed.

(** [gdr_nolook] on the head in [GzRel.gz_head]'s form (any mode: a write handle's junk is not a word there). *)
Lemma gdr_nolook_gh : forall (have nxt how eof seek : Z) (pad0 : list byte)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                              reset skip seek err msg pad0 pad1) ->
  - 2 ^ 31 <= mode < 2 ^ 31 -> (mode = GZ_READ -> - 2 ^ 31 <= how < 2 ^ 31) -> - 2 ^ 31 <= have < 2 ^ 31 ->
  - 2 ^ 31 <= direct < 2 ^ 31 ->
  (mode <> GZ_READ \/ how <> LOOK \/ have <> 0) -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a1 a2, ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (if direct =? 1 then 1 else 0)) a1 a2
                                                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                         F (ret_pc ra) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_DIRECT) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH Hm Hh Hv Hd HN MI.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold GZ_READ, LOOK in HN.
  unfold GZ_DIRECT. zs. br_false. do 4 zs.
  destruct (Z.eq_dec mode 7247) as [Em|Em].
  - specialize (Hh ltac:(unfold GZ_READ; exact Em)).
    br_false. do 2 zs. destruct (Z.eq_dec how 0) as [Eh|Eh].
    + br_false. do 2 zs. br_true. do 4 zs. apply evt_done. do 2 eexists. rewrite (gdr_res direct Hd). reflexivity.
    + br_true. do 4 zs. apply evt_done. do 2 eexists. rewrite (gdr_res direct Hd). reflexivity.
  - br_true. do 4 zs. apply evt_done. do 2 eexists. rewrite (gdr_res direct Hd). reflexivity.
Qed.

(** A fresh read state (mode GZ_READ, how LOOK, x.have 0): the frame, then gz_look(state). *)
Lemma gdr_to_look : forall (nxt jk eof : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells psegs m A (head 0 nxt jk 0 eof) -> mode = GZ_READ ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR (wz PC_GDR_LOOK) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz A) s1 (wz A) a1 a2 a3 a4
                             a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_LOOK) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
               /\ stk psegs m' lo (bv_unsigned sp + -16)
               /\ rw_cells psegs m' A (head 0 nxt jk 0 eof)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_DIRECT) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH Em MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold GZ_READ in Em.
  unfold GZ_DIRECT, GZ_LOOK, PC_GDR_LOOK. carve_frame 16%nat STK.
  zs. br_false. do 4 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 5 zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_look returned with x.have still 0 (the empty file): 1.4's gz_skip_have stores the same x.have, x.next,
    x.pos and skip, then the frame pops and gzdirect returns direct == 1. *)
Lemma gdr_after_look0 : forall (nxt jk how eof : Z)
    (ra sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
  stk psegs m lo (bv_unsigned sp + -16) -> lo <= bv_unsigned sp - 16 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells psegs m A (head 0 nxt jk how eof) ->
  0 <= skip < 2 ^ 63 -> - 2 ^ 31 <= direct < 2 ^ 31 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (if direct =? 1 then 1 else 0)) a1 a2 a3 a4 a5 a6 a7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
               /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' A (head 0 nxt jk how eof))
    (MS (mkR (wz PC_GDR_LOOK) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz A) s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GDR_LOOK) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FRm STK LO1 SP63 GH Hsk Hd MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GDR_LOOK. do 7 zs. release_frame FRm STK (bv_unsigned sp). zs. br_false. zs. do 16 zs.
  apply evt_done. do 15 eexists. split; [rewrite (gdr_res direct Hd); reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  rewrite Z.sub_0_r in GH. unfold glk_hd; exact GH.
Qed.

End Fetch.
