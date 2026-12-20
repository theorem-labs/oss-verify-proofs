(** * MgU.GzR.RFetch — gz_fetch (zlib 1.4 gzread.c l.255-289) on minigzip_fuzzer's UBSan image MU: the machine
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    segments of its LOOK and GZIP paths (      , 2026-11-12: after the plain 1.4 GzR/RFetch (       , 2026-11-07), on
    MU's code; the 1.3.1 text here held two constants only)

    gz_fetch at 0x21028, frame 32 (8 free bytes, s1, s0, ra; s0 = state, s1 = 2 = GZIP; the result is in a1 where
    the plain image keeps it in s1). UBSan checks the state 8-aligned at entry ([HAal]).
    - [gft_entry_m1]: err neither Z_OK nor Z_BUF_ERROR and again = 0: -1 at once;
    - [gft_entry_go]: else the loop head [PC_GFT_HEAD] (s1 := 2 on the way);
    - at the head: [gft_head_look] (how = LOOK: gz_look), [gft_head_gzip] (how = GZIP: next_out = out,
      avail_out = size << 1, then gz_decomp);
    - after gz_look ([PC_GFT_LOOK]): [gft_look_m1] (-1: to [PC_GFT_RET], a1 = -1), [gft_look_look] (how still
      LOOK: to [PC_GFT_RET0]), [gft_look_go] (else the loop test);
    - after gz_decomp ([PC_GFT_DECOMP]): [gft_dc_m1] (-1: to [PC_GFT_RET], a1 = -1), [gft_dc_go] (else the loop
      test);
    - the loop test [PC_GFT_TEST]: [gft_test_ret_have] (x.have <> 0: to [PC_GFT_RET0]), [gft_test_ret_eof] (eof
      with avail_in = 0: to [PC_GFT_RET], a1 = 0), [gft_test_loop] (else the head);
    - the two returns: [gft_ret] (at [PC_GFT_RET]: a0 = a1) and [gft_ret0] (at [PC_GFT_RET0]: a0 = 0).
    The COPY arm (gz_load out of line) is MgU.GzR.RFetchG's; the default arm (an unknown how) is not walked.
    The state is [RLook.glk_hd]'s 136-byte head at [A] (junk and again as words). gzdirect is not linked in
    minigzip. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoad RAvail RLook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_FETCH : Z := (symaddr Symbols.Ubsan.s_gz_fetch).
Definition PC_GFT_HEAD : Z := (symaddr (Symbols.Ubsan.s_gz_fetch + 0x38)%Z).     (* the loop head: switch (state->how) *)
Definition PC_GFT_DECOMP : Z := (symaddr (Symbols.Ubsan.s_gz_fetch + 0x60)%Z).   (* return from gz_decomp in gz_fetch *)
Definition PC_GFT_LOOK : Z := (symaddr (Symbols.Ubsan.s_gz_fetch + 0x74)%Z).     (* return from gz_look in gz_fetch *)
Definition PC_GFT_TEST : Z := (symaddr (Symbols.Ubsan.s_gz_fetch + 0x84)%Z).     (* while (state->x.have == 0 && (!state->eof || strm->avail_in)) *)
Definition PC_GFT_RET0 : Z := (symaddr (Symbols.Ubsan.s_gz_fetch + 0xa4)%Z).     (* return 0 *)
Definition PC_GFT_RET : Z := (symaddr (Symbols.Ubsan.s_gz_fetch + 0x104)%Z).      (* return a1 *)
Definition GFT_DECOMP : Z := (symaddr Symbols.Ubsan.s_gz_decomp).      (* gz_decomp *)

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
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2 ^ 63.
Hypothesis HAal : A mod 8 = 0.

(** gz_fetch's frame: the callee-saved registers it pushed (the low 8 bytes unused). *)
Local Notation frm j s1 s0 ra := [CB 8 j; C8 s1; C8 s0; C8 ra].

(** The register file in the loop: s0 = state, s1 = 2. *)
Local Notation RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 :=
  (mkR ra' sp gp tp t0 t1 t2 (wz A) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).

(** A serious error and no stall: -1 at once. *)
Lemma gft_entry_m1 : forall (have nxt jk how eof : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells usegs m A (head have nxt jk how eof) ->
  err <> -5 -> err <> 0 -> ag = 0 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
               /\ stk usegs m' lo (bv_unsigned sp) /\ rw_cells usegs m' A (head have nxt jk how eof))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_FETCH) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH Hm5 Hm0 Hag Herr MI. subst ag.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_FETCH. carve_frame 32%nat STK.
  do 7 zs. rewrite ?HAl7. br_false. do 3 zs. br_false. zs. br_false. do 2 zs. br_true.
  do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

(** Z_OK, Z_BUF_ERROR or a stall: the frame pushed, s1 = 2, to the loop head. *)
Lemma gft_entry_go : forall (have nxt jk how eof : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells usegs m A (head have nxt jk how eof) ->
  (err = -5 \/ err = 0 \/ ag <> 0) -> - 2 ^ 31 <= err < 2 ^ 31 -> - 2 ^ 31 <= ag < 2 ^ 31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists a0 a1 m' j,
               ms' = MS (RF ra (wz (bv_unsigned sp + -32)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                            s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -32) (frm j s1 s0 ra)
               /\ stk usegs m' lo (bv_unsigned sp + -32)
               /\ rw_cells usegs m' A (head have nxt jk how eof)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_FETCH) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH Hgo Herr Hag MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_FETCH, PC_GFT_HEAD. carve_frame 32%nat STK.
  do 7 zs. rewrite ?HAl7. br_false. do 3 zs.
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
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk 0 eof) -> mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                     s10 s11 t3 t4 t5 t6) F (wz GZ_LOOK) fc None m (seg_rom usegs))
    (MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc
        None m (seg_rom usegs)).
Proof.
  intros until m. intros GH MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_HEAD, PC_GFT_LOOK, GZ_LOOK.
  do 2 zs. br_true. do 2 zs.
  apply evt_done. reflexivity.
Qed.

(** The head at GZIP: next_out = out, avail_out = size << 1, gz_decomp(state). *)
Lemma gft_head_gzip : forall (have nxt jk eof ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk 2 eof) -> rw_cells usegs m (A + 136) (zpub ni ain no ao) ->
  0 <= size < 2 ^ 30 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a1 m',
               ms' = MS (RF (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                            t3 t4 t5 t6) F (wz GFT_DECOMP) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (head have nxt jk 2 eof)
               /\ rw_cells usegs m' (A + 136) (zpub ni ain outp (size * 2))
               /\ munch [(A + 136, A + 184)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc
        None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP Hsz MI.
  pose proof (munch_refl [(A + 136, A + 184)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_HEAD, PC_GFT_DECOMP, GFT_DECOMP.
  do 2 zs. br_false. zs. br_false. do 7 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|].
  split; [unfold zs_head; rewrite Z.shiftl_mul_pow2 in ZP by lia; exact ZP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_fetch's return from inside its frame with a1 = [r]: a0 = a1. *)
Lemma gft_ret : forall (r have nxt jk how eof : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) (frm j s1 s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells usegs m A (head have nxt jk how eof) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
               /\ stk usegs m' lo (bv_unsigned sp) /\ rw_cells usegs m' A (head have nxt jk how eof))
    (MS (RF ra' (wz (bv_unsigned sp + -32)) t0 t1 t2 a0 (wz r) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
            t6) F (wz PC_GFT_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FRm STK LO1 SP63 GH MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_RET.
  do 5 zs. release_frame FRm STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

(** gz_fetch's return of 0 from inside its frame. *)
Lemma gft_ret0 : forall (have nxt jk how eof : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) (frm j s1 s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells usegs m A (head have nxt jk how eof) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
               /\ stk usegs m' lo (bv_unsigned sp) /\ rw_cells usegs m' A (head have nxt jk how eof))
    (MS (RF ra' (wz (bv_unsigned sp + -32)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
            t6) F (wz PC_GFT_RET0) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FRm STK LO1 SP63 GH MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_RET0.
  do 5 zs. release_frame FRm STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

(** gz_look returned -1: to the return, a1 = -1. *)
Lemma gft_look_m1 : forall (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                     s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_RET) fc None m (seg_rom usegs))
    (MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (wz PC_GFT_LOOK) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros MI. unfold PC_GFT_LOOK, PC_GFT_RET.
  do 2 zs. br_true.
  apply evt_done. reflexivity.
Qed.

(** gz_look returned 0 with how still LOOK: to the return of 0. *)
Lemma gft_look_look : forall (have nxt jk eof : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk 0 eof) -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0 a1', ms' = MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                                    s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_RET0) fc None m
                                             (seg_rom usegs))
    (MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (wz PC_GFT_LOOK) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_LOOK, PC_GFT_RET0.
  do 2 zs. br_false. do 2 zs. br_true.
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** gz_look returned 0 with how GZIP (or COPY): to the loop test. *)
Lemma gft_look_go : forall (have nxt jk how eof : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) -> how <> 0 -> - 2 ^ 31 <= how < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0 a1', ms' = MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                                                    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc None m
                                             (seg_rom usegs))
    (MS (RF (wz PC_GFT_LOOK) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (wz PC_GFT_LOOK) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH Hh Hhr MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_LOOK, PC_GFT_TEST.
  do 2 zs. br_false. do 2 zs. br_false.
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** gz_decomp returned -1: to the return, a1 = -1. *)
Lemma gft_dc_m1 : forall (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (RF (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                     s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_RET) fc None m (seg_rom usegs))
    (MS (RF (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFT_DECOMP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros MI. unfold PC_GFT_DECOMP, PC_GFT_RET.
  do 2 zs. br_false. zs.
  apply evt_done. reflexivity.
Qed.

(** gz_decomp returned 0: to the loop test. *)
Lemma gft_dc_go : forall (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (RF (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                     s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc None m (seg_rom usegs))
    (MS (RF (wz PC_GFT_DECOMP) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFT_DECOMP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros MI. unfold PC_GFT_DECOMP, PC_GFT_TEST.
  do 2 zs. br_true.
  apply evt_done. reflexivity.
Qed.

(** The loop test, done with output: x.have <> 0: to the return of 0. *)
Lemma gft_test_ret_have : forall (have nxt jk how eof : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) ->
  have <> 0 -> - 2 ^ 31 <= have < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0, ms' = MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                                s11 t3 t4 t5 t6) F (wz PC_GFT_RET0) fc None m (seg_rom usegs))
    (MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc
        None m (seg_rom usegs)).
Proof.
  intros until m. intros GH Hc Hhv MI.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_TEST, PC_GFT_RET0.
  do 2 zs. br_true.
  apply evt_done. eexists. reflexivity.
Qed.

(** The loop test, done at the end of input: x.have = 0, eof and avail_in = 0: to the return, a1 = 0. *)
Lemma gft_test_ret_eof : forall (nxt jk how eof ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head 0 nxt jk how eof) -> rw_cells usegs m (A + 136) (zpub ni ain no ao) ->
  eof <> 0 -> ain = 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0, ms' = MS (RF ra' sp t0 t1 t2 a0 (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                                s11 t3 t4 t5 t6) F (wz PC_GFT_RET) fc None m (seg_rom usegs))
    (MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc
        None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP He Ha Hef MI. subst ain.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_TEST, PC_GFT_RET.
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs.
  apply evt_done. eexists. reflexivity.
Qed.

(** The loop test, again: x.have = 0 and (no eof or input left): to the head. *)
Lemma gft_test_loop : forall (nxt jk how eof ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head 0 nxt jk how eof) -> rw_cells usegs m (A + 136) (zpub ni ain no ao) ->
  (eof = 0 \/ ain <> 0) -> - 2 ^ 31 <= eof < 2 ^ 31 -> 0 <= ain < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0, ms' = MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                                s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc None m (seg_rom usegs))
    (MS (RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc
        None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP Hc Hef Hai MI.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFT_TEST, PC_GFT_HEAD.
  do 2 zs. br_false. do 2 zs. destruct (Z.eq_dec eof 0) as [E0|E0].
  - br_true. apply evt_done. eexists. reflexivity.
  - br_false. destruct Hc as [Hc|Hc]; [contradiction|]. do 2 zs. br_true.
    apply evt_done. eexists. reflexivity.
Qed.

End Fetch.
