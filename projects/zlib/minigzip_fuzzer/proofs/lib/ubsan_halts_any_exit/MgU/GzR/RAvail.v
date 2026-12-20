(** * MgU.GzR.RAvail — gz_avail (zlib 1.3.1 gzread.c) on minigzip_fuzzer's UBSan image MU (0x20fb4): the machine
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
      segments of its own code (       , H-ubsan U5 (a), 2026-11-04), from the plain GzR/RAvail (gz_load inlined there).

    Under UBSan gz_avail has a 32-byte frame (ra at 24, s0 at 16, [got] at 12) and calls gz_load out of line
    (MgU.GzR.RLoad) with [have = sp + 12]; its own checks: the state 8-aligned at entry, and in the copy of pending input
    and at [in + avail_in] the pointer sums neither wrap nor turn null.
    - [gav_eof] / [gav_fatal]: [eof] set / a serious error recorded: return 0 / -1;
    - [gav_tail]: gz_load returned 0: avail_in += got, next_in = in, return 0;
    - [gav_tail_m1]: gz_load returned -1: return -1, nothing stored.
    The paths through gz_load ([GzR.RAvailG]) put both frames on the stack: gz_load's 64 bytes at [sp - 96] ([frl])
    and gz_avail's at [sp - 32] ([fra], [got] in it).  The plain file's empty-file walk to read ([gav_to_read],
    [gav_after_read0]) is not carried: only the plain [GzR.PAvail.gz_avail_ok] used it, and no MU consumer does
    (MgU.GzR.PAvailG's general walk covers the empty file). The state is the 136-byte head of [GzRel.gz_head] at [A]
    and the z_stream's public part at [A + 136].
    zlib 1.4 (      , 2026-11-12): the same code shape at 1.4's offsets (err 120, eof 88, the stream at 136);
    gz_load's frame is 64 bytes now, so the two frames reach [sp - 96] (1.3.1: 80). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_AVAIL : Z := (symaddr Symbols.Ubsan.s_gz_avail).
Definition PC_GAV_LOAD_RET : Z := (symaddr (Symbols.Ubsan.s_gz_avail + 0xd8)%Z).   (* gz_avail after gz_load returned *)
Definition PC_GAV_READ_RET : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0x98)%Z).   (* gz_load after read returned: RLoad.PC_GZL_READ_RET *)
Definition PC_GAV_LOOP : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0x64)%Z).       (* gz_load's loop head: RLoad.PC_GZL_LOOP *)
Definition GI_READ : Z := (symaddr Symbols.Ubsan.s_read).

Lemma gav_read_ret_eq : PC_GAV_READ_RET = PC_GZL_READ_RET.
Proof. reflexivity. Qed.
Lemma gav_loop_eq : PC_GAV_LOOP = PC_GZL_LOOP.
Proof. reflexivity. Qed.

(** Cells side by side (PDecompG's [pfd_rw_cells_app]). *)
Lemma gav_rw_cells_app : forall m A B cs1 cs2,
  rw_cells usegs m A cs1 -> rw_cells usegs m B cs2 -> B = A + Z.of_nat (cells_size cs1) ->
  rw_cells usegs m A (cs1 ++ cs2).
Proof.
  intros m A B cs1 cs2 [[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)] ->.
  pose proof (cells_bytes_length cs1 W1) as L1.
  unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split; [split; [split; assumption|] |].
  - split; [exact B1|]. rewrite L1. exact B2.
  - split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

Lemma gav_rw_cells_app_rs : forall m A l1 l2,
  rw_cells usegs m A (l1 ++ l2) -> rw_cells usegs m A l1 /\ rw_cells usegs m (A + Z.of_nat (cells_size l1)) l2.
Proof.
  intros m A l1 l2. unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  intros (([W1 W2] & BY) & (HA & HN & HW)).
  rewrite bytes_at_app in BY. destruct BY as [B1 B2]. rewrite (cells_bytes_length l1 W1) in B2.
  split; (split; [split; assumption|]).
  - split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. replace (A + Z.of_nat (cells_size l1) + i)
      with (A + (Z.of_nat (cells_size l1) + i)) by lia. apply HW. lia.
Qed.

(** gz_avail's frame at [sp - 32]: 12 free bytes, [got], s0, ra. Split around the [got] cell and back. *)
Lemma gav_fra_split : forall m F j g s0 ra,
  rw_cells usegs m F [CB 12 j; C4 g; C8 s0; C8 ra] ->
  rw_cells usegs m F [CB 12 j] /\ rw_cells usegs m (F + 12) [C4 g] /\ rw_cells usegs m (F + 16) [C8 s0; C8 ra].
Proof.
  intros m F j g s0 ra H.
  change [CB 12 j; C4 g; C8 s0; C8 ra] with ([CB 12 j] ++ [C4 g] ++ [C8 s0; C8 ra]) in H.
  apply gav_rw_cells_app_rs in H as [H1 H]. apply gav_rw_cells_app_rs in H as [H2 H3].
  change (Z.of_nat (cells_size [CB 12 j])) with 12 in H2, H3. change (Z.of_nat (cells_size [C4 g])) with 4 in H3.
  replace (F + 12 + 4) with (F + 16) in H3 by lia. split; [exact H1|]. split; [exact H2| exact H3].
Qed.

Lemma gav_fra_merge : forall m F j g s0 ra,
  rw_cells usegs m F [CB 12 j] -> rw_cells usegs m (F + 12) [C4 g] -> rw_cells usegs m (F + 16) [C8 s0; C8 ra] ->
  rw_cells usegs m F [CB 12 j; C4 g; C8 s0; C8 ra].
Proof.
  intros m F j g s0 ra H1 H2 H3.
  change [CB 12 j; C4 g; C8 s0; C8 ra] with ([CB 12 j] ++ [C4 g] ++ [C8 s0; C8 ra]).
  apply (gav_rw_cells_app m F (F + 12)); [exact H1| | cbn; lia].
  apply (gav_rw_cells_app m (F + 12) (F + 16)); [exact H2| exact H3| cbn; lia].
Qed.

Section Avail.
Variables (A lo : Z).
Variables (have nxt pos mode fd path size want inp outp direct how start past level strategy reset skip seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti no ao to : Z) (zp1 zp2 : list byte).

Local Notation head eof err := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level
                                       strategy reset skip seek err msg pad0 pad1).
Local Notation zpub ni ain := (zs_head ni ain ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis HAal : A mod 8 = 0.

(** gz_avail's frame (at [sp - 32]) and gz_load's (at [sp - 96], gz_load's caller registers: s0 = state). *)
Local Notation fra j got s0 ra := [CB 12 j; C4 (wz got); C8 s0; C8 ra].

(** The return of gz_avail with the head [hd] and result [r]: callee-saved registers back. *)
Definition gav_ret (hd : list cell) (r : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' A hd.

Lemma gav_eof : forall (eof err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head eof err) ->
  (err = Z_OK \/ err = Z_BUF_ERROR) -> eof <> 0 -> - 2^31 <= eof < 2^31 ->
  mem_inv usegs m ->
  evt usegs (gav_ret (head eof err) 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HE HEOF HEOFr MI.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in HE.
  unfold GZ_AVAIL. carve_frame 32%nat STK.
  destruct HE as [HE|HE]; subst err.
  - do 5 zs. rewrite ?HAl7. br_false. do 2 zs. br_true. do 2 zs. br_false.
    do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold gav_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold gz_head. exact GH.
  - do 5 zs. rewrite ?HAl7. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false.
    do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold gav_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold gz_head. exact GH.
Qed.

Lemma gav_fatal : forall (eof err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head eof err) ->
  err <> Z_OK -> err <> Z_BUF_ERROR -> - 2^31 <= err < 2^31 ->
  mem_inv usegs m ->
  evt usegs (gav_ret (head eof err) (-1) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HE1 HE2 HEr MI.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in HE1, HE2.
  unfold GZ_AVAIL. carve_frame 32%nat STK.
  do 5 zs. rewrite ?HAl7. br_false. do 2 zs. br_false. do 2 zs. br_true.
  do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold gav_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold gz_head. exact GH.
Qed.

(** gz_load returned 0 (s0 = state again): avail_in = n + got, next_in = in, return 0; the frame popped. *)
Lemma gav_tail : forall (eof err n got : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) (fra j got s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head eof err) -> rw_cells usegs m (A + 136) (zpub ni n) ->
  0 <= n -> 0 <= got -> n + got < 2 ^ 31 -> 0 <= inp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(A, A + 184)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
               /\ stk usegs m' lo (bv_unsigned sp)
               /\ rw_cells usegs m' A (head eof err) /\ rw_cells usegs m' (A + 136) (zpub inp (n + got)))
    (MS (mkR (wz PC_GAV_LOAD_RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_LOAD_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HN HG HNG HIN MI.
  pose proof (munch_refl [(A, A + 184)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo. unfold PC_GAV_LOAD_RET.
  do 3 zs. br_false.
  do 7 zs.
  do 3 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [unfold gz_head; exact GH| unfold zs_head; exact ZP].
Qed.

(** gz_load returned -1: gz_avail returns -1, the frame popped, nothing stored. *)
Lemma gav_tail_m1 : forall (j : list byte) (got : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) (fra j got s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (ret_pc ra) fc None m (seg_rom usegs)
               /\ stk usegs m lo (bv_unsigned sp))
    (MS (mkR (wz PC_GAV_LOAD_RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_LOAD_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 MI. unfold PC_GAV_LOAD_RET.
  do 3 zs. br_true.
  do 3 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 14 eexists. split; [reflexivity| exact STK].
Qed.

End Avail.
