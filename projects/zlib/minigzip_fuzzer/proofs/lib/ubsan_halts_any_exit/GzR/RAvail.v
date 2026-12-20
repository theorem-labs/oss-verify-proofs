(** * GzR.RAvail — gz_avail (zlib 1.4 gzread.c, gz_load inlined) on gzio_fuzzer's image: the machine
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)
    segments of the empty-file paths

    gz_avail at 0x1f0d8.  With [avail_in = 0] (always so on an empty file):
    - [gav_fatal]: a serious error recorded: return -1;
    - [gav_eof]: [eof] set: return 0;
    - [gav_to_read]: otherwise, 1.4: [again = 0] (the head's pad0 bytes [8,12), [GzP.GzHead14.pad0_ag]) and
      [errno = 0] (musl's cell at tp - 164, through __errno_location), then gz_load's first read(fd, in, size)
      (size < 2^30, so one chunk);
    - [gav_after_read0]: that read returned 0: [eof = 1], [next_in = in], [avail_in = 0], return 0.
    The state is the 136-byte head of [GzRel.gz_head] at [A] and the z_stream's public part at [A + 136].
    1.4 (       , 2026-11-07): the frame saves s4 too (no pad); err at 120, eof at 88, avail_in at 144, next_in at 136;
    the memmove is skipped when next_in is already [in]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_AVAIL : Z := (symaddr Symbols.Plain.s_gz_avail).
Definition PC_GAV_READ_RET : Z := (symaddr (Symbols.Plain.s_gz_avail + 0xe0)%Z).
Definition GI_READ : Z := (symaddr Symbols.Plain.s_read).

Section Avail.
Variables (A lo : Z).
Variables (have nxt pos mode fd path size want inp outp direct how start past level strategy reset skip seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti no ao to : Z) (zp1 zp2 : list byte).

Local Notation head eof err := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level
                                       strategy reset skip seek err msg pad0 pad1).
(** 1.4: the head once gz_load has cleared [again]. *)
Local Notation head0 eof err := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level
                                        strategy reset skip seek err msg (pad0_ag 0 pad0) pad1).
Local Notation zpub := (zs_head ni 0 ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.

(** The return of gz_avail with the head [hd] and result [r]: callee-saved registers back. *)
Definition gav_ret (hd : list cell) (r : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' A hd.

Lemma gav_eof : forall (eof err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head eof err) ->
  (err = Z_OK \/ err = Z_BUF_ERROR) -> eof <> 0 -> - 2^31 <= eof < 2^31 ->
  mem_inv psegs m ->
  evt psegs (gav_ret (head eof err) 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HE HEOF HEOFr MI.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in HE.
  unfold GZ_AVAIL. carve_frame 48%nat STK.
  destruct HE as [HE|HE]; subst err.
  - do 10 zs. br_true. do 2 zs. br_false. do 2 zs.
    do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold gav_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold gz_head. exact GH.
  - do 10 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs.
    do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold gav_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold gz_head. exact GH.
Qed.

Lemma gav_fatal : forall (eof err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head eof err) ->
  err <> Z_OK -> err <> Z_BUF_ERROR -> - 2^31 <= err < 2^31 ->
  mem_inv psegs m ->
  evt psegs (gav_ret (head eof err) (-1) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HE1 HE2 HEr MI.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in HE1, HE2.
  unfold GZ_AVAIL. carve_frame 48%nat STK.
  do 10 zs. br_false. do 2 zs. br_true. do 2 zs.
  do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold gav_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold gz_head. exact GH.
Qed.

(** At read's entry: a0 = fd, a1 = in, a2 = size, ra = the return into gz_avail; gz_avail's frame holds the
    callee-saved registers; s1 = errno's cell, s2 = 0 (bytes read), s3 = in, s4 = size.  1.4: [again] and errno
    are 0. *)
Definition gav_at_read (err : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz PC_GAV_READ_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) (wz (bv_unsigned tp + -164))
                  (wz fd) (wz inp) (wz size) a3 a4 a5 a6 a7 (wz 0) (wz inp) (wz size) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GI_READ) fc None m' (seg_rom psegs)
    /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegs m' lo (bv_unsigned sp + -48)
    /\ rw_cells psegs m' A (head0 0 err) /\ rw_cells psegs m' (A + 136) zpub
    /\ rw_cells psegs m' (bv_unsigned tp + -164) [C4 (wz 0)]
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (A, A + 136); (bv_unsigned tp + -164, bv_unsigned tp + -160)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma gav_to_read : forall (err : Z) (ev : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head 0 err) -> rw_cells psegs m (A + 136) zpub ->
  (err = Z_OK \/ err = Z_BUF_ERROR) -> 0 < size < 2^30 -> 0 <= fd < 2^31 -> 0 <= inp < 2^63 ->
  (* 1.4: errno's cell, apart from the stack and the state block *)
  rw_cells psegs m (bv_unsigned tp + -164) [C4 ev] -> 164 <= bv_unsigned tp -> bv_unsigned tp + -160 <= lo ->
  (bv_unsigned tp + -160 <= A \/ A + GZ_STATE_SIZE <= bv_unsigned tp + -164) ->
  mem_inv psegs m ->
  evt psegs (gav_at_read err ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH ZP HE HS HFD HIN ER TP1 TP2 TP3 MI.
  assert (L12 : (12 <= length pad0)%nat) by (eapply gz_head_pad0_len; exact GH).
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (A, A + 136); (bv_unsigned tp + -164, bv_unsigned tp + -160)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, TP3. unfold Z_OK, Z_BUF_ERROR in HE.
  unfold GZ_AVAIL. carve_frame 48%nat STK.
  destruct HE as [HE|HE]; subst err.
  - do 10 zs. br_true. do 2 zs. br_true. do 2 zs. br_true.
    do 6 zs. zs. zs. do 3 zs. zs. zs. zs. do 3 zs. br_true.
    do 5 zs. rewrite !Z.sub_0_r.
    apply evt_done. unfold gav_at_read. do 13 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [apply head_again_set; [exact L12| exact GH]|].
    split; [unfold zs_head; exact ZP|]. split; [eassumption|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - do 10 zs. br_false. do 2 zs. br_false. do 2 zs. br_true. do 2 zs. br_true.
    do 6 zs. zs. zs. do 3 zs. zs. zs. zs. do 3 zs. br_true.
    do 5 zs. rewrite !Z.sub_0_r.
    apply evt_done. unfold gav_at_read. do 13 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [apply head_again_set; [exact L12| exact GH]|].
    split; [unfold zs_head; exact ZP|]. split; [eassumption|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** read returned 0: eof is set, next_in = in, avail_in stays 0; gz_avail returns 0. *)
Lemma gav_after_read0 : forall (err : Z) (s1 s1c : word)
    (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (head0 0 err) -> rw_cells psegs m (A + 136) zpub ->
  0 <= inp < 2^63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(A, A + 184)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
               /\ stk psegs m' lo (bv_unsigned sp)
               /\ rw_cells psegs m' A (head0 1 err) /\ rw_cells psegs m' (A + 136) (zs_head inp 0 ti no ao to zp1 zp2))
    (MS (mkR (wz PC_GAV_READ_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) s1c (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz 0) (wz inp) (wz size) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_READ_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HIN MI.
  pose proof (munch_refl [(A, A + 184)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GAV_READ_RET. do 2 zs. br_true. zs. br_false.
  do 8 zs.
  do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [unfold gz_head; exact GH| unfold zs_head; exact ZP].
Qed.

End Avail.
