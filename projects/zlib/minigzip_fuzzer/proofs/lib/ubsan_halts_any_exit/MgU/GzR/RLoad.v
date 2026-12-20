(** * MgU.GzR.RLoad — gz_load (zlib 1.4 gzread.c) on minigzip_fuzzer's UBSan image MU (0x21240): the machine
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
      segments (       , H-ubsan U5 (a), 2026-11-04, for 1.3.1; RE-WALKED for zlib 1.4 by       , 2026-11-12). The
      plain build inlines gz_load into gz_avail / gz_fetch / gz_read; under UBSan it is out of line, and these
      segments are shared by its callers.

    1.4's gz_load(state, buf, len, have) has a 64-byte frame (8 free bytes, s5 .. s0, ra). s0 = state, s1 = have,
    s2 = the errno cell, s3 = len, s4 = buf, s5 = (buf <> 0); [*have] lives in memory (the caller's cell [H]) and in
    a0 at the loop head.  1.4 first clears [again] (the head's word at 76) and errno (through
    __errno_location, called at entry now).  Its UBSan checks trap to `unimp` at 0x21368: [state] 8-aligned at
    entry; the errno cell nonnull and 4-aligned, [have] 4-aligned, after __errno_location; [buf + *have] neither
    wraps nor is null at the loop head.
    - [gzl_entry]: the frame pushed, [again] := 0, to __errno_location;
    - [gzl_errno0]: __errno_location returned the cell [P]: errno := 0, [*have] := 0, to the loop head 0x212a4 with
      a0 = 0;
    - [gzl_loop_read]: the loop head to read(fd, buf + got, min(len - got, 2^30));
    - [gzl_more]: read returned [r > 0] with [got + r < len]: [*have = got + r], the loop head again;
    - [gzl_full]: read returned [r > 0] with [got + r >= len]: [*have = got + r], return 0;
    - [gzl_eof]: read returned 0: [eof = 1], return 0 ([*have] as it was);
    - [gzl_err], [gzl_err_strerr], [gzl_err_ret]: read returned -1 with errno [e] in its cell, [e] not EAGAIN:
      strerror(e), gz_error(state, Z_ERRNO, text), return -1.
    NOT walked: the EAGAIN arm (errno 11: [again] := 1, return 0 if bytes came, else the error). The model's read
    never answers EAGAIN (Spec's read: the callers' proofs show that arm dead), as on the plain image.
    The state is the 136-byte head of [GzRel.gz_head] at [A]; [again] is bytes 8 .. 11 of its pad0
    ([GzP.GzHead14.pad0_ag]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzHead14.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_LOAD : Z := (symaddr Symbols.Ubsan.s_gz_load).
Definition PC_GZL_LOOP : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0x64)%Z).
Definition PC_GZL_READ_RET : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0x98)%Z).
Definition PC_GZL_ERRNO_RET : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0x40)%Z).
Definition PC_GZL_STRERR_RET : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0xf0)%Z).
Definition PC_GZL_GZERR_RET : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0x100)%Z).
Definition GZL_READ : Z := (symaddr Symbols.Ubsan.s_read).
Definition GZL_ERRNO : Z := (symaddr Symbols.Ubsan.s____errno_location).
Definition GZL_STRERROR : Z := (symaddr Symbols.Ubsan.s_strerror).
Definition GZL_GZERROR : Z := (symaddr Symbols.Ubsan.s_gz_error).

(** A positive read result is positive as a signed word. *)
Lemma gzl_lts0_pos : forall r, 0 < r < 2 ^ 63 -> bv_lts (Z_to_bv 64 0) (Z_to_bv 64 r) = true.
Proof.
  intros r H. rewrite bv_lts_zero_l, Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
  rewrite Z.mod_small by lia. apply andb_true_intro. split; apply Z.ltb_lt; lia.
Qed.
Lemma gzl_lts_0_m1 : bv_lts (Z_to_bv 64 0) (Z_to_bv 64 (-1)) = false.
Proof. vm_compute. reflexivity. Qed.
Lemma gzl_lts_m1_0 : bv_lts (Z_to_bv 64 (-1)) (Z_to_bv 64 0) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma gzl_land7 : forall x, x mod 8 = 0 -> Z.land x 7 = 0.
Proof. intros x H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H. Qed.
Lemma gzl_land3 : forall x, x mod 4 = 0 -> Z.land x 3 = 0.
Proof. intros x H. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (2 ^ 2) with 4. exact H. Qed.

(** __errno_location (0x25d74, three instructions; musl: the thread's errno cell is at tp - 164): a0 = the cell,
    nothing stored, back to the caller (      , 2026-11-12: the P level steps the call with this, in place of the
    1.3.1 walks' [errno_spec4] contract; 1.4's gz_load calls it at entry, before any read). *)
Lemma gzl_errno_loc : forall
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned tp + -164)) a1 a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                  F (ret_pc ra) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZL_ERRNO) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros MI. unfold GZL_ERRNO.
  do 3 zs. apply evt_done. reflexivity.
Qed.

Section Load.
Variables (A lo : Z).
Variables (have nxt pos mode fd path size want inp outp direct how start past level strategy reset skip seek msg : Z).
Variables (pad1 : list byte).

(** The head with [p0] as its padding bytes (1.4's [again] is bytes 8 .. 11 of it: [pad0_ag]). *)
Local Notation hdp p0 eof err := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past
                                         level strategy reset skip seek err msg p0 pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis HAal : A mod 8 = 0.

(** gz_load's frame (64 bytes): 8 free bytes, then the caller's callee-saved registers and return address. *)
Local Notation frl j s5 s4 s3 s2 s1 s0 ra := [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** Entry: the frame pushed, s0 = state, s1 = have, s3 = len, s4 = buf, [again] := 0, to __errno_location. *)
Lemma gzl_entry : forall (p0 : list byte) (eof err B L H : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hdp p0 eof err) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists a0' m' j,
               ms' = MS (mkR (wz PC_GZL_ERRNO_RET) (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz A) (wz H) a0'
                             (wz B) (wz L) (wz H) a4 a5 a6 a7 s2 (wz L) (wz B) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZL_ERRNO) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -64) (frl j s5 s4 s3 s2 s1 s0 ra)
               /\ stk usegs m' lo (bv_unsigned sp + -64)
               /\ rw_cells usegs m' A (hdp (pad0_ag 0 p0) eof err)
               /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (A, A + 136)] m m' /\ wmono usegs m m'
               /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz B) (wz L) (wz H) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZ_LOAD) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH MI.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (A, A + 136)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  assert (L12 : (12 <= length p0)%nat) by (eapply gz_head_pad0_len; exact GH).
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_LOAD, GZL_ERRNO, PC_GZL_ERRNO_RET.
  carve_frame 64%nat STK.
  do 11 zs. rewrite ?HAl7. br_false.
  do 5 zs.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [apply head_again_set; [exact L12| exact GH]|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** __errno_location returned the cell [P] (nonnull, 4-aligned; [have] 4-aligned): s2 = the cell, errno := 0,
    [*have] := 0, s5 = 1, to the loop head with a0 = 0. *)
Lemma gzl_errno0 : forall (B L H P : Z) (hv ev : word)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m H [C4 hv] -> H mod 4 = 0 -> 0 < H -> H + 4 < 2 ^ 63 ->
  rw_cells usegs m P [C4 ev] -> P mod 4 = 0 -> 0 < P -> P + 4 < 2 ^ 63 ->
  (P + 4 <= H \/ H + 4 <= P) ->
  0 < B -> 0 <= L < 2 ^ 31 -> B + L < 2 ^ 63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz A) (wz H) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz P) (wz L) (wz B)
                             (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GZL_LOOP) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' H [C4 (wz 0)] /\ rw_cells usegs m' P [C4 (wz 0)]
               /\ munch [(H, H + 4); (P, P + 4)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 (wz A) (wz H) (wz P) a1 a2 a3 a4 a5 a6 a7 s2 (wz L) (wz B) s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz PC_GZL_ERRNO_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HC HH4 HH0 HH63 PC HP4 HP0 HP63 HPH HB HL HBL MI.
  pose proof (munch_refl [(H, H + 4); (P, P + 4)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land3 H HH4) as HHl3. pose proof (gzl_land3 P HP4) as HPl3.
  unfold PC_GZL_ERRNO_RET, PC_GZL_LOOP.
  zs. br_false.
  do 3 zs. rewrite ?HPl3. br_false.
  do 3 zs. rewrite ?HHl3. br_false.
  do 2 zs. replace (0 <? B) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** The loop head to read(fd, buf + got, min(len - got, 2^30)); nothing stored. *)
Lemma gzl_loop_read : forall (p0 : list byte) (eof err B L got : Z) (H : Z) (P : word)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (hdp p0 eof err) ->
  0 <= got <= L -> L < 2 ^ 31 -> 0 < B -> B + L < 2 ^ 63 -> 0 <= fd < 2 ^ 31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               ms' = MS (mkR (wz PC_GZL_READ_RET) sp gp tp t0' t1' t2' (wz A) (wz H) (wz fd) (wz (B + got))
                             (wz (Z.min (L - got) 0x40000000)) a3' a4' a5' a6' a7' P (wz L) (wz B) (wz 1)
                             s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz GZL_READ) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 (wz A) (wz H) (wz got) a1 a2 a3 a4 a5 a6 a7 P (wz L) (wz B) (wz 1)
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZL_LOOP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH HG HL HB HBL HFD MI.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold PC_GZL_LOOP, GZL_READ.
  do 4 zs. rewrite ?(Z.mod_small got 4294967296) by lia. br_false.
  do 3 zs. replace (got + B <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z Z.lxor]. br_false.
  do 3 zs.
  destruct (Z_lt_dec (L - got) 0x40000000) as [LT|GE].
  - br_true. do 2 zs. rewrite Z.min_l by lia. replace (got + B) with (B + got) by lia.
    apply evt_done. do 12 eexists. reflexivity.
  - br_false. do 3 zs. rewrite Z.min_r by lia. replace (got + B) with (B + got) by lia.
    apply evt_done. do 12 eexists. reflexivity.
Qed.

(** read returned [r > 0] with [got + r < len]: [*have = got + r], the loop head again with a0 = got + r. *)
Lemma gzl_more : forall (B L got r H : Z) (P : word)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m H [C4 (wz got)] ->
  0 <= got -> 0 < r -> got + r < L -> L < 2 ^ 31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
               ms' = MS (mkR (wz PC_GZL_READ_RET) sp gp tp t0' t1' t2' (wz A) (wz H) (wz (got + r)) a1' a2' a3' a4'
                             a5' a6' a7' P (wz L) (wz B) (wz 1) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz PC_GZL_LOOP) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' H [C4 (wz (got + r))]
               /\ munch [(H, H + 4)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR (wz PC_GZL_READ_RET) sp gp tp t0 t1 t2 (wz A) (wz H) (wz r) a1 a2 a3 a4 a5 a6 a7 P (wz L) (wz B) (wz 1)
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZL_READ_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HC HG HR HGL HL MI.
  pose proof (munch_refl [(H, H + 4)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold PC_GZL_READ_RET, PC_GZL_LOOP.
  do 2 zs. rewrite (gzl_lts0_pos r) by lia. cbn [negb].
  do 4 zs. br_true.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** read returned [r > 0] with [got + r >= len]: [*have = got + r], gz_load returns 0, the frame popped. *)
Lemma gzl_full : forall (B L got r H : Z) (P : word) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -64) (frl j s5 s4 s3 s2 s1 s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -64) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m H [C4 (wz got)] -> (H + 4 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= H) ->
  0 <= got -> 0 < r -> 0 <= L <= got + r -> got + r < 2 ^ 31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
               ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4
                             s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' H [C4 (wz (got + r))]
               /\ munch [(H, H + 4)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GZL_READ_RET) (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz A) (wz H) (wz r) a1 a2 a3 a4 a5 a6 a7
             P (wz L) (wz B) (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZL_READ_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 HC HHd HG HR HGL HL MI.
  pose proof (munch_refl [(H, H + 4)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold PC_GZL_READ_RET.
  do 2 zs. rewrite (gzl_lts0_pos r) by lia. cbn [negb].
  do 4 zs. br_false.
  do 2 zs.
  do 8 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

(** read returned 0: [eof = 1], gz_load returns 0, the frame popped; [*have] as it was. *)
Lemma gzl_eof : forall (p0 : list byte) (eof err B L H : Z) (P : word) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -64) (frl j s5 s4 s3 s2 s1 s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -64) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hdp p0 eof err) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
               ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4
                             s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (hdp p0 1 err)
               /\ munch [(A, A + 136)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GZL_READ_RET) (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz A) (wz H) (wz 0) a1 a2 a3 a4 a5 a6 a7
             P (wz L) (wz B) (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZL_READ_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold PC_GZL_READ_RET.
  do 2 zs. br_true. zs. br_false.
  do 4 zs.
  do 8 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [unfold gz_head; exact GH|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

(** read returned -1 (musl's wrapper) with errno [e] in its cell [P] (s2), [e] not EAGAIN: to strerror(e); nothing
    stored. *)
Lemma gzl_err : forall (B L H P e : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m P [C4 (wz e)] -> 0 < P -> P + 4 < 2 ^ 63 -> 0 < e < 4096 -> e <> 11 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists a1',
               ms' = MS (mkR (wz PC_GZL_STRERR_RET) sp gp tp t0 t1 t2 (wz A) (wz H) (wz e) a1' a2 a3 a4 a5 a6 a7
                             (wz P) (wz L) (wz B) (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZL_STRERROR) fc None m (seg_rom usegs))
    (MS (mkR (wz PC_GZL_READ_RET) sp gp tp t0 t1 t2 (wz A) (wz H) (wz (-1)) a1 a2 a3 a4 a5 a6 a7 (wz P) (wz L) (wz B)
             (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZL_READ_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros C HP0 HP63 He He11 MI.
  unfold PC_GZL_READ_RET, PC_GZL_STRERR_RET, GZL_STRERROR.
  do 2 zs. rewrite ?gzl_lts_0_m1. cbn [negb].
  zs. rewrite ?gzl_lts_m1_0. cbn [negb].
  do 3 zs. br_true. zs.
  apply evt_done. eexists. reflexivity.
Qed.

(** strerror returned the text [M]: gz_error(state, -1, text). *)
Lemma gzl_err_strerr : forall (M : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (mkR (wz PC_GZL_GZERR_RET) sp gp tp t0 t1 t2 s0 s1 s0 (wz (-1)) (wz M) a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                  F (wz GZL_GZERROR) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZL_STRERR_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros MI. unfold PC_GZL_STRERR_RET, PC_GZL_GZERR_RET, GZL_GZERROR.
  do 4 zs. apply evt_done. reflexivity.
Qed.

(** gz_error returned: gz_load returns -1, the frame popped, nothing stored. *)
Lemma gzl_err_ret : forall (j : list byte)
         (ra ra' sp gp tp t0 t1 t2 s0 s1 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -64) (frl j s5 s4 s3 s2 s1 s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -64) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (-1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4
                             s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (ret_pc ra) fc None m (seg_rom usegs)
               /\ stk usegs m lo (bv_unsigned sp))
    (MS (mkR ra' (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6)
        F (wz PC_GZL_GZERR_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 MI. unfold PC_GZL_GZERR_RET.
  zs. do 8 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 14 eexists. split; [reflexivity| exact STK].
Qed.

End Load.
