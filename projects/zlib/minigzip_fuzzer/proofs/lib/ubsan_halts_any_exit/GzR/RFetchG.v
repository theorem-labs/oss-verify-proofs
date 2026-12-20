(** * GzR.RFetchG — gz_fetch's COPY arm (zlib 1.4 gzread.c: gz_load inlined) on minigzip's plain image: the machine
(* reloc_lits: moved to the unpatched link (             ) *)
      segments, on a GZP of any content (             S2, 2026-11-12; a RE-WALK for 1.4 of        's 1.3.1 text of
      2026-11-02, HNE-3 R4)

    [GzR.RFetch] (       , 1.4) has gz_fetch's entry, the head at LOOK and at GZIP, the returns from gz_look and
    gz_decomp, and the loop test.  Here the head at COPY (how = 1) and 1.4's gz_load, which gz_fetch inlines with
    [out] as the buffer and x.have as the count (s0 = state, s1 = &errno, s2 = out, s3 = len = size << 1):
    - [gfg_copy_entry]: the head with how = COPY: again = 0, to __errno_location;
    - [gfg_copy_errno]: back from it: errno = 0, x.have = 0, to gz_load's loop head 0x1ed94 with got (a1) = 0;
    - [gfg_copy_read]: the loop head: to read(fd, out + got, min(len - got, 2^30));
    - after read (0x1edb8): [gfg_copy_more] (r > 0, got + r < len: x.have = got + r, the loop head again),
      [gfg_copy_full] (r > 0, got + r >= len: x.have = got + r, x.next = out, to the return with s1 = 0),
      [gfg_copy_eof] (r = 0: eof = 1, x.next = out, to the return with s1 = 0), [gfg_copy_err] (r = -1 and errno
      not EAGAIN: errno read back through s1, to strerror);
    - [gfg_err_strerr] (gz_error(state, -1, text), s1 = -1), [gfg_err_ret] (to the return);
    - [gfg_ret]: the return at 0x1ee10 from the COPY arm (s2, s3 are not RFetch's 2 and the caller's there).
    NOT walked: errno = EAGAIN (11) after a failed read (1.4's [again] = 1 arm): lps's read never answers it
    (GzReadCallsG.read_spec's appended conjunct), and the default arm (an unknown [how]).
    The state is [RLook.glk_hd]'s 136-byte head at [A] (junk and again as words). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import RLook RFetch RAvail RAvailG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_GFG_ERRNO_RET : Z := (symaddr (Symbols.Plain.s_gz_fetch + 0xc0)%Z).   (* return from __errno_location in gz_fetch's COPY arm *)
Definition PC_GFG_CLOOP : Z := (symaddr (Symbols.Plain.s_gz_fetch + 0xd0)%Z).       (* gz_load's loop head *)
Definition PC_GFG_READ_RET : Z := (symaddr (Symbols.Plain.s_gz_fetch + 0xf4)%Z).    (* return from read *)
Definition PC_GFG_STRERR_RET : Z := (symaddr (Symbols.Plain.s_gz_fetch + 0x190)%Z).  (* return from strerror *)
Definition PC_GFG_GZERR_RET : Z := (symaddr (Symbols.Plain.s_gz_fetch + 0x1a4)%Z).   (* return from gz_error *)
Definition PC_GFG_RET : Z := (symaddr (Symbols.Plain.s_gz_fetch + 0x14c)%Z).         (* a0 = s1, the frame popped *)
Definition GFG_ERRNO : Z := (symaddr Symbols.Plain.s____errno_location).          (* __errno_location *)

(** A 32-bit result in range is its own sign-extension (Lib.SysStep's [swrap32_small]). *)
Lemma gfg_swrap32 : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
  rewrite Z.mod_small by lia. lia.
Qed.

Section FetchG.
Variables (A lo : Z) (gp tp : word).
Variables (pos mode fd path size want inp outp direct start past level strategy reset skip err msg : Z).
Variables (pa pd pad1 : list byte).

Local Notation head have nxt jk how ag eof :=
  (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err msg
          pa pd pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2 ^ 63.

(** gz_fetch's frame: the callee-saved registers it pushed (the low 8 bytes unused). *)
Local Notation frm j s3 s2 s1 s0 ra := [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The head with how = COPY: s2 = out, s3 = size << 1, again = 0, to __errno_location. *)
Lemma gfg_copy_entry : forall (have nxt jk ag eof : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (head have nxt jk 1 ag eof) ->
  0 <= size < 2 ^ 30 -> 0 <= outp < 2 ^ 63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists a0' a1' m',
               ms' = MS (mkR (wz PC_GFG_ERRNO_RET) sp gp tp t0 t1 t2 (wz A) s1v a0' a1' a2 a3 a4 a5 a6 a7
                             (wz outp) (wz (2 * size)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GFG_ERRNO) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' A (head have nxt jk 1 0 eof)
               /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR ra' sp gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 (wz 2) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFT_HEAD) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH HS HO MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_HEAD, PC_GFG_ERRNO_RET, GFG_ERRNO.
  (* lw how; beqz (no); bne a0,s2 (yes: not GZIP); li a1,1; bne a0,a1 (no: COPY) *)
  do 2 zs. br_false. zs. br_true. do 2 zs. br_false.
  (* lw size; ld out -> s2; slliw s3; sw zero,76 (again); jal __errno_location *)
  do 5 zs.
  rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. rewrite ?gfg_swrap32 by lia. rewrite ?(Z.mul_comm size 2).
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** Back from __errno_location with the cell [P]: s1 = P, errno = 0, x.have = 0, to gz_load's loop with got = 0. *)
Lemma gfg_copy_errno : forall (have nxt jk eof P : Z) (ev : word)
    (ra sp t0 t1 t2 s1v a1 a2 a3 a4 a5 a6 a7 s2v s3v s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (head have nxt jk 1 0 eof) -> rw_cells psegs m P [C4 ev] ->
  0 < P -> P + 4 < 2 ^ 63 -> (P + 4 <= A \/ A + GZ_STATE_SIZE <= P) ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists a0' m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz A) (wz P) a0' (wz 0) a2 a3 a4 a5 a6 a7
                             s2v s3v s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GFG_CLOOP) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' A (head 0 nxt jk 1 0 eof) /\ rw_cells psegs m' P [C4 (wz 0)]
               /\ munch [(A, A + 136); (P, P + 4)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 (wz A) s1v (wz P) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_ERRNO_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH ER HP0 HP63 HPA MI.
  pose proof (munch_refl [(A, A + 136); (P, P + 4)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63, HPA.
  unfold PC_GFG_ERRNO_RET, PC_GFG_CLOOP.
  (* mv s1,a0; li a1,0; sw zero,0(a0); sw zero,0(s0) *)
  do 4 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|]. split; [eassumption|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** At gz_load's loop head with [got] read of [len]: to read(fd, out + got, min(len - got, 2^30)); nothing stored. *)
Lemma gfg_copy_read : forall (have nxt jk how ag eof got len : Z) (E : word)
    (ra sp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (head have nxt jk how ag eof) ->
  0 <= got <= len -> len < 2 ^ 31 -> 0 <= fd < 2 ^ 31 -> 0 <= outp -> outp + len < 2 ^ 63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               ms' = MS (mkR (wz PC_GFG_READ_RET) sp gp tp t0' t1' t2' (wz A) E (wz fd) (wz (outp + got))
                             (wz (Z.min (len - got) 0x40000000)) a3' a4' a5' a6' a7' (wz outp) (wz len)
                             s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz GI_READ) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 (wz A) E a0 (wz got) a2 a3 a4 a5 a6 a7 (wz outp) (wz len)
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_CLOOP) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH HG HL HFD HO HB MI.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFG_CLOOP, PC_GFG_READ_RET, GI_READ.
  (* subw a2,s3,a1; lui a0; bltu a2,a0 *)
  do 3 zs.
  destruct (Z_lt_dec (len - got) 0x40000000) as [LT|GE].
  - br_true. do 5 zs. rewrite Z.min_l by lia. rewrite ?(Z.mod_small got 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
  - br_false. do 6 zs. rewrite Z.min_r by lia. rewrite ?(Z.mod_small got 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
Qed.

(** read returned [r > 0] with [got + r < len]: x.have = got + r, the loop head again. *)
Lemma gfg_copy_more : forall (nxt jk how ag eof got len r : Z) (E : word)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (head got nxt jk how ag eof) ->
  0 <= got -> 0 < r -> got + r < len -> len < 2 ^ 31 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0' t1' t2' a0' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
               ms' = MS (mkR (wz PC_GFG_READ_RET) sp gp tp t0' t1' t2' (wz A) E a0' (wz (got + r)) a2' a3'
                             a4' a5' a6' a7' (wz outp) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz PC_GFG_CLOOP) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' A (head (got + r) nxt jk how ag eof)
               /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR (wz PC_GFG_READ_RET) sp gp tp t0 t1 t2 (wz A) E (wz r) a1 a2 a3 a4 a5 a6 a7 (wz outp) (wz len)
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_READ_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH HG HR HGL HL MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFG_READ_RET, PC_GFG_CLOOP.
  (* sext.w a1,a0; blez a1 (no); lw a1,0(s0); addw; sw; bltu a1,s3 (yes) *)
  do 2 zs. rewrite ?gfg_swrap32 by lia. rewrite ?(lts0_pos r) by lia. cbn [negb]. do 4 zs. br_true.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** read returned [r > 0] with [got + r >= len]: x.have = got + r, x.next = out, to the return with s1 = 0. *)
Lemma gfg_copy_full : forall (nxt jk how ag eof got len r : Z) (E : word)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (head got nxt jk how ag eof) ->
  0 <= got -> 0 < r -> got + r <= len -> len <= got + r -> len < 2 ^ 31 -> 0 <= outp < 2 ^ 63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
               ms' = MS (mkR (wz PC_GFG_READ_RET) sp gp tp t0' t1' t2' (wz A) (wz 0) a0' a1' a2' a3'
                             a4' a5' a6' a7' (wz outp) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz PC_GFG_RET) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' A (head (got + r) outp jk how ag eof)
               /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR (wz PC_GFG_READ_RET) sp gp tp t0 t1 t2 (wz A) E (wz r) a1 a2 a3 a4 a5 a6 a7 (wz outp) (wz len)
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_READ_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH HG HR HGL HGL' HL HO MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFG_READ_RET, PC_GFG_RET.
  (* sext.w; blez (no); lw; addw; sw; bltu (no); j; li s1,0; ld a0,56(s0); sd a0,8(s0) *)
  do 2 zs. rewrite ?gfg_swrap32 by lia. rewrite ?(lts0_pos r) by lia. cbn [negb]. do 4 zs. br_false. do 4 zs.
  apply evt_done. do 16 eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** read returned 0: eof = 1, x.next = out (x.have as counted), to the return with s1 = 0. *)
Lemma gfg_copy_eof : forall (have nxt jk how ag eof len : Z) (E : word)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m A (head have nxt jk how ag eof) ->
  0 <= outp < 2 ^ 63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
               ms' = MS (mkR (wz PC_GFG_READ_RET) sp gp tp t0' t1' t2' (wz A) (wz 0) a0' a1' a2' a3'
                             a4' a5' a6' a7' (wz outp) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz PC_GFG_RET) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' A (head have outp jk how ag 1)
               /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR (wz PC_GFG_READ_RET) sp gp tp t0 t1 t2 (wz A) E (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz outp) (wz len)
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_READ_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GH HO MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFG_READ_RET, PC_GFG_RET.
  (* sext.w; blez (yes); bltz (no); li a0,1; sw a0,88(s0); li s1,0; ld a0,56(s0); sd a0,8(s0) *)
  do 2 zs. br_true. zs. br_false. do 5 zs.
  apply evt_done. do 16 eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** read returned -1 (musl's wrapper) and errno, read back through s1, is [e], not EAGAIN: to strerror(e); nothing
    stored. *)
Lemma gfg_copy_err : forall (P e : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegs m P [C4 (wz e)] -> 0 < e < 4096 -> e <> 11 -> 0 < P -> P + 4 < 2 ^ 63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists a1',
               ms' = MS (mkR (wz PC_GFG_STRERR_RET) sp gp tp t0 t1 t2 (wz A) (wz P) (wz e) a1' a2 a3 a4 a5 a6 a7
                             s2v s3v s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GAV_STRERROR) fc None m (seg_rom psegs))
    (MS (mkR (wz PC_GFG_READ_RET) sp gp tp t0 t1 t2 (wz A) (wz P) (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2v s3v
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_READ_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros C He HN HP0 HP63 MI. unfold PC_GFG_READ_RET, PC_GFG_STRERR_RET, GAV_STRERROR.
  (* sext.w a1,a0; blez a1 (yes); bltz a1 (yes) *)
  do 2 zs. rewrite ?lts_0_m1. cbn [negb]. zs. rewrite ?lts_m1_0. cbn [negb].
  (* lw a0,0(s1); li a1,11; bne a0,a1 (yes); jal strerror *)
  do 3 zs. br_true. zs.
  apply evt_done. eexists. reflexivity.
Qed.

(** strerror returned the text: gz_error(state, -1, text), s1 = -1. *)
Lemma gfg_err_strerr : forall (M : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv psegs m ->
  evt psegs (fun ms' => ms' = MS (mkR (wz PC_GFG_GZERR_RET) sp gp tp t0 t1 t2 s0 (wz (-1)) s0 (wz (-1)) (wz M)
                                       a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                  F (wz GAV_GZERROR) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_STRERR_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros MI. unfold PC_GFG_STRERR_RET, PC_GFG_GZERR_RET, GAV_GZERROR.
  (* mv a2,a0; li a1,-1; li s1,-1; mv a0,s0; jal gz_error *)
  do 5 zs. apply evt_done. reflexivity.
Qed.

(** gz_error returned: to the return (s1 = -1 already). *)
Lemma gfg_err_ret : forall
    (ra sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv psegs m ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                  F (wz PC_GFG_RET) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_GZERR_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros MI. unfold PC_GFG_GZERR_RET, PC_GFG_RET.
  zs. apply evt_done. reflexivity.
Qed.

(** The return from the COPY arm: a0 = s1, the saved registers back, the frame popped. *)
Lemma gfg_ret : forall (v : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 s0' s2' s3' a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -48) (frm j s3 s2 s1 s0 ra) ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> bv_unsigned sp < 2^63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (ret_pc ra) fc None m (seg_rom psegs)
               /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra' (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0' (wz v) a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 MI. unfold PC_GFG_RET.
  (* mv a0,s1; ld ra / s0 / s1 / s2 / s3; add sp,sp,48; ret *)
  do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 14 eexists. split; [reflexivity| exact STK].
Qed.

End FetchG.
