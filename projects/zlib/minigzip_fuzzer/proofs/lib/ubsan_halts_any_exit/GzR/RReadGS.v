(** * GzR.RReadGS — gz_read at zlib 1.4 on the plain image: the STATEMENTS of the machine segments a file of any
(* reloc_lits: moved to the unpatched link (             ) *)
    content adds to [GzR.RRead]'s (      ,              s3, 2026-11-12)

    [GzR.RRead] (       's 1.4 walk) covers a read handle at LOOK or GZIP with [avail_in = 0].  A file of any content
    also takes, from the copy loop's empty-[out] branch at 0x1e8f4 (frame 112; s0 = state, s1 = len left, s2 = buf,
    s3 = got, s5 = -1, s6 = 1, s7 = UINT_MAX, s8 = EAGAIN; the head at [A], the z_stream's public part at [A + 136]):
    - [grmg_to_fetch]: not at the end ([eof = 0] or input pending), how LOOK or a small len: gz_fetch;
    - [grmg_to_gzip]: the same, how GZIP and a large len: next_out = buf, avail_out = len, gz_decomp;
    - [grmg_to_copy]: the same, how COPY and a large len: gz_load inlined.  1.4: [again] := 0, __errno_location
      (walked through: the cell at tp - 164), errno := 0, then the read loop's head at 0x1e954 with s4 = the errno
      cell, s9 = 0 bytes in, s10 = s11 = len;
    - the read loop: [grc_read] read(fd, buf + h, min(len - h, 2^30)); [grc_more] it returned r > 0 with more to
      read (the head again); [grc_full] r > 0 and len reached (to the progress update, flag 0); [grc_eof] r = 0
      ([eof] := 1, to the progress update, flag 0); [grc_err] r = -1 with errno e, not EAGAIN after bytes (EAGAIN
      sets [again]): strerror(e); [grc_err_again] EAGAIN after bytes: [again] := 1, to the progress update, flag 0
      with the bytes in; [grc_err_strerr] strerror returned: gz_error(state, -1, text); [grc_err_flag] gz_error
      returned: to the progress update with flag -1 (1.4 counts the bytes read before the error);
    - [grz_haveW]: gz_decomp returned (either result): k = x.have loaded, x.have := 0 on that word alone, to the
      progress update with gz_decomp's result as the flag;
    - the progress update at 0x1e8c8 with [k] bytes in s9 and a flag in a0 (len -= k, buf += k, got += k,
      x.pos += k): [grp_more] (len left and flag 0: the copy loop again) and [grp_exit] (the exit);
    and the skip loop's [grsg_to_fetch]: [out] empty at the end of the file with input pending: gz_fetch.

    Each [X_spec] is the segment over this section's variables; each [X_stmt] is its closure, a [Prop].  GzR/RReadG
    proves [X_ok : X_stmt].  After gz_fetch and gz_decomp the returns are [GzR.RRead]'s (grm_fetch_ok, grm_fetch_m1,
    grs_fetch_*, grm_dec_more, grm_dec_exit), which hold for any [eof]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import RLook RDecomp14 RFetch RRead RAvail RAvailG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition PC_GRC_LOOP : Z := (symaddr (Symbols.Plain.s_gz_read + 0x20c)%Z).        (* gz_load's read loop head (COPY) *)
Definition PC_GRC_RET : Z := (symaddr (Symbols.Plain.s_gz_read + 0x230)%Z).         (* return from read *)
Definition PC_GRC_STRERR_RET : Z := (symaddr (Symbols.Plain.s_gz_read + 0x29c)%Z).  (* return from strerror *)
Definition PC_GRC_GZERR_RET : Z := (symaddr (Symbols.Plain.s_gz_read + 0x2ac)%Z).   (* return from gz_error *)
Definition PC_GRP : Z := (symaddr (Symbols.Plain.s_gz_read + 0x180)%Z).             (* the progress update *)

(** The closure of a segment spec over the section's variables. *)
Ltac rgs_close f :=
  lazymatch type of f with
  | Prop => exact f
  | ?X -> _ => let x := fresh "x" in refine (forall x : X, _); rgs_close (f x)
  end.

Section ReadGS.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct how start level strategy reset seek msg : Z).
Variables (pad1 : list byte) (ni ti to : Z) (zp1 zp2 : list byte).

(** The head with [p0] as its padding bytes (1.4's [again] is bytes 8 .. 11 of it: [pad0_ag]). *)
Local Notation hdp p0 have nxt pos eof past skip err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg p0 pad1).
Local Notation zpub ain no ao := (zs_head ni ain ti no ao to zp1 zp2).
Local Notation CTX P := (0 < A -> A + GZ_STATE_SIZE <= lo -> 0x5f000 <= lo -> P).

(* ------------------------------------------------------------------------- *)
(* The copy loop's empty-[out] branch                                        *)
(* ------------------------------------------------------------------------- *)

Definition grmg_to_fetch_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got nxt pos eof past skip err ain no ao : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hdp p0 0 nxt pos eof past skip err) -> rw_cells psegs m (A + 136) (zpub ain no ao) ->
  (eof = 0 \/ ain <> 0) -> (how = 0 \/ len < 2 * size) ->
  0 <= eof < 2^31 -> 0 <= ain < 2^31 -> - 2^31 <= how < 2^31 -> 0 <= size < 2^30 -> 0 < len < 2^31 ->
  evt psegs (fun ms' => exists a1 x25 x26 x27,
               ms' = MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             x25 x26 x27 t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m (seg_rom psegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegs))).

Definition grmg_to_gzip_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got nxt pos eof past skip err ain no ao : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hdp p0 0 nxt pos eof past skip err) -> rw_cells psegs m (A + 136) (zpub ain no ao) ->
  (eof = 0 \/ ain <> 0) -> how <> 0 -> how <> 1 ->
  0 <= eof < 2^31 -> 0 <= ain < 2^31 -> - 2^31 <= how < 2^31 -> 0 <= size < 2^30 -> 2 * size <= len < 2^31 ->
  0 <= buf < 2^64 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a1 m',
               ms' = MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz 0) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz GDC_DECOMP) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' A (hdp p0 0 nxt pos eof past skip err)
               /\ rw_cells psegs m' (A + 136) (zpub ain buf len)
               /\ munch [(A + 136, A + 184)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegs))).

(** how COPY and a large len: [again] := 0, errno := 0 (its cell at tp - 164, through __errno_location), to the
    read loop's head with nothing in. *)
Definition grmg_to_copy_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got nxt pos eof past skip err ain no ao : Z) (ev : word)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hdp p0 0 nxt pos eof past skip err) -> rw_cells psegs m (A + 136) (zpub ain no ao) ->
  (eof = 0 \/ ain <> 0) -> how = 1 ->
  0 <= eof < 2^31 -> 0 <= ain < 2^31 -> 0 <= size < 2^30 -> 2 * size <= len < 2^31 ->
  rw_cells psegs m (bv_unsigned tp + -164) [C4 ev] -> 164 <= bv_unsigned tp -> bv_unsigned tp + -160 <= lo ->
  (bv_unsigned tp + -160 <= A \/ A + GZ_STATE_SIZE <= bv_unsigned tp + -164) ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists ra'' a0' a1' m',
               ms' = MS (mkR ra'' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0' a1' a2 a3 a4 a5 a6 a7
                             (wz buf) (wz got) (wz (bv_unsigned tp + -164)) (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz 0) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz PC_GRC_LOOP) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' A (hdp (pad0_ag 0 p0) 0 nxt pos eof past skip err)
               /\ rw_cells psegs m' (bv_unsigned tp + -164) [C4 (wz 0)]
               /\ munch [(A, A + 136); (bv_unsigned tp + -164, bv_unsigned tp + -160)] m m'
               /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegs))).

(* ------------------------------------------------------------------------- *)
(* gz_load inlined: the read loop (COPY); s4 = E, the errno cell             *)
(* ------------------------------------------------------------------------- *)

(** At the loop head with [h] of [len] bytes in: read(fd, buf + h, min(len - h, 2^30)). *)
Definition grc_read_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got h have nxt pos eof past skip err : Z) (E : word)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hdp p0 have nxt pos eof past skip err) -> 0 <= fd < 2^31 ->
  0 <= h < len -> len < 2^31 -> 0 <= buf -> buf + len < 2^63 ->
  evt psegs (fun ms' => exists t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               ms' = MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0' t1' t2' (wz A) (wz len) (wz fd)
                             (wz (buf + h)) (wz (Z.min (len - h) 0x40000000)) a3' a4' a5' a6' a7'
                             (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len)
                             t3' t4' t5' t6')
                        F (wz GI_READ) fc None m (seg_rom psegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len) t3 t4 t5 t6)
        F (wz PC_GRC_LOOP) fc None m (seg_rom psegs))).

(** read returned [r > 0] with [h + r < len]: the loop head again with [h + r]. *)
Definition grc_more_spec : Prop := CTX (
  forall (len buf got h r : Z) (E : word)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 <= h -> 0 < r -> h + r < len -> len < 2^31 ->
  evt psegs (fun ms' => exists a1',
               ms' = MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1'
                             a2 a3 a4 a5 a6 a7 (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz (h + r)) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz PC_GRC_LOOP) fc None m (seg_rom psegs))
    (MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len) t3 t4 t5 t6)
        F (wz PC_GRC_RET) fc None m (seg_rom psegs))).

(** read returned [r > 0] with [h + r = len]: on to the progress update with [h + r] bytes, flag 0. *)
Definition grc_full_spec : Prop := CTX (
  forall (len buf got h r : Z) (E : word)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 <= h -> 0 < r -> len <= h + r -> h + r <= len -> len < 2^31 ->
  evt psegs (fun ms' => exists a1',
               ms' = MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz 0) a1'
                             a2 a3 a4 a5 a6 a7 (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz (h + r)) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz PC_GRP) fc None m (seg_rom psegs))
    (MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len) t3 t4 t5 t6)
        F (wz PC_GRC_RET) fc None m (seg_rom psegs))).

(** read returned 0: [eof] := 1, on to the progress update with the [h] bytes in, flag 0. *)
Definition grc_eof_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got h have nxt pos eof past skip err : Z) (E : word)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hdp p0 have nxt pos eof past skip err) -> 0 <= h < 2^31 -> len < 2^31 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a1' m',
               ms' = MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz 0) a1'
                             a2 a3 a4 a5 a6 a7 (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz h) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz PC_GRP) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' A (hdp p0 have nxt pos 1 past skip err)
               /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len) t3 t4 t5 t6)
        F (wz PC_GRC_RET) fc None m (seg_rom psegs))).

(** read returned -1 with errno [e] in its cell [P] (s4): EAGAIN (11) sets [again]; unless EAGAIN came after some
    bytes ([grc_err_again]), to strerror(e).  The head is the one gz_load left ([again] cleared). *)
Definition grc_err_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got h e P have nxt pos eof past skip err : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hdp (pad0_ag 0 p0) have nxt pos eof past skip err) -> (12 <= length p0)%nat ->
  rw_cells psegs m P [C4 (wz e)] -> (P + 4 <= A \/ A + GZ_STATE_SIZE <= P) ->
  0 < e < 4096 -> (e <> 11 \/ h = 0) -> 0 <= h < 2^31 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists a1' m',
               ms' = MS (mkR (wz PC_GRC_STRERR_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz e)
                             a1' a2 a3 a4 a5 a6 a7 (wz buf) (wz got) (wz P) (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz h) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz GAV_STRERROR) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' A (hdp (pad0_ag (if e =? 11 then 1 else 0) p0) have nxt pos eof past skip err)
               /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz (-1)) a1 a2 a3 a4 a5 a6
             a7 (wz buf) (wz got) (wz P) (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len)
             t3 t4 t5 t6)
        F (wz PC_GRC_RET) fc None m (seg_rom psegs))).

(** read returned -1 with errno EAGAIN after [h > 0] bytes: [again] := 1, on to the progress update with the [h]
    bytes in, flag 0. *)
Definition grc_err_again_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got h P have nxt pos eof past skip err : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hdp (pad0_ag 0 p0) have nxt pos eof past skip err) -> (12 <= length p0)%nat ->
  rw_cells psegs m P [C4 (wz 11)] -> (P + 4 <= A \/ A + GZ_STATE_SIZE <= P) ->
  0 < h < 2^31 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists a1' m',
               ms' = MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz 0)
                             a1' a2 a3 a4 a5 a6 a7 (wz buf) (wz got) (wz P) (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz h) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz PC_GRP) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' A (hdp (pad0_ag 1 p0) have nxt pos eof past skip err)
               /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz (-1)) a1 a2 a3 a4 a5 a6
             a7 (wz buf) (wz got) (wz P) (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len)
             t3 t4 t5 t6)
        F (wz PC_GRC_RET) fc None m (seg_rom psegs))).

(** strerror returned the text: gz_error(state, -1, text). *)
Definition grc_err_strerr_spec : Prop := CTX (
  forall (M : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt psegs (fun ms' => ms' = MS (mkR (wz PC_GRC_GZERR_RET) sp gp tp t0 t1 t2 s0 s1 s0 (wz (-1)) (wz M) a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                  F (wz GAV_GZERROR) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRC_STRERR_RET) fc None m (seg_rom psegs))).

(** gz_error returned: on to the progress update with flag -1 (the bytes read before the error, in s9, are counted). *)
Definition grc_err_flag_spec : Prop := CTX (
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                  F (wz PC_GRP) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRC_GZERR_RET) fc None m (seg_rom psegs))).

(* ------------------------------------------------------------------------- *)
(* gz_decomp into the caller's buffer (GZIP), on the x.have word alone       *)
(* ------------------------------------------------------------------------- *)

(** gz_decomp returned [r] (either result): [k = x.have] is loaded and x.have := 0, on that word alone; on to the
    progress update with [r] as the flag. *)
Definition grz_haveW_spec : Prop := CTX (
  forall (len buf got k r : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A [C4 (wz k)] -> 0 <= k < 2^31 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
               ms' = MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1
                             a2 a3 a4 a5 a6 a7 (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz k) x26 x27 t3 t4 t5 t6)
                        F (wz PC_GRP) fc None m' (seg_rom psegs)
               /\ rw_cells psegs m' A [C4 (wz 0)]
               /\ munch [(A, A + 4)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
    (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MDEC) fc None m (seg_rom psegs))).

(* ------------------------------------------------------------------------- *)
(* The progress update: [k] bytes in s9, a flag [f] in a0                    *)
(* ------------------------------------------------------------------------- *)

(** [k] bytes delivered, [len - k <> 0] and flag 0: x.pos += k, the copy loop again. *)
Definition grp_more_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got k have nxt pos eof past skip err : Z)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegs m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hdp p0 have nxt pos eof past skip err) -> 0 <= k < len -> len < 2^31 ->
  - 2^63 <= pos -> pos + k < 2^63 -> 0 <= buf -> buf + len < 2^64 -> 0 <= got < 2^31 -> mem_inv psegs m ->
  evt psegs (grd_main A lo (len - k) (buf + k) (got + k) [(A, A + 136)]
               (fun m' => rw_cells psegs m' A (hdp p0 have nxt (pos + k) eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz k) x26 x27 t3 t4 t5 t6)
        F (wz PC_GRP) fc None m (seg_rom psegs))).

(** [k] bytes delivered, [len = k] or a flag [f <> 0]: x.pos += k, the exit. *)
Definition grp_exit_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got k f have nxt pos eof past skip err : Z)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegs m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegs m A (hdp p0 have nxt pos eof past skip err) -> 0 <= k <= len -> len < 2^31 ->
  (len - k = 0 \/ f <> 0) -> - 2^63 <= f < 2^63 ->
  - 2^63 <= pos -> pos + k < 2^63 -> 0 <= buf -> buf + len < 2^64 -> 0 <= got < 2^31 -> mem_inv psegs m ->
  evt psegs (grd_exit A lo (len - k) (buf + k) (got + k) [(A, A + 136)]
               (fun m' => rw_cells psegs m' A (hdp p0 have nxt (pos + k) eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz f) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz k) x26 x27 t3 t4 t5 t6)
        F (wz PC_GRP) fc None m (seg_rom psegs))).

(* ------------------------------------------------------------------------- *)
(* The skip loop                                                             *)
(* ------------------------------------------------------------------------- *)

(** [out] empty at the end of the file with input pending: gz_fetch. *)
Definition grsg_to_fetch_spec : Prop := CTX (
  forall (p0 : list byte) (len buf rem nxt pos eof past skip err ain no ao : Z)
    (ra' sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m A (hdp p0 0 nxt pos eof past skip err) -> rw_cells psegs m (A + 136) (zpub ain no ao) ->
  eof <> 0 -> ain <> 0 -> 0 <= eof < 2^31 -> 0 <= ain < 2^31 ->
  evt psegs (fun ms' => exists a1,
               ms' = MS (mkR (wz PC_GRD_SFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m (seg_rom psegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SKIP) fc None m (seg_rom psegs))).

End ReadGS.

(** The closed statements. *)
Definition grmg_to_fetch_stmt : Prop := ltac:(rgs_close grmg_to_fetch_spec).
Definition grmg_to_gzip_stmt : Prop := ltac:(rgs_close grmg_to_gzip_spec).
Definition grmg_to_copy_stmt : Prop := ltac:(rgs_close grmg_to_copy_spec).
Definition grc_read_stmt : Prop := ltac:(rgs_close grc_read_spec).
Definition grc_more_stmt : Prop := ltac:(rgs_close grc_more_spec).
Definition grc_full_stmt : Prop := ltac:(rgs_close grc_full_spec).
Definition grc_eof_stmt : Prop := ltac:(rgs_close grc_eof_spec).
Definition grc_err_stmt : Prop := ltac:(rgs_close grc_err_spec).
Definition grc_err_again_stmt : Prop := ltac:(rgs_close grc_err_again_spec).
Definition grc_err_strerr_stmt : Prop := ltac:(rgs_close grc_err_strerr_spec).
Definition grc_err_flag_stmt : Prop := ltac:(rgs_close grc_err_flag_spec).
Definition grz_haveW_stmt : Prop := ltac:(rgs_close grz_haveW_spec).
Definition grp_more_stmt : Prop := ltac:(rgs_close grp_more_spec).
Definition grp_exit_stmt : Prop := ltac:(rgs_close grp_exit_spec).
Definition grsg_to_fetch_stmt : Prop := ltac:(rgs_close grsg_to_fetch_spec).

(** The fifteen statements together. *)
Definition gz_read_g_segments : Prop :=
  grmg_to_fetch_stmt /\ grmg_to_gzip_stmt /\ grmg_to_copy_stmt /\ grc_read_stmt /\ grc_more_stmt /\ grc_full_stmt
  /\ grc_eof_stmt /\ grc_err_stmt /\ grc_err_again_stmt /\ grc_err_strerr_stmt /\ grc_err_flag_stmt
  /\ grz_haveW_stmt /\ grp_more_stmt /\ grp_exit_stmt /\ grsg_to_fetch_stmt.
