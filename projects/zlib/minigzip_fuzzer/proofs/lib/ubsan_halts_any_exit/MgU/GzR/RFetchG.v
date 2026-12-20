(** * MgU.GzR.RFetchG — gz_fetch (zlib 1.4 gzread.c) on minigzip_fuzzer's UBSan image MU: the machine segments of its
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    COPY arm (      , 2026-11-12: RE-WALKED for zlib 1.4; the 1.3.1 text of         (H-ubsan U5 (a), 2026-11-04) held
    every path of gz_fetch; at 1.4 the LOOK / GZIP paths are MgU.GzR.RFetch's, as on the plain image)

    COPY calls gz_load out of line: gz_load(state, out, size << 1, &state->x.have), so [*have] is the head's first
    cell and gz_load's 64-byte frame [frl] sits under gz_fetch's 32-byte one while it runs. gz_load's code is walked
    here (MgU.GzR.RLoad has the same code with the have cell apart from the head).
    - [gfg_copy_entry]: the head with how = COPY: gz_load called, its frame pushed, [again] := 0, to its call of
      __errno_location;
    - [gfg_copy_errno0]: __errno_location returned the cell [P]: errno := 0, x.have := 0, to gz_load's loop head;
    - gz_load's loop, into [out] with x.have as its count: [gfg_copy_read], [gfg_copy_more], [gfg_copy_full],
      [gfg_copy_eof] (the last two: gz_load returns 0, x.next = out, gz_fetch returns 0, both frames popped);
    - read's error arm: [gfg_copy_err] (errno [e], not EAGAIN: to strerror), [gfg_err_strerr], [gfg_err_ret]
      (gz_load returns -1, to gz_fetch's return [RFetch.PC_GFT_RET] with a1 = -1).
    NOT walked: the EAGAIN arm (dead in the model: read never answers EAGAIN) and the default arm (an unknown how).
    The state is [RLook.glk_hd]'s 136-byte head at [A] (junk and again as words). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoad RAvail RLook RFetch.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_GFG_LOAD_RET : Z := (symaddr (Symbols.Ubsan.s_gz_fetch + 0xdc)%Z).    (* gz_load returned *)
Definition PC_GFG_ERRNO_RET : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0x40)%Z).   (* return from __errno_location in gz_load: RLoad.PC_GZL_ERRNO_RET *)
Definition PC_GFG_CLOOP : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0x64)%Z).       (* gz_load's loop head: RLoad.PC_GZL_LOOP *)
Definition PC_GFG_READ_RET : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0x98)%Z).    (* return from read: RLoad.PC_GZL_READ_RET *)
Definition PC_GFG_STRERR_RET : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0xf0)%Z).  (* return from strerror *)
Definition PC_GFG_GZERR_RET : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0x100)%Z).   (* return from gz_error *)
Definition GFG_ERRNO : Z := (symaddr Symbols.Ubsan.s____errno_location).          (* __errno_location *)
Definition GFG_STRERROR : Z := (symaddr Symbols.Ubsan.s_strerror).
Definition GFG_GZERROR : Z := (symaddr Symbols.Ubsan.s_gz_error).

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
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2 ^ 63.
Hypothesis HAal : A mod 8 = 0.

(** gz_fetch's frame (at its entry sp - 32) and gz_load's under it (at sp - 96: its caller's s5 .. s2, then s1 = 2,
    s0 = the state and the return into gz_fetch). *)
Local Notation frf j s1 s0 ra := [CB 8 j; C8 s1; C8 s0; C8 ra].
Local Notation frl jl s5 s4 s3 s2 :=
  [CB 8 jl; C8 s5; C8 s4; C8 s3; C8 s2; C8 (wz 2); C8 (wz A); C8 (wz PC_GFG_LOAD_RET)].

(** The register file in gz_fetch's loop: s0 = state, s1 = 2 (RFetch's). *)
Local Notation RF ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 :=
  (mkR ra' sp gp tp t0 t1 t2 (wz A) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).

(** The head with how = COPY: gz_load(state, out, size << 1, &x.have) called, its frame pushed under gz_fetch's
    ([sp] is gz_fetch's at its entry), [again] := 0, to gz_load's call of __errno_location with s1 = &x.have = the
    state, s3 = 2 size, s4 = out. *)
Lemma gfg_copy_entry : forall (have nxt jk ag eof : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt jk 1 ag eof) ->
  0 <= size < 2 ^ 30 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' jl,
               ms' = MS (mkR (wz PC_GFG_ERRNO_RET) (wz (bv_unsigned sp + -96)) gp tp t0' t1' t2' (wz A) (wz A) a0'
                             a1' a2' a3' a4' a5' a6' a7' s2 (wz (2 * size)) (wz outp) s5 s6 s7 s8 s9 s10 s11
                             t3' t4' t5' t6')
                        F (wz GFG_ERRNO) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -96) (frl jl s5 s4 s3 s2)
               /\ stk usegs m' lo (bv_unsigned sp + -96)
               /\ rw_cells usegs m' A (head have nxt jk 1 0 eof)
               /\ munch [(bv_unsigned sp - 96, bv_unsigned sp - 32); (A, A + 136)] m m' /\ wmono usegs m m'
               /\ mem_inv usegs m')
    (MS (RF ra' (wz (bv_unsigned sp + -32)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
            t6) F (wz PC_GFT_HEAD) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HS MI.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp - 32); (A, A + 136)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFT_HEAD, PC_GFG_ERRNO_RET, GFG_ERRNO.
  do 2 zs. br_false. zs. br_true. do 2 zs. br_false. do 6 zs.
  carve_frame 64%nat STK.
  do 11 zs. rewrite ?HAl7. br_false. do 5 zs.
  rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. rewrite ?gfg_swrap32 by lia. rewrite ?(Z.mul_comm size 2).
  apply evt_done. do 17 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** __errno_location returned the cell [P] (nonnull, 4-aligned): s2 = the cell, errno := 0, x.have := 0, s5 = 1, to
    gz_load's loop head with a0 = 0. *)
Lemma gfg_copy_errno0 : forall (have nxt jk how eof len P : Z) (ev : word)
    (ra sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how 0 eof) ->
  rw_cells usegs m P [C4 ev] -> P mod 4 = 0 -> 0 < P -> P + 4 < 2 ^ 63 ->
  (P + 4 <= A \/ A + GZ_STATE_SIZE <= P) ->
  0 < outp -> outp < 2 ^ 63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz A) (wz A) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz P) (wz len) (wz outp)
                             (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GFG_CLOOP) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (head 0 nxt jk how 0 eof) /\ rw_cells usegs m' P [C4 (wz 0)]
               /\ munch [(A, A + 136); (P, P + 4)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 (wz A) (wz A) (wz P) a1 a2 a3 a4 a5 a6 a7 s2 (wz len) (wz outp) s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (wz PC_GFG_ERRNO_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH PC HP4 HP0 HP63 HPA HO HO63 MI.
  pose proof (munch_refl [(A, A + 136); (P, P + 4)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land3 A ltac:(clear - HAal; Z.div_mod_to_equations; lia)) as HAl3.
  pose proof (gzl_land3 P HP4) as HPl3.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63, HPA.
  unfold PC_GFG_ERRNO_RET, PC_GFG_CLOOP.
  zs. br_false.
  do 3 zs. rewrite ?HPl3. br_false.
  do 3 zs. rewrite ?HAl3. br_false.
  do 2 zs. replace (0 <? outp) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
  apply evt_done. eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|]. split; [eassumption|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** At gz_load's loop head with [got] read of [len]: to read(fd, out + got, min(len - got, 2^30)); nothing stored. *)
Lemma gfg_copy_read : forall (have nxt jk how ag eof got len : Z) (P : word)
    (ra sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how ag eof) ->
  0 <= got <= len -> len < 2 ^ 31 -> 0 <= fd < 2 ^ 31 -> 0 < outp -> outp + len < 2 ^ 63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               ms' = MS (mkR (wz PC_GFG_READ_RET) sp gp tp t0' t1' t2' (wz A) (wz A) (wz fd) (wz (outp + got))
                             (wz (Z.min (len - got) 0x40000000)) a3' a4' a5' a6' a7' P (wz len) (wz outp) (wz 1)
                             s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz GI_READ) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 (wz A) (wz A) (wz got) a1 a2 a3 a4 a5 a6 a7 P (wz len) (wz outp) (wz 1)
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_CLOOP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH HG HL HFD HO HB MI.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFG_CLOOP, PC_GFG_READ_RET, GI_READ.
  do 4 zs. rewrite ?(Z.mod_small got 4294967296) by lia. br_false.
  do 3 zs. replace (got + outp <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z Z.lxor]. br_false.
  do 3 zs.
  destruct (Z_lt_dec (len - got) 0x40000000) as [LT|GE].
  - br_true. do 2 zs. rewrite Z.min_l by lia. replace (got + outp) with (outp + got) by lia.
    apply evt_done. do 12 eexists. reflexivity.
  - br_false. do 3 zs. rewrite Z.min_r by lia. replace (got + outp) with (outp + got) by lia.
    apply evt_done. do 12 eexists. reflexivity.
Qed.

(** read returned [r > 0] with [got + r < len]: x.have = got + r, the loop head again. *)
Lemma gfg_copy_more : forall (nxt jk how ag eof got len r : Z) (P : word)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head got nxt jk how ag eof) ->
  0 <= got -> 0 < r -> got + r < len -> len < 2 ^ 31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
               ms' = MS (mkR (wz PC_GFG_READ_RET) sp gp tp t0' t1' t2' (wz A) (wz A) (wz (got + r)) a1' a2' a3'
                             a4' a5' a6' a7' P (wz len) (wz outp) (wz 1) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz PC_GFG_CLOOP) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (head (got + r) nxt jk how ag eof)
               /\ munch [(A, A + 136)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR (wz PC_GFG_READ_RET) sp gp tp t0 t1 t2 (wz A) (wz A) (wz r) a1 a2 a3 a4 a5 a6 a7 P (wz len) (wz outp)
             (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_READ_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH HG HR HGL HL MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFG_READ_RET, PC_GFG_CLOOP.
  do 2 zs. rewrite (gzl_lts0_pos r) by lia. cbn [negb]. do 4 zs. br_true.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** read returned [r > 0] with [got + r >= len]: x.have = got + r, gz_load returns 0 (its frame popped), x.next = out,
    gz_fetch returns 0 (its frame popped; [sp] is gz_fetch's at its entry). *)
Lemma gfg_copy_full : forall (nxt jk how ag eof got len r : Z) (P : word) (j jl : list byte)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -96) (frl jl s5 s4 s3 s2) ->
  rw_cells usegs m (bv_unsigned sp + -32) (frf j s1 s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -96) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head got nxt jk how ag eof) ->
  0 <= got -> 0 < r -> got + r <= len -> len <= got + r -> len < 2 ^ 31 -> 0 <= outp < 2 ^ 63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
               ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                             s10 s11 t3' t4' t5' t6')
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (head (got + r) outp jk how ag eof)
               /\ stk usegs m' lo (bv_unsigned sp)
               /\ munch [(A, A + 136)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR (wz PC_GFG_READ_RET) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz A) (wz r) a1 a2 a3 a4 a5 a6 a7
             P (wz len) (wz outp) (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_READ_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FRL FRF STK LO1 SP63 GH HG HR HGL HGL' HL HO MI. unfold PC_GFG_LOAD_RET in FRL.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFG_READ_RET.
  do 2 zs. rewrite (gzl_lts0_pos r) by lia. cbn [negb]. do 4 zs. br_false. do 2 zs.
  do 8 zs. release_frame FRL STK (bv_unsigned sp + -32). zs.
  do 2 zs. br_false. do 3 zs.
  do 4 zs. release_frame FRF STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|]. split; [exact STK|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** read returned 0: eof = 1 (x.have as counted), gz_load returns 0, x.next = out, gz_fetch returns 0; both frames
    popped. *)
Lemma gfg_copy_eof : forall (have nxt jk how ag eof len : Z) (P : word) (j jl : list byte)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -96) (frl jl s5 s4 s3 s2) ->
  rw_cells usegs m (bv_unsigned sp + -32) (frf j s1 s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -96) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt jk how ag eof) ->
  0 <= outp < 2 ^ 63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
               ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                             s10 s11 t3' t4' t5' t6')
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (head have outp jk how ag 1)
               /\ stk usegs m' lo (bv_unsigned sp)
               /\ munch [(A, A + 136)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR (wz PC_GFG_READ_RET) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz A) (wz 0) a1 a2 a3 a4 a5 a6 a7
             P (wz len) (wz outp) (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_READ_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FRL FRF STK LO1 SP63 GH HO MI. unfold PC_GFG_LOAD_RET in FRL.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFG_READ_RET.
  do 2 zs. br_true. zs. br_false. do 4 zs.
  do 8 zs. release_frame FRL STK (bv_unsigned sp + -32). zs.
  do 2 zs. br_false. do 3 zs.
  do 4 zs. release_frame FRF STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|]. split; [exact STK|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** read returned -1 (musl's wrapper) with errno [e] in its cell [P] (s2), [e] not EAGAIN: to strerror(e); nothing
    stored (RLoad's [gzl_err]). *)
Lemma gfg_copy_err : forall (len P e : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m P [C4 (wz e)] -> 0 < P -> P + 4 < 2 ^ 63 -> 0 < e < 4096 -> e <> 11 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists a1',
               ms' = MS (mkR (wz PC_GFG_STRERR_RET) sp gp tp t0 t1 t2 (wz A) (wz A) (wz e) a1' a2 a3 a4 a5 a6 a7
                             (wz P) (wz len) (wz outp) (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GFG_STRERROR) fc None m (seg_rom usegs))
    (MS (mkR (wz PC_GFG_READ_RET) sp gp tp t0 t1 t2 (wz A) (wz A) (wz (-1)) a1 a2 a3 a4 a5 a6 a7 (wz P) (wz len)
             (wz outp) (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_READ_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros C HP0 HP63 He He11 MI. unfold PC_GFG_READ_RET, PC_GFG_STRERR_RET, GFG_STRERROR.
  eapply gzl_err; eassumption.
Qed.

(** strerror returned the text: gz_error(state, -1, text) (RLoad's [gzl_err_strerr]). *)
Lemma gfg_err_strerr : forall (M : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (mkR (wz PC_GFG_GZERR_RET) sp gp tp t0 t1 t2 s0 s1 s0 (wz (-1)) (wz M)
                                       a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                  F (wz GFG_GZERROR) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_STRERR_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros MI. unfold PC_GFG_STRERR_RET, PC_GFG_GZERR_RET, GFG_GZERROR.
  eapply gzl_err_strerr; eassumption.
Qed.

(** gz_error returned: gz_load returns -1 (its frame popped), to gz_fetch's return with a1 = -1 ([sp] is gz_fetch's
    at its entry). *)
Lemma gfg_err_ret : forall (jl : list byte)
    (ra' sp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -96) (frl jl s5 s4 s3 s2) ->
  stk usegs m lo (bv_unsigned sp + -96) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0' t1' t2' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               ms' = MS (RF (wz PC_GFG_LOAD_RET) (wz (bv_unsigned sp + -32)) t0' t1' t2' (wz (-1)) (wz (-1)) a2' a3' a4'
                            a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz PC_GFT_RET) fc None m (seg_rom usegs)
               /\ stk usegs m lo (bv_unsigned sp + -32))
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6)
        F (wz PC_GFG_GZERR_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FRL STK LO1 SP63 MI. unfold PC_GFG_LOAD_RET in FRL. unfold PC_GFG_GZERR_RET, PC_GFT_RET.
  zs. do 8 zs. release_frame FRL STK (bv_unsigned sp + -32). zs.
  do 2 zs. br_true.
  apply evt_done. do 13 eexists. split; [reflexivity| exact STK].
Qed.

End FetchG.
