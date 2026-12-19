(** * MgU.GzR.RReadG — gz_read (zlib 1.4 gzread.c) on minigzip_fuzzer's UBSan image MU: the machine segments of
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
      the copy loop's direct arms (RE-WALKED for zlib 1.4 by       , 2026-11-12; the 1.3.1 text was        's,
      H-ubsan U5 (a), 2026-11-04).

    With [out] empty, not at the end ([eof = 0] or input pending), [how <> LOOK] and [n >= 2 size] (n stored at
    sp + 12 as in MgU.GzR.RRead):
    - [grmg_to_copy] ([how = COPY]): gz_load(state, buf, n, &n) (out of line under UBSan: MgU.GzR.RLoad); after it,
      [grc_ret]: a1 = n (what it read), to the progress update with gz_load's result as the flag (1.4: the bytes
      read count even on a failure);
    - [grmg_to_gzip_a] (any other how: n stored) then [grmg_to_gzip_b] (next_out = buf, avail_out = n,
      gz_decomp(state)); after it, [grz_ret_a] (a1 = x.have, x.have = 0) then [grz_ret_b] (n = a1 stored, to the
      progress update with gz_decomp's result as the flag). The n store is its own segment each time, so the P level
      moves [env] across it apart from the head's writes.
    The state is the 136-byte head of [GzRel.gz_head] at [A] and the z_stream's public part at [A + 136]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_GRC_RET : Z := (symaddr (Symbols.Ubsan.s_gz_read + 0x17c)%Z).        (* return from gz_load (COPY) *)
Definition PC_GRZ_PRE : Z := (symaddr (Symbols.Ubsan.s_gz_read + 0x194)%Z).        (* the GZIP arm: next_out = buf *)
Definition PC_GRZ_RET : Z := (symaddr (Symbols.Ubsan.s_gz_read + 0x1a4)%Z).        (* return from gz_decomp (GZIP) *)
Definition PC_GRZ_N : Z := (symaddr (Symbols.Ubsan.s_gz_read + 0x1ac)%Z).          (* n = x.have, x.have = 0 done: n's store *)
Definition GZ_DECOMP_G : Z := (symaddr Symbols.Ubsan.s_gz_decomp).

Section ReadG.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct how start level strategy reset seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti to : Z) (zp1 zp2 : list byte).

Local Notation hd have nxt pos eof past skip err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).
Local Notation zpub ain no ao := (zs_head ni ain ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.

(** The register file in gz_read's loop (RRead's): s0 = state, s1 = [got], s2 = [len] left, s3 = [buf], s4 = -1,
    s5 = 2^32 - 1, s6 = 1. *)
Local Notation LR ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6 :=
  (mkR ra' sp gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7 (wz len) (wz buf) (wz (-1)) (wz 4294967295)
       (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6).

(** [out] empty, not at the end, [how = COPY], [n >= 2 size]: n stored, gz_load(state, buf, n, sp + 12). *)
Lemma grmg_to_copy : forall (len buf got nxt pos eof past skip err ain no ao : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd 0 nxt pos eof past skip err) -> rw_cells usegs m (A + 136) (zpub ain no ao) ->
  (eof = 0 \/ ain <> 0) -> how = 1 ->
  - 2^31 <= eof < 2^31 -> 0 <= ain < 2^31 -> 0 <= size < 2^30 -> 2 * size <= len < 2^31 -> 0 < len ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (LR (wz PC_GRC_RET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz buf) (wz len)
                            (wz (bv_unsigned sp + -68)) a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_LOAD) fc None m' (seg_rom usegs)
               /\ grd_framek m' sp ra s0 s1 s2 s3 s4 s5 s6 len
               /\ munch [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] LO1 SP63 GH ZP HE HW HEr HAr HS HL HL0 MI.
  pose proof (munch_refl [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRC_RET, GZ_LOAD. do 2 zs. br_true. do 3 zs. br_true.
  destruct (Z.eq_dec eof 0) as [E0|E0];
    [subst eof; do 2 zs; br_true
    | destruct HE as [HE|HE]; [contradiction|]; do 2 zs; br_false; do 2 zs; br_false].
  all: do 2 zs; br_false.
  all: do 4 zs; rewrite ?grd_swrap_shl1 by lia; br_true.
  all: zs; br_false.
  all: do 4 zs.
  all: rewrite ?(Z.mod_small len 4294967296) by lia.
  all: apply evt_done; do 12 eexists; split; [reflexivity|].
  all: split; [eexists; exact FR|]; split; [exact MU|]; split; [exact WM| eassumption].
Qed.

(** gz_load returned [r] (0 or -1) with [k] bytes read (in n): a1 = k, to the progress update, the flag a0 = r. *)
Lemma grc_ret : forall (len buf got k r : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_framek m sp ra s0 s1 s2 s3 s4 s5 s6 k -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  0 <= k < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (LR (wz PC_GRC_RET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz r) (wz k)
                                     a2 a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz PC_GRP) fc None m (seg_rom usegs))
    (MS (LR (wz PC_GRC_RET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRC_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] LO1 SP63 HK MI.
  unfold PC_GRC_RET, PC_GRP. do 2 zs.
  apply evt_done. reflexivity.
Qed.

(** [out] empty, not at the end, [how] neither LOOK nor COPY, [n >= 2 size]: n stored, at the GZIP arm. *)
Lemma grmg_to_gzip_a : forall (len buf got nxt pos eof past skip err ain no ao : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd 0 nxt pos eof past skip err) -> rw_cells usegs m (A + 136) (zpub ain no ao) ->
  (eof = 0 \/ ain <> 0) -> how <> 0 -> how <> 1 ->
  - 2^31 <= eof < 2^31 -> 0 <= ain < 2^31 -> - 2^31 <= how < 2^31 -> 0 <= size < 2^30 -> 2 * size <= len < 2^31 ->
  0 < len -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a1' a2' a3' m',
               ms' = MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz len) a1' a2' a3' a4 a5 a6 a7 len buf got
                            s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GRZ_PRE) fc None m' (seg_rom usegs)
               /\ grd_framek m' sp ra s0 s1 s2 s3 s4 s5 s6 len
               /\ munch [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] LO1 SP63 GH ZP HE HW0 HW1 HEr HAr HWr HS HL HL0 MI.
  pose proof (munch_refl [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRZ_PRE. do 2 zs. br_true. do 3 zs. br_true.
  destruct (Z.eq_dec eof 0) as [E0|E0];
    [subst eof; do 2 zs; br_true
    | destruct HE as [HE|HE]; [contradiction|]; do 2 zs; br_false; do 2 zs; br_false].
  all: do 2 zs; br_false.
  all: do 4 zs; rewrite ?grd_swrap_shl1 by lia; br_true.
  all: zs; br_true.
  all: apply evt_done; do 4 eexists; split; [reflexivity|].
  all: split; [eexists; exact FR|]; split; [exact MU|]; split; [exact WM| eassumption].
Qed.

(** The GZIP arm: next_out = buf, avail_out = n, gz_decomp(state). *)
Lemma grmg_to_gzip_b : forall (len buf got have nxt pos eof past skip err ain no ao : Z)
    (ra' sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> rw_cells usegs m (A + 136) (zpub ain no ao) ->
  0 < len < 2^31 -> 0 <= buf < 2^64 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists m',
               ms' = MS (LR (wz PC_GRZ_RET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7
                            len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_DECOMP_G) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (hd have nxt pos eof past skip err)
               /\ rw_cells usegs m' (A + 136) (zpub ain buf len)
               /\ munch [(A + 136, A + 184)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz len) a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRZ_PRE) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP HL HB MI.
  pose proof (munch_refl [(A + 136, A + 184)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRZ_PRE, PC_GRZ_RET, GZ_DECOMP_G. do 4 zs.
  apply evt_done. eexists. split; [reflexivity|].
  split; [unfold gz_head; exact GH|]. split; [unfold zs_head; exact ZP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_decomp returned [r]: a1 = x.have, x.have = 0; at n's store. *)
Lemma grz_ret_a : forall (len buf got r have nxt pos eof past skip err : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> 0 <= have < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists m',
               ms' = MS (LR (wz PC_GRZ_RET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz r) (wz have)
                            a2 a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GRZ_N) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (hd 0 nxt pos eof past skip err)
               /\ munch [(A, A + 136)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (LR (wz PC_GRZ_RET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRZ_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH HH MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRZ_RET, PC_GRZ_N. do 2 zs.
  apply evt_done. eexists. split; [reflexivity|].
  split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** n = a1 stored: to the progress update, the flag a0 = gz_decomp's result. *)
Lemma grz_ret_b : forall (len buf got r k k0 : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_framek m sp ra s0 s1 s2 s3 s4 s5 s6 k0 -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  0 <= k < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists m',
               ms' = MS (LR (wz PC_GRZ_RET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz r) (wz k)
                            a2 a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GRP) fc None m' (seg_rom usegs)
               /\ grd_framek m' sp ra s0 s1 s2 s3 s4 s5 s6 k
               /\ munch [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (LR (wz PC_GRZ_RET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz r) (wz k) a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRZ_N) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] LO1 SP63 HK MI.
  pose proof (munch_refl [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold PC_GRZ_N, PC_GRP. do 2 zs.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

End ReadG.
