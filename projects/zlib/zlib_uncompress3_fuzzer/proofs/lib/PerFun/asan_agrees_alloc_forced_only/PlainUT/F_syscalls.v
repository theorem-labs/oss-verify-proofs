(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_syscalls.v (lines 1-279), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 12 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/Step.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the contracts of the system-call functions come from the walks of
   zshared/SysPShared.v; the text after these lines is now that of
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_syscalls.v, sha256
   336b233535e994a80623729904d8bebd6c75b99b83706a8cefc43540e56a6610,
   moved to the UBSan build (each address is this build's, as a name of Symbols.Ubsan or as a number; the module paths
   Plain are PlainUT, and PlainU0 for the image). *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/F_syscalls.v, SHA-256
   f8ab0dd6a8691ae8f026fe63a5a1d2491fb5d07dfb8e85673d0bccdf668abff6; addresses, sizes and names are this target's; the
   end of the image is a variable or a field, not a number; without its lists of instruction words, which have a file of
   their own; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/F_syscalls.v, SHA-256
   68403178d8f9c59d89c76680c88ef6046add787045de7c057f1878efc7d1fbd6; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac ITree Nodes
  SysStepAndMonadX.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
    SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SysPShared
  SymPlainAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition got_ssp := 0x22f80%Z.
Definition ssp_guard := Symbols.Ubsan.s___stack_chk_guard.

(** The build's facts: the code lists of the eight functions that the walks of zshared/SysPShared.v step, at this
    build's addresses, and the box of got_ssp and ssp_guard, closed by boolean computation. *)
Lemma sys_code_sret : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.Ubsan.s___syscall_ret
  (P9CodeAnd13More.SysPSharedCode.__syscall_ret_items Symbols.Ubsan.s____errno_location).
Proof. apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma sys_code_read : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.Ubsan.s_read
  (P9CodeAnd13More.SysPSharedCode.read_items Symbols.Ubsan.s___syscall_cp Symbols.Ubsan.s___syscall_ret).
Proof. apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma sys_code_close : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.Ubsan.s_close
  (P9CodeAnd13More.SysPSharedCode.close_items Symbols.Ubsan.s___aio_close Symbols.Ubsan.s___syscall_cp
    Symbols.Ubsan.s___syscall_ret).
Proof. apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma sys_code_open : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.Ubsan.s_open
  (P9CodeAnd13More.SysPSharedCode.open_items got_ssp Symbols.Ubsan.s___syscall_cp Symbols.Ubsan.s___syscall_ret
     Symbols.Ubsan.s___stack_chk_fail_local).
Proof. apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma sys_code_scp : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.Ubsan.s___syscall_cp
  (P9CodeAnd13More.SysPSharedCode.syscall_cp_items Symbols.Ubsan.s___syscall_cp_c).
Proof. apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma sys_code_sccp : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.Ubsan.s___syscall_cp_c
  P9CodeAnd13More.SysPSharedCode.sccp_items.
Proof. apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma sys_code_errl : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.Ubsan.s____errno_location
  P9CodeAnd13More.SysPSharedCode.errno_location_items.
Proof. apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma sys_code_aioc : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.Ubsan.s___aio_close
  P9CodeAnd13More.SysPSharedCode.aio_close_items.
Proof. apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma sys_box : (0x10000 <= got_ssp /\ got_ssp + 0x1000 <= (Symbols.Ubsan.Seg.top + 0x1000))%Z
  /\ (0x10000 <= ssp_guard /\ ssp_guard + 0x1000 <= (Symbols.Ubsan.Seg.top + 0x1000))%Z /\ (got_ssp + 0x8 <=
    ssp_guard)%Z
  /\ (0 <= 0x10000 /\ 0x10000 + ((Symbols.Ubsan.Seg.top + 0x1000) - 0x10000) <= 0x7fff8000)%Z /\ (0x10000 +
    ((Symbols.Ubsan.Seg.top + 0x1000) -
    0x10000) <= 2^64)%Z.
Proof. repeat split; apply Z.leb_le; reflexivity. Qed.
(* The section variables and hypotheses of SysPShared.v's section ZPORT at this build. *)
Local Abbreviation zport X := (X psegs 0x10000%Z (Symbols.Ubsan.Seg.top + 0x1000)%Z Symbols.Ubsan.s___syscall_ret
  Symbols.Ubsan.s_read
  Symbols.Ubsan.s_close Symbols.Ubsan.s_open Symbols.Ubsan.s___syscall_cp Symbols.Ubsan.s___syscall_cp_c
  Symbols.Ubsan.s____errno_location Symbols.Ubsan.s___aio_close Symbols.Ubsan.s___stack_chk_fail_local got_ssp
  ssp_guard (proj1 sys_code_sret) (proj2 sys_code_sret) (proj1 sys_code_read) (proj2 sys_code_read)
  (proj1 sys_code_close) (proj2 sys_code_close) (proj1 sys_code_open) (proj2 sys_code_open) (proj1 sys_code_scp)
  (proj2 sys_code_scp) (proj1 sys_code_sccp) (proj2 sys_code_sccp) (proj1 sys_code_errl) (proj2 sys_code_errl)
  (proj1 sys_code_aioc) (proj2 sys_code_aioc) (proj1 sys_box) (proj1 (proj2 sys_box))
  (proj1 (proj2 (proj2 sys_box))) (proj1 (proj2 (proj2 (proj2 sys_box))))) (only parsing).


Definition sysret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r errv : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (sysret_val r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (errno_addr tp) [C4 (sysret_errno r errv)].

Lemma sysret_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (errv : word) (lo : Z),
  stk psegs m lo (bv_unsigned sp) ->
  rw_cells psegs m (errno_addr tp) [C4 errv] ->
  mem_inv psegs m ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  evt psegs (sysret_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 errv F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.Ubsan.s___syscall_ret) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros ST ERR MI LO SEP TP.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as L0.
  pose proof (bv_unsigned_in_range 64 sp) as RS. pose proof (bv_unsigned_in_range 64 tp) as RT.
  unfold bv_modulus in RS, RT. cbn [Z.of_N] in RS, RT.
  apply (StepFAndExecF.ExecF.evtF_evt psegs SymPlainAnd3More.SymPlain.allF).
  rewrite <- (Z.add_0_r Symbols.Ubsan.s___syscall_ret).
  refine (SysPShared.sysret_spec_s psegs Symbols.Ubsan.s___syscall_ret Symbols.Ubsan.s____errno_location
    (proj1 sys_code_sret) (proj2 sys_code_sret) (proj1 sys_code_errl) (proj2 sys_code_errl)
      SymPlainAnd3More.SymPlain.allF ra sp gp tp
    t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo ST ERR MI LO SEP
    TP _ _); apply SymPlainAnd3More.SymPlain.rng_allF; lia.
Qed.


Definition read_ret (a : read_ans) : word :=
  match a with RdErr _ => Z_to_bv 64 (-1) | RdData bs => Z_to_bv 64 (Z.of_nat (length bs)) end.

Definition read_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (B : Z) (n : nat) (junk : list byte) (errv : word) (lo : Z) (m : word -> option byte)
    (a : read_ans) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (read_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (B, B + Z.of_nat n); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ match a with
       | RdErr e => rw_cells psegs m' B [CB n junk]
                    /\ rw_cells psegs m' (errno_addr tp) [C4 (Z_to_bv 64 e)] /\ (1 <= e <= 4095)%Z
       | RdData bs => rw_cells psegs m' B [CB (length bs) bs; CB (n - length bs) (skipn (length bs) junk)]
                      /\ rw_cells psegs m' (errno_addr tp) [C4 errv] /\ (length bs <= n)%nat
       end.

Lemma read_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd count : Z) (junk : list byte) (errv : word) (lo : Z),
  stk psegs m lo (bv_unsigned sp) ->
  rw_cells psegs m (bv_unsigned a1) [CB (Z.to_nat count) junk] ->
  rw_cells psegs m (errno_addr tp) [C4 errv] ->
  mem_inv psegs m ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 count ->
  (3 <= fd < 2^32)%Z -> (1 <= count <= 16777216)%Z ->
  (bv_unsigned a1 + count <= 2^47)%Z ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a1 + count <= bv_unsigned sp - 16 \/ bv_unsigned sp <= bv_unsigned a1)%Z ->
  (bv_unsigned a1 + count <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a1)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl psegs (at_node psegs) (enode (NRead fd (bv_unsigned a1) count) (dec_read (bv_unsigned a1) count))
       (epost (read_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a1) (Z.to_nat count) junk errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 Symbols.Ubsan.s_read) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros ST DST ERR MI E0 E2 FD CNT CNT2 LO SEP1 SEP2 SEP3 TP.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as L0.
  pose proof (bv_unsigned_in_range 64 sp) as RS. pose proof (bv_unsigned_in_range 64 tp) as RT.
  pose proof (bv_unsigned_in_range 64 a1) as RA.
  unfold bv_modulus in RS, RT, RA. cbn [Z.of_N] in RS, RT, RA.
  rewrite <- (Z.add_0_r Symbols.Ubsan.s_read).
  eapply impl_mono.
  - apply (SymPlainAnd3More.SymPlain.implA_impl_e psegs _ SymPlainAnd3More.SymPlain.allF); [apply
    SymPlainAnd3More.SymPlain.nomap_enode; exact I|].
    refine (zport SysPShared.read_spec SymPlainAnd3More.SymPlain.allF ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5
      s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fd count junk errv lo ST DST ERR MI E0 E2 FD CNT CNT2 LO SEP1 SEP2 SEP3
      TP _ _ _); apply SymPlainAnd3More.SymPlain.rng_allF; lia.
  - intros [|r] ms' H; [exact I|]. destruct H as [R' [_ H]]. exact H.
Qed.


Definition close_ret (a : sret) : word :=
  match a with
  | SVal _ => Z_to_bv 64 0
  | SErr e => if (e =? EINTR)%Z then Z_to_bv 64 0 else Z_to_bv 64 (-1)
  end.
Definition close_errno (a : sret) (errv : word) : word :=
  match a with
  | SVal _ => errv
  | SErr e => if (e =? EINTR)%Z then errv else Z_to_bv 64 e
  end.

Definition close_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (errv : word) (lo : Z) (m : word -> option byte) (a : sret) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (close_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (errno_addr tp) [C4 (close_errno a errv)].

Lemma close_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd : Z) (errv : word) (lo : Z),
  stk psegs m lo (bv_unsigned sp) ->
  rw_cells psegs m (errno_addr tp) [C4 errv] ->
  mem_inv psegs m ->
  a0 = Z_to_bv 64 fd -> (3 <= fd < 2^32)%Z ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl psegs (at_node psegs) (enode (NClose fd) dec_close)
       (epost (close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 Symbols.Ubsan.s_close) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros ST ERR MI E0 FD LO SEP1 TP.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as L0.
  pose proof (bv_unsigned_in_range 64 sp) as RS. pose proof (bv_unsigned_in_range 64 tp) as RT.
  unfold bv_modulus in RS, RT. cbn [Z.of_N] in RS, RT.
  rewrite <- (Z.add_0_r Symbols.Ubsan.s_close).
  eapply impl_mono.
  - apply (SymPlainAnd3More.SymPlain.implA_impl_e psegs _ SymPlainAnd3More.SymPlain.allF); [apply
    SymPlainAnd3More.SymPlain.nomap_enode; exact I|].
    refine (zport SysPShared.close_spec SymPlainAnd3More.SymPlain.allF ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6
      a7 s2 s3 s4 s5
      s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fd errv lo ST ERR MI E0 FD LO SEP1 TP _ _); apply
        SymPlainAnd3More.SymPlain.rng_allF; lia.
  - intros [|r] ms' H; [exact I|]. destruct H as [R' [_ H]]. exact H.
Qed.


Definition open_ret (a : sret) : word :=
  match a with SVal fd => Z_to_bv 64 fd | SErr _ => Z_to_bv 64 (-1) end.
Definition open_errno (a : sret) (errv : word) : word :=
  match a with SVal _ => errv | SErr e => Z_to_bv 64 e end.

Definition open_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P : Z) (path : list byte) (errv canary : word) (lo : Z) (m : word -> option byte) (a : sret) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (open_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 112, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (errno_addr tp) [C4 (open_errno a errv)]
    /\ bytes_at psegs m' P (path ++ [Z_to_bv 8 0])
    /\ rw_cells psegs m' got_ssp [C8 (Z_to_bv 64 ssp_guard)]
    /\ rw_cells psegs m' ssp_guard [C8 canary]
    /\ match a with SVal fd => (3 <= fd <= 4096)%Z | SErr e => (1 <= e <= 4095)%Z end.

Lemma open_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (path : list byte) (errv canary : word) (lo : Z),
  stk psegs m lo (bv_unsigned sp) ->
  bytes_at psegs m (bv_unsigned a0) (path ++ [Z_to_bv 8 0]) ->
  rw_cells psegs m (errno_addr tp) [C4 errv] ->
  rw_cells psegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] ->
  rw_cells psegs m ssp_guard [C8 canary] ->
  mem_inv psegs m ->
  a1 = Z_to_bv 64 0 ->
  ~ In (Z_to_bv 8 0) path ->
  path_has_slash path = false ->
  (lo <= bv_unsigned sp - 112)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a0)%Z ->
  (ssp_guard + 8 <= bv_unsigned sp - 112)%Z ->
  (errno_addr tp + 4 <= ssp_guard \/ ssp_guard + 8 <= errno_addr tp)%Z ->
  (got_ssp + 8 <= errno_addr tp \/ errno_addr tp + 4 <= got_ssp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  (* at_node NOpen's conjunct: the path and its NUL below TASK_SIZE *)
  (bv_unsigned a0 + Z.of_nat (length path) < 0x800000000000)%Z ->
  impl psegs (at_node psegs) (enode (NOpen path) dec_open)
       (epost (open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a0) path errv canary lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 Symbols.Ubsan.s_open) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros ST SRC ERR GOT SSP MI E1 NUL NOSL LO SEP1 SEP2 SEP3 SEP4 SEP5 SEP6 TP TS.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as L0.
  pose proof (bv_unsigned_in_range 64 sp) as RS. pose proof (bv_unsigned_in_range 64 tp) as RT.
  pose proof (bv_unsigned_in_range 64 a0) as RA.
  unfold bv_modulus in RS, RT, RA. cbn [Z.of_N] in RS, RT, RA.
  rewrite <- (Z.add_0_r Symbols.Ubsan.s_open).
  eapply impl_mono.
  - apply (SymPlainAnd3More.SymPlain.implA_impl_e psegs _ SymPlainAnd3More.SymPlain.allF); [apply
    SymPlainAnd3More.SymPlain.nomap_enode; exact I|].
    refine (zport SysPShared.open_spec SymPlainAnd3More.SymPlain.allF ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5
      s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m path errv canary lo ST SRC ERR GOT SSP MI E1 NUL NOSL LO SEP1 SEP2 SEP3
      SEP4 SEP5 SEP6 TP TS _ _ _ (SymPlainAnd3More.SymPlain.rng_allF _ _ (proj1 (proj1 (proj2 (proj2 (proj2 sys_box)))))
      (proj2 (proj2 (proj2 (proj2 sys_box)))))); apply SymPlainAnd3More.SymPlain.rng_allF; lia.
  - intros [|r] ms' H; [exact I|]. destruct H as [R' [_ H]]. exact H.
Qed.
