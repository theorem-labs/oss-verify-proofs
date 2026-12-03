(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzSkW10 to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/ABytes.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzSkW4 GzSkW8.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.

 
Lemma sys_lseek_ok_any_e : forall s e e2 fd off wh r e' s',
  SysState.sys_lseek s e fd off wh = (r, e', s') -> r <> -1 -> SysState.sys_lseek s e2 fd off wh = (r, e2, s') /\ e' = e.
Proof.
  intros s e e2 fd off wh r e' s'. unfold SysState.sys_lseek.
  destruct (SysState.tick s SysState.K_LSEEK) as [en s1]. cbv zeta.
  destruct (SysState.desc_of s1 fd) as [dd|]; [| intros H; injection H as <- _ _; tauto].
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c eqn:?
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x eqn:?
         end;
  intros H; injection H as H1 H2 H3; subst; intros HN; first [exfalso; apply HN; reflexivity | split; reflexivity].
Qed.

 
Lemma lseek_cur_ok_call : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : SysState.sysS) (e r : Z) (s' : SysState.sysS) (fd off lo : Z),
  tramp_sys_lseek_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sys_lseek ->
  sys_cells psegsS AddrPS.d_fabsent m s -> rw_cells psegsS m (errno_addr tp) [C4 (Z_to_bv 64 e)] ->
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - LSEEK_DEPTH ->
  a0 = Z_to_bv 64 fd -> -2^31 <= fd < 2^31 -> a1 = Z_to_bv 64 off -> -2^63 <= off < 2^63 -> a2 = Z_to_bv 64 1 ->
  mem_inv psegsS m ->
  errno_addr tp + 4 <= bv_unsigned sp - LSEEK_DEPTH \/ bv_unsigned sp <= errno_addr tp ->
  SYS_END AddrPS.d_fabsent <= bv_unsigned sp - LSEEK_DEPTH \/ bv_unsigned sp <= PLAN_TAB AddrPS.d_fabsent ->
  SYS_END AddrPS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrPS.d_fabsent ->
  164 <= bv_unsigned tp ->
  SysState.sys_lseek s e fd off SysState.SEEK_CUR = (r, e, s') -> r <> -1 ->
  evt psegsS (fun ms => exists e2, Z_to_bv 64 e2 = Z_to_bv 64 e /\
                 tramp_sys_lseek_post psegsS AddrPS.d_fabsent ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r e2 s' ms)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_tramp_sys_lseek) fc None m (seg_rom psegsS)).
Proof.
  intros until lo. intros LS SC ERR ST LO E0 FD E1 OFF E2 MI SP1 SP2 SP3 TP HL HR.
  pose proof (LS ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s
                (Z_to_bv 64 e) fd off 1 lo SC ERR ST LO E0 FD E1 OFF E2 ltac:(lia) MI SP1 SP2 SP3 TP) as H.
  destruct (sys_lseek_ok_any_e s e (bv_unsigned (Z_to_bv 64 e)) fd off SysState.SEEK_CUR r e s' HL HR) as [HL2 _].
  rewrite HL2 in H. eapply evt_cut; [exact H|]. intros ms Hms.
  apply evt_done. exists (bv_unsigned (Z_to_bv 64 e)). split; [| exact Hms].
  rewrite (unsigned_lit_wrap e). apply Z_to_bv_mod64.
Qed.

 
Lemma rw_cells_C4C4_merge : forall m A x y,
  rw_cells psegsS m A [C4 x; C4 y] -> rw_cells psegsS m A [CB 8 (le4 x ++ le4 y)].
Proof.
  intros m A x y H. pose proof (rw_cells_merge psegsS m A [] [C4 x; C4 y] [] H) as H'.
  cbn [app cells_size csize Nat.add cells_bytes cbytes] in H'. rewrite app_nil_r in H'. exact H'.
Qed.

Lemma rw_cells_C8_zero_split : forall m A,
  rw_cells psegsS m A [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m A [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)].
Proof.
  intros m A [[Hwf Hb] Hw]. split; [split|].
  - cbn. repeat split; reflexivity.
  - exact Hb.
  - exact Hw.
Qed.
