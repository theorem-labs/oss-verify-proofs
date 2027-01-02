(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: copied from lib/Reusable/YL0p.v. *)
(* Modified by Theorem Labs, 2026-11: copied from proofs/libreac/fuzz_scene/lib/Reusable/YL0p_cfw.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (usage_hyp_cf, cannot_open_hyp_cf and read_error_hyp_cf over the launch input ProcInput and the mmap base, with the valid_launch and entry_launch_ok_va premises). *)
(* Modified by Theorem Labs, 2026-12: module names: Reusable.YP02 and 3 other modules in place of removed files with the same code; Reusable.YK0h and 16 other modules in place of removed files that only loaded them. *)
(* Modified by Theorem Labs, 2026-12: module name: Reusable.YK0p in place of the removed U.Reusable.YK0p, which had the
   same code without with_fds_channel_reader. *)
From OSSVerify.Proofs.reac_repacer.fuzz_uci.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.reac_repacer.fuzz_uci.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK0n YM06
  YM02 YP0m YP0e YP09 YP02 YP0l YP0k YP08 YO05 YM05 YO0d YK0p.
From OSSVerify.Proofs.reac_repacer.fuzz_uci.lib.U.Reusable Require Import YP0n YP06 YP03 YP0f YP04 YN3v YH00 YH01
  YH03 YN3e YL0k YH02 YL0p.
From OSSVerify.Proofs.reac_repacer.fuzz_uci.lib.U Require Import SlotAgree.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope bv_scope.
Open Scope Z_scope.
Section a. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Definition usage_hyp_cf : Prop :=
forall sp inp mbase brk tid rnd ms model,
valid_sp sp -> valid_argv (in_argv inp) -> valid_envp (in_envp inp) -> valid_launch inp -> entry_launch_ok_va Sv48 (mkEntry sp brk mbase rnd) inp ->
entry_stack_fits sp (in_argv inp) (in_envp inp) -> (length (in_argv inp) <> 2)%nat ->
st_ok src0segs (E_main sp inp tid rnd) (add_cond ss_main_f (mkAC BC_NE (SOff 3 0) (SLit 2))) ms ->
runs_at (bv_unsigned sp) (ms_mem ms) (runs_main false sp inp rnd) ->
m_halted model = None -> m_vm_lazy model = [] -> fdchan (Z_to_bv 64 2) (Z_to_bv 64 2) model ->
crealizes src0_msyms (mkCfg ms model) (diag (msg_usage (nth 0 (in_argv inp) [])) (m_fs model)).
Definition cannot_open_hyp_cf : Prop :=
forall sp inp mbase brk a0 path tid rnd regs mem model e,
in_argv inp = [a0; path] ->
valid_sp sp -> valid_argv [a0; path] -> valid_envp (in_envp inp) -> valid_launch inp -> entry_launch_ok_va Sv48 (mkEntry sp brk mbase rnd) inp ->
entry_stack_fits sp [a0; path] (in_envp inp) ->
0 < bv_unsigned tid < 4194304 ->
regs_ok (E_main sp inp tid rnd) (ss_regs ss_open) regs ->
mem_ok src0segs (E_main sp inp tid rnd) mem (ss_mem ss_open) ->
facts_ok (E_main sp inp tid rnd) (ss_facts ss_open) ->
runs_at (bv_unsigned sp) mem (runs_main true sp inp rnd) ->
m_halted model = None -> m_vm_lazy model = [] -> fdchan (Z_to_bv 64 2) (Z_to_bv 64 2) model ->
0 < e < 4096 ->
crealizes src0_msyms
(mkCfg (mkst (regupd regs 10%bv (errno_ret e)) (v_addi (Z_to_bv 64 (ss_pc ss_open)) 4) mem (seg_rom src0segs)) model)
(diag (msg_cannot_open path) (m_fs model)).
Definition read_error_hyp_cf : Prop :=
forall sp inp mbase brk a0 path tid rnd (E : env) ms model,
in_argv inp = [a0; path] ->
valid_sp sp -> valid_argv [a0; path] -> valid_envp (in_envp inp) -> valid_launch inp -> entry_launch_ok_va Sv48 (mkEntry sp brk mbase rnd) inp ->
entry_stack_fits sp [a0; path] (in_envp inp) ->
0 < bv_unsigned tid < 4194304 ->
Z.of_nat (length path) <= 60 ->
env_agree 10 (E_main sp inp tid rnd) E ->
st_ok src0segs E ss_rderr ms ->
runs_at (bv_unsigned sp) (ms_mem ms) (runs_main true sp inp rnd) ->
m_halted model = None -> m_vm_lazy model = [] -> fdchan (Z_to_bv 64 2) (Z_to_bv 64 2) model ->
crealizes src0_msyms (mkCfg ms model) (diag (msg_read_error path) (m_fs model)).
End a.
