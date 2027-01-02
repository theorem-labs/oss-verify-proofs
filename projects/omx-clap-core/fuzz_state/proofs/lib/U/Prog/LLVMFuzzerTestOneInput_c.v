(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: module names: Contract and 8 other modules in place of removed files with the same code; AllocSlots and 18 other modules in place of removed files that only loaded them. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.Reusable Require Import YK11 YK0o YK0s YK15 YM06 YP09.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.Reusable Require Import YO0i YO0f YO0d YO05 YO0p YO0j YO0m YO0l YO0n
  YO0k YO0o YO09.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.Reusable Require Import YL01 YL00 YL0g YI06 YI16 YI14.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.Reusable Require Import YM05 YL0i.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.U Require Import FrameAPI.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib Require Import Contract AllocSlots.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.U.Prog Require Import Ledger GIInit.
Local Open Scope Z_scope.

Definition FUZZ_STATE_ENTRY : Z := 0x13388.
Definition FUZZ_STATE_STK : Z := SLOT_STACK.

Section K.
Context {fx : YK11.FPState} {rc : YM05.RunCeil} {LS : lib_shape}.
Variable B : malloc_syms.
Variable API : AllocAPI B.
Context {SH : sink_head} {SK : sink_syms}.

Definition fuzz_state_slot_contract (empty : Z) : Prop :=
  forall (j : nat) (ra : Z), (j < 4)%nat -> ra mod 2 = 0 ->
    lib_contract_g B API omx_G frame_RELRO (omx_GI B) j FUZZ_STATE_ENTRY ra empty FUZZ_STATE_STK.

End K.
