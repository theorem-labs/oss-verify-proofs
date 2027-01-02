(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: module names: Contract and 4 other modules in place of removed files with the same code; Reusable.YK0s and 17 other modules in place of removed files that only loaded them. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib.Reusable Require Import YK11 YK0o YK0s YK15 YM06 YP09.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib.Reusable Require Import YO0i YO0f YO0d YO05 YO0p YO0j YO0m YO0l
  YO0n YO0k YO0o YO09.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib.Reusable Require Import YM05 YL0i.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib Require Import Contract.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib Require Import MemNorm.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib.Lib Require Mem.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib.U.Prog Require Import Ledger.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib Require Import SlotAgree.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib.U.Prog Require Import AgCf fuzz_malloc_c.
Import ListNotations.
Local Open Scope Z_scope.

(* The cut-free (agreement) twin of fuzz_malloc_contract (fuzz_malloc_c.v): SRcf in place of SR and the agreement
   room (AgCf.room_ag) in place of room_slots at the request, else unchanged. *)
Section K.
Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Variable B : malloc_syms.
Variable API : AllocAPI B.
Let segs := ms_segs B.
Let MR := aa_MR API.

Definition fuzz_malloc_contract_cf : Prop :=
  forall L A regs mem md n b Lam peak cnt fail,
    call_pre_k B MR (ALLOC_STACK + 32) L A regs mem md ->
    getr regs 10 = Z_to_bv 64 n -> 0 <= n ->
    ledger B L A mem Lam peak cnt fail ->
    ro_agree segs mem ->
    res_ok_slots A b -> room_ag b (n + 16) ->
    SRcf B (mkCfg (mkst regs (Z_to_bv 64 FUZZ_MALLOC) mem (seg_rom segs)) md)
      (fun c' => exists L' A' regs' mem' md' res,
         c' = mkCfg (mkst regs' (getr regs 1) mem' (seg_rom segs)) md' /\
         ro_agree segs mem' /\ guard_kept B mem mem' /\
         (st_init_done A = true -> st_init_done A' = true) /\
         (st_init_done A' = false -> forall i, 0 <= i < 8 -> mbyte segs mem' (ms_libc B + 8 + i) = mbyte segs mem (ms_libc B + 8 + i)) /\
         call_post_k B MR (ALLOC_STACK + 32) L A regs mem md (alloc_writes res) L' A' regs' mem' md' /\
         (length (st_regions A) <= length (st_regions A'))%nat /\
         getr regs' 10 = Z_to_bv 64 res /\
         res_ok_slots A' (sb_malloc b (n + 16)) /\
         keeps B L A mem mem' 0 /\ ublocks_kept L A A' (0, 0) /\
         ( (cnt = fail /\ res = 0 /\ L' = L /\ A' = A /\ md' = md /\ res_ok_slots A' b /\
            writes_only B (fun a => alloc_statics a \/ bv_unsigned (getr regs 2) - (ALLOC_STACK + 32) <= a < bv_unsigned (getr regs 2)) mem mem' /\
            blocks L' A' = blocks L A /\
            ledger B L' A' mem' Lam peak ((cnt + 1) mod 2 ^ 64) (2 ^ 64 - 1))
         \/ (cnt <> fail /\ res <> 0 /\ res mod 16 = 0 /\
            (forall i, 0 <= i < n + 16 -> ~ alloc_statics (res - 16 + i)) /\
            (forall i, 0 <= i < n + 16 -> ~ in_img B (res - 16 + i)) /\ ~ In res (map fst Lam) /\
            (exists b1 b2, blocks L' A' = b1 ++ (res - 16, n + 16) :: b2 /\ blocks L A = b1 ++ b2) /\
            ledger B L' A' mem' ((res, n) :: Lam) (Z.max peak (lsum Lam + n)) ((cnt + 1) mod 2 ^ 64) fail) )).

End K.
