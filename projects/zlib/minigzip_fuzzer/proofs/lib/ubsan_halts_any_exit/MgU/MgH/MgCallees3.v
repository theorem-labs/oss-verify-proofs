(** * MgH.MgCallees3 — minigzip S2 (       ): the callees LLVMFuzzerTestOneInput adds to MgCallees' / MgCallees2',
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    as calls at the gz layer's env (genvW), stated here so the walk does not wait on their bridges.

    - fopen(P, "w") with P in rodata (IN_NAME; the mode literal "w" at 0x1070c): MgCallees2's [mgc_fopen_w] post,
      the path read from rodata as [mgc_fopen_r] reads it;
    - bcmp(P1, P2, n) on two byte runs: 0 exactly when they are equal (not a model step: the model's [massert]
      compares the lists). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fclose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Definition STR_W : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x4b4)%Z).              (* "w" *)

Section MgC3.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable errno_is : mem -> Z -> Prop.
Variables stk_fopen stk_bcmp : Z.

(** fopen(P, "w") at the sealed name, the path in rodata: a fresh write FILE (its block now owned; the lock word -1
    or 0, the FILE 8-aligned as malloc returns it), or NULL with errno [e]. *)
Definition mgc_fopen_w_ro : Prop :=
  forall (path : list Z) (P : Z) (s0 : GSt),
  zlen path < 32 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_fopen) stk_fopen [] (mg_fopen (sealZ path) true) (OFL_IV ++ ERRNO_IV) []
    (fun r => match r with inl f => mf_blk f | inr _ => [] end)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       s = s0 /\ ro_str P path /\ ro_slack P path /\ a0 = wz P /\ a1 = wz STR_W /\ ofl_cells m 0)
    (fun r s' m' a0' =>
       match r with
       | inl f => a0' = wz (mf_addr f) /\ mf_wr f = true /\ mf_buf f = [] /\ 3 <= mf_fd f < 2 ^ 31
                  /\ rblock_range (mf_addr f) FILE_BLOCK /\ ofl_cells m' (mf_addr f) /\ mf_addr f mod 8 = 0
                  /\ exists lk, (lk = -1 \/ lk = 0) /\ wfile_st m' (mf_addr f) (mf_fd f) lk []
       | inr e => a0' = wz 0 /\ errno_is m' e /\ ofl_cells m' 0
       end).

(** bcmp(P1, P2, n) on two byte runs of length n: 0 exactly when they are equal.  No effect on the model. *)
Definition mgc_bcmp : Prop :=
  forall (P1 P2 : Z) (bs1 bs2 : list byte) (s0 : GSt),
  length bs1 = length bs2 ->
  call_contract usegs genvW gframeW (symaddr Symbols.Ubsan.s_bcmp) stk_bcmp [] (mret tt) [] [] (fun _ => [])
    (fun c s m sp a0 a1 a2 _ _ _ _ _ =>
       s = s0 /\ bytes_at usegs m P1 bs1 /\ bytes_at usegs m P2 bs2
       /\ 0 < P1 /\ P1 + Z.of_nat (length bs1) < 2 ^ 63 /\ 0 < P2 /\ P2 + Z.of_nat (length bs2) < 2 ^ 63
       /\ a0 = wz P1 /\ a1 = wz P2 /\ a2 = wz (Z.of_nat (length bs1)))
    (fun _ s' m' a0' => exists r, a0' = wz r /\ (r = 0 <-> bs1 = bs2)).

End MgC3.
