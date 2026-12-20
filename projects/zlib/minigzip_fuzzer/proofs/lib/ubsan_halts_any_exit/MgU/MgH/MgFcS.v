(*         H-ubsan U4: SHIM = MgH/MgFc.v up to `Section Fc.`, at the UBSan image (                ). *)
(*        2026-11-12 (zlib 1.4): the shim re-made from the plain 1.4 MgH/MgFc of union u6 (S2's h6): ro_slack_dotgz reads its slack off the image. *)
(** * MgH.MgFc — minigzip S2 (       ): file_compress (0x16ab4) refines [mg_file_compress].

    The frame (1072 bytes below the entry sp0, sp2 = sp0 - 1072): junk at sp2, outfile[1024] at sp2 + 16, the saves
    s2 s1 s0 ra at sp0 - 32.  file = IN_NAME in rodata (STR_IN), mode in the caller's frame.  strlen(file) is 24, so
    the name check passes; snprintf writes OUT_NAME into outfile; neither is a model step.  Then fopen(file, "rb")
    (perror and -1 on NULL), gzopen(outfile, mode) (the "can't gzopen" line, fclose and -1 on NULL), gz_compress
    (MgGzc), unlink(file), 0.  The callees are MgCallees' / MgCallees2's shapes (Section hypotheses until their
    bridges land), S1's gzopen (GzOblMg's [grM_gzopen]) and GzBridgesTW's strlen. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge Ceiling Frame ITreeLeaf MonadX.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prelim Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzContractsE GzEnvLaws GzWrite
  GzLib GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzP Require Import GzKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRSW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg GzOpenMg GzOblMg GzOblMgE GzErrMgE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_fwritex.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgEnvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzu.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** What file_compress may change of its caller's kept memory: stderr's FILE, the open-file list head, errno. *)
Definition FC_X0 : list (Z * Z) := MG_STDERR_IV ++ OFL_IV ++ ERRNO_IV.

(** IN_NAME and the literals in rodata. *)
Lemma ro_str_in : ro_str STR_IN IN_NAME.
Proof.
  split; [apply ro_chk_ok; vm_compute; reflexivity|].
  unfold IN_NAME. cbn. repeat constructor; lia.
Qed.

(** The four rodata bytes after IN_NAME's NUL ("w" and its NUL, "in" of "incompatible version"). *)
Lemma ro_slack_in : ro_slack STR_IN IN_NAME.
Proof.
  exists (map (Z_to_bv 8) [119; 0; 105; 110]). split; [apply ro_chk_ok; vm_compute; reflexivity|].
  split; [vm_compute; discriminate|]. split; vm_compute; discriminate.
Qed.

Lemma ro_str_dotgz : ro_str STR_DOTGZ (str ".gz").
Proof. split; [apply ro_chk_ok; vm_compute; reflexivity| cbn; repeat constructor; lia]. Qed.

(** The rodata bytes after ".gz"'s NUL up to the 8-byte boundary. *)
(* zlib 1.4 (      , 2026-11-12): the 1.4 image has ".gz" at another alignment (1.3.1: one byte to the boundary,
   "%" of "%s" at FMT_S), so the slack is read off the image ([MgGzu.rom_take], as MgBridges2's mode strings):
   7 bytes cover any alignment.  The statement is unchanged. *)
Lemma ro_slack_dotgz : ro_slack STR_DOTGZ (str ".gz").
Proof.
  exists (rom_take (STR_DOTGZ + zlen (str ".gz") + 1) 7). split; [apply ro_chk_ok; vm_compute; reflexivity|].
  split; [vm_compute; discriminate|]. split; vm_compute; discriminate.
Qed.

Lemma out_name_eq : IN_NAME ++ str ".gz" = OUT_NAME.
Proof. reflexivity. Qed.

Lemma out_name_bytes : Forall (fun c => 0 < c < 256) OUT_NAME.
Proof. unfold OUT_NAME. cbn. repeat constructor; lia. Qed.
