(** * MgH.MgFuzzOk — minigzip S2 seam (       , 2026-11-03): the harness call's contract as the adapter's
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
    target_run takes it ([fuzz_one_mg_stmt]): MgTop's [top_ok] at the bridges' instance, stated out (the stacks the
    bridges fix, [gm_strerrorW], [gr_opsMg vsnprintf]), and [fuzz_one_mg_ok] from MgAll's [top_all], its two
    message hypotheses discharged by        's msg_short r2 ([msw_ok], [msr_ok]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge Ceiling Frame ITreeLeaf MonadX.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prelim Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd Layout Stdio_iface Printf_stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import F_snprintf_sn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MallocP Require Import RMallocRep RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzContractsE GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzEnv GzEnvW GzModelsRS GzModelsRSW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg GzOpenMg GzOpsMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgS Require Import FileCells Fdopen Fwrite Fclose Fread Ferror Fopen Perror
  Unlink.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgEnvKit MgCallees MgCallees2 MgCallees3 MgFrame
  MgFc MgFu MgTop MgAll.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Fz.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation G := (gzst gptr GDS GISR).

(** The two message facts (MgGzc's and MgGzu's named hypotheses). *)
Definition msw_stmt : Prop := forall (s : GSt) (m : mem) (file : Z) (g : G),
  wpre psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file (Some g) ->
  g_mode g = GZ_WRITE -> msg_okZ g.
Definition msr_stmt : Prop := forall g : G, api_okG (Some g) -> g_mode g = GZ_READ -> msg_okZ g.

(** Both from        's msg_short r2 (                     59bb0c97): [msg_ok] carries [msg_short_m (g_msg g)],
    which is [msg_okZ g]; a write handle holds it through [wr_api] or [werr], a read handle through [er_rd]. *)
Lemma msw_ok : msw_stmt.
Proof.
  intros s m file g [[_ Hapi] | [_ Hw]] Hmode.
  - destruct (Hapi g eq_refl) as (_ & Hwr & _). destruct (Hwr Hmode) as (_ & _ & _ & Hmo & _). exact (proj2 Hmo).
  - destruct (Hw g eq_refl) as [(_ & _ & _ & Hmo & _) _]. exact (proj2 Hmo).
Qed.

Lemma msr_ok : msr_stmt.
Proof.
  intros g Hapi Hmode. destruct (Hapi g eq_refl) as (_ & _ & Her).
  destruct (Her Hmode) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmo & _). exact (proj2 Hmo).
Qed.

(** LLVMFuzzerTestOneInput (0x16aec) refines [mg_fuzz_one]: [top_ok] at the instance. *)
Definition fuzz_one_mg_stmt : Prop :=
  forall (d : list Z) (Pd : Z) (c : gcl) (s : GSt) (m : mem) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  genvW c s m [] sp tp lo ->
  top_room FPRINTF_DEPTH FREAD_STACK FERROR_STACK FCLOSE_STACK SNP_DEPTH 0 FOPEN_STACK PERROR_DEPTH UNLINK_STACK 0
    lo (bv_unsigned sp - 16464) ->
  bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ofl_cells m 0 -> stderr_wfileE m -> tid_cell m ->
  Forall (fun x => 0 <= x < 256) d -> top_data c (bv_unsigned sp) lo Pd d -> bytes_at psegs m Pd (to_bytes d) ->
  gclientW c s sp Pd (zlen d) ->
  a0 = wz Pd -> a1 = wz (zlen d) ->
  implM psegs (mg_fuzz_one (gr_opsMg vsnprintf) gfuel gm_strerrorW d) s
    (top_post c s m (bv_unsigned sp) lo ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr Symbols.Plain.s_LLVMFuzzerTestOneInput)) fc None m (seg_rom psegs)).

Theorem fuzz_one_mg_ok : fuzz_one_mg_stmt.
Proof. exact (top_all vsnprintf gfuel msw_ok msr_ok). Qed.

End Fz.
