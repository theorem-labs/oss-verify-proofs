(* SPDX-License-Identifier: MIT *)
(** * GzBW.PGzputcAE — two of gzputc's 1.4 walks with the head's err left open

    [PGzputcB.gzputc_wtozero] and [PGzputcB.gzputc_wto494] take the head with err = 0.  At 1.4 gzputc reaches
    them right after gz_error(state, Z_OK, NULL), whose contract ([GzLibContractsB.gz_error_stmtA], [err_result])
    leaves err at Z_OK or Z_MEM_ERROR.  The two walks read no err, so these are the same texts with err any value
    (the proofs are the ASan text's, word for word).  GzBW/PGzputcOkB uses them. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB WalkB KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import PGzputcB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The compress_fuzzer proof's store and shadow-load hooks (as GzBW/PGzputcB). *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Section BodyE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (have nxt fd path want inp outp direct how start eof past level strategy reset skip msg : Z).
Variables (pad0 pad1 : list byte).

Local Notation hd pos mode size seek err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** [PGzputcB.gzputc_wtozero] with err any value. *)
Lemma gzputc_wtozeroE : forall (Σ : rts RT) (pos size seek err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd pos GZ_WRITE size seek err) -> skip <> 0 -> 0 <= skip < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word, ms' =
      MS (mkR (wz GPC_RAZ) sp gp tp t0 t1 t2 s0 s1 (wz A) a1' a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB)
              s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz GPC_GZZ) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GPC_RAE) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hsk0 Hsk MI.
  unfold GPC_RAE, GPC_RAZ, GPC_GZZ. unfold gz_head, GZ_WRITE in GH.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep.
  zstep. brf K2.
  1: (exfalso; apply Hsk0; try rewrite Z.mod_small in K2 by lia; lia).
  zstep. zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** [PGzputcB.gzputc_wto494] with err any value. *)
Lemma gzputc_wto494E : forall (Σ : rts RT) (pos size seek err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd pos GZ_WRITE size seek err) -> skip = 0 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' a1' : word, ms' =
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
              t3 t4 t5 t6)
         F (wz GPC_P494) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GPC_RAE) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hsk MI.
  unfold GPC_RAE, GPC_P494. unfold gz_head, GZ_WRITE in GH. rewrite Hsk in GH.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep.
  zstep. first [if_lit | if_true].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

End BodyE.
