(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_openBW7 — gz_open's machine stretches on gzio's ASan image, part 7

    The free of the state and gz_open's NULL return (1.4):
    - [goA_w7a]: from the free's call (0x87ccc, a0 = the state) to the free trampoline's entry (back at 0x87cd0);
    - [goA_w7q]: from free(state->path)'s return (0x87cc8, s0 = the state) to free(state)'s entry;
    - [goA_w7z]: from free(state)'s return (0x87cd0) through gz_open's epilogue, returning NULL.
    (1.4 moved the free-path constants here from AW6, which now reads them.) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec Arr ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import PGz_openBW1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition GOA_FREE : Z := 0x87eec.     (* free(state)'s call (AW2's GOA_PLUS) *)
Definition GOA_FREE_RA : Z := 0x87ef0.  (* free(state)'s return *)
Definition GOA_FREE_RQ : Z := 0x87ee8.  (* free(state->path)'s return *)
Definition GOA_FREEF : Z := 0x58a6c.    (* the free trampoline *)

Section W7.
Variables (lo usp P A : Z).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp : word).
Variables (F : bvmap 5 word) (fc : bv 32).

Hypothesis LO : lo <= usp - 176.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

Local Notation fr1 := (goA_fr1 A cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11).

(** At gz_open's return with [a0v], the memory unchanged. *)
Definition goA_retN (a0v : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    ms' = MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 a0v a1 a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
                  cs11 t3 t4 t5 t6)
             F (ret_pc cra) fc None m (seg_rom bsegs).

Lemma goA_w7a : forall (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (m : mem),
  evt bsegs (eq (entry_st (wz GOA_FREE_RA) (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3
                   s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc GOA_FREEF m))
    (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GOA_FREE) fc None m (seg_rom bsegs)).
Proof. intros. unfold GOA_FREE, GOA_FREE_RA, GOA_FREEF, entry_st. zstep. apply evt_done. reflexivity. Qed.

Lemma goA_w7q : forall (ra t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (m : mem),
  evt bsegs (eq (entry_st (wz GOA_FREE_RA) (wz (usp + -176)) gp tp t0 t1 t2 (wz A) s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2
                   s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc GOA_FREEF m))
    (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz A) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GOA_FREE_RQ) fc None m (seg_rom bsegs)).
Proof. intros. unfold GOA_FREE_RQ, GOA_FREE_RA, GOA_FREEF, entry_st. zstep. zstep. apply evt_done. reflexivity. Qed.

Lemma goA_w7z : forall (j0 k8 k16 k24 k32 : list byte)
    (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (m : mem),
  rw_cells bsegs m (usp + -176) (fr1 j0 k8 k16 k24 k32) ->
  evt bsegs (goA_retN (wz 0) m)
    (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GOA_FREE_RA) fc None m (seg_rom bsegs)).
Proof.
  intros j0 k8 k16 k24 k32 ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 m FR.
  unfold GOA_FREE_RA, goA_fr1 in *.
  do 16 zstep.
  try (replace (usp + -176 + 176) with usp by lia).
  apply evt_done. unfold goA_retN. do 14 eexists. reflexivity.
Qed.

End W7.
