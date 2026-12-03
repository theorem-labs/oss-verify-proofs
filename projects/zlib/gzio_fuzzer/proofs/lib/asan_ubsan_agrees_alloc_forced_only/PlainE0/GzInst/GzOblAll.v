(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence HaltsAllowed.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzObl GzOblRead GzOblLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require GzLibP GzOpenP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
Import ListNotations.
Open Scope Z_scope.

Section Open.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation gops := (ggops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
                                gm_i_init2 gm_i_inflate gm_i_reset gm_i_end).
Local Notation stack_of := (gzio_stack_of gm_cs gm_xs).

(** The machine side's open work at the instance. *)
Record gm_open : Prop := {
  op_snprintf1 : GzOpenP.snprintf1_cspec gm_cs gaddr genv gframe;
  op_snprintf3 : GzLibP.snprintf3_cspec gm_cs gaddr genv gframe;
  op_gzclose_w : gzclose_w_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                   gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok;
  op_gzflush : gzflush_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                 gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok;
  op_gzputc : gzputc_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok;
  op_gzsetparams : gzsetparams_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout
                     gm_i_tin gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok;
  op_gzputs : gzputs_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok;
  op_gzfwrite : gzfwrite_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                  gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok;
  op_case11 : case_stmt gops ghops gfuel gaddr (gzio_gz_stack gm_cs gm_xs) gm_zrd gm_zri gm_d_tin gm_d_tout
                gm_i_tin gm_i_tout gm_dblocks gm_iblocks genv gframe gclient 11 }.

(** GzTop's record at the instance, from the open list. *)
Theorem gm_obligations_of_open : gm_open -> gm_obligations vsnprintf gfuel.
Proof.
  intros [S1 S3 CW FL PC SP PS FW C11]. constructor.
  all: first [ exact FL | exact PC | exact SP | exact PS | exact FW | exact C11
             | exact gm_ob_zrd_keep | exact gm_ob_zri_keep
             | eapply gm_ob_gztell | eapply gm_ob_gzeof | eapply gm_ob_gzbuffer | eapply gm_ob_gzerror
             | eapply gm_ob_gzoffset
             | eapply gm_ob_gzclearerr | eapply gm_ob_gzrewind | eapply gm_ob_gzseek
             | eapply gm_ob_gzopen | eapply gm_ob_gzclose
             | eapply gm_ob_gzread | eapply gm_ob_gzfread | eapply gm_ob_gzgetc | eapply gm_ob_gzgetc_
             | eapply gm_ob_gzdirect | eapply gm_ob_gzungetc | eapply gm_ob_gzgets ].
  all: first [ exact S1 | exact S3 | exact CW | eapply gm_gz_error ].
  all: first [ exact S1 | exact S3 ].
Qed.

End Open.

(** The issued row at the instance, from the machine side's open list (every ceiling and run draw), the model
    side's HRUN and the named initial-fs premise NAME_OK (GzHalts' hypotheses). *)
Definition gzio_halts_plain_open (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat) :=
  fun (OPEN : forall (CE__ : Ceiling) (RN__ : RunRnd), gm_open vsnprintf gfuel) HRUN NAME_OK =>
    gzio_halts_plain_gm vsnprintf gfuel (fun CE__ RN__ => gm_obligations_of_open vsnprintf gfuel (OPEN CE__ RN__))
      HRUN NAME_OK.
