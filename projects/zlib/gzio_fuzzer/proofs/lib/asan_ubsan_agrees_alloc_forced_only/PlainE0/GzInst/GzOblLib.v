(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzBridgesO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzBridgesF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzBridgesStr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzObl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzI Require IBridge ILight.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require GzLibP GzOpenP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzP Require GzCloseP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzR Require PCloseR.
Import ListNotations.
Open Scope Z_scope.

(** GzEnv's laws one by one (IBridge and PCloseR take them separately). *)
Ltac gm_law := first [ exact g_mem_inv | exact g_stk | exact g_stack_sep | exact g_perm | exact g_own_write
                     | exact g_push | exact g_pop | exact g_frame_trans | exact g_frame_mono | exact g_frame_above
                     | exact g_heap_below | exact g_heap_img | exact g_lo_img | exact g_sp_bound | exact g_relro
                     | exact g_rd_frame ].

Section Lib.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation gops := (ggops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
                                gm_i_init2 gm_i_inflate gm_i_reset gm_i_end).
Local Notation stack_of := (gzio_stack_of gm_cs gm_xs).

(** snprintf's two callee contracts at the instance (GzC3.BrSnprintf.br_snprintf1 / br_snprintf3 at [gm_cs]). *)
Hypothesis HSNP1 : GzOpenP.snprintf1_cspec gm_cs gaddr genv gframe.
Hypothesis HSNP3 : GzLibP.snprintf3_cspec gm_cs gaddr genv gframe.

(** gz_error, both forms. *)
Lemma gm_gz_error2 : gz_error_stmt2 psegs gops gzio_pc stack_of gaddr genv gframe.
Proof.
  eapply GzLibP.gz_error_ok2 with (cstack_of := gm_cs).
  all: first [ gm_hyp | exact HSNP3 | exact (br_strlen gm_cs) ].
Qed.

Lemma gm_gz_error : gz_error_stmt psegs gops gzio_pc stack_of gaddr genv gframe.
Proof. apply gz_error_stmt2_weak. exact gm_gz_error2. Qed.

(** gzopen (OBL's [ob_gzopen]). *)
Lemma gm_ob_gzopen : gzopen_stmt psegs gops gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe.
Proof.
  eapply GzOpenP.gzopen_ok with (cstack_of := gm_cs).
  all: first [ gm_hyp | exact HSNP1 | exact (br_strlen gm_cs) | exact g_heap_below
             | solve [eapply br_open; gm_num] ].
Qed.

(** gzclose's read arm. *)
Lemma gm_gzclose_r : gzclose_r_stmt psegs gops gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof.
  eapply PCloseR.gzclose_r_ok with (cstack_of := gm_cs) (end_stack := gm_cs CInflateEnd)
                                  (close_stack := gm_cs CClose).
  all: first [ gm_hyp | gm_law | exact gm_gz_error2
             | solve [eapply br_close_rd; gm_num]
             | solve [unfold gm_zri; eapply ILight.iend_spec_L; eapply IBridge.iend_spec_ok with (cstack_of := gm_cs);
                      first [ gm_hyp | gm_law | solve [intros; reflexivity] | reflexivity | split; gm_num | gm_num ]]
             | intros c s m O sp tp lo E; split; [exact (g_lo_img _ _ _ _ _ _ _ E)|];
               pose proof (g_sp_bound _ _ _ _ _ _ _ E); lia ].
Qed.

(** gzclose (OBL's [ob_gzclose]), its write arm assumed. *)
Hypothesis HCLOSE_W : gzclose_w_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                        gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.

Lemma gm_ob_gzclose : gzclose_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                        gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok rd_eof.
Proof.
  eapply GzCloseP.gzclose_ok.
  all: first [ gm_hyp | exact gm_gzclose_r | exact HCLOSE_W ].
Qed.

End Lib.
