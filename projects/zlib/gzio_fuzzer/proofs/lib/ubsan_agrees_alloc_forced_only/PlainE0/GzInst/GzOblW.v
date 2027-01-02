(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzMem GzBridgesF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzBridgesMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzObl GzOblRead GzOblLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDA Require Br_qz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require DInstance DSpecsI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzW Require DInit2Spec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require GzLibP GzInit GzComp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzP Require GzZero.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require GzWriteP.
Import ListNotations.
Open Scope Z_scope.

Section Laws.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** GzEnv's [law_frame_local], out of [g_env_laws] (the deflate bridges take it alone). *)
Lemma gm_frame_local : law_frame_local psegs genv gframe.
Proof. destruct g_env_laws as (_ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.

End Laws.

(** [gm_rhyp], plus what the write chain and the deflate bridges take: GzOblLib's single env laws, the local
    frame and write-fd laws, alignment and positive owned blocks, the zrd flag's weakening, [dinvq] of a fresh
    deflate state, the instance's pcs and model functions (by computation), and the callee bridges. *)
Ltac gm_whyp :=
  first [ gm_rhyp | gm_law | exact gm_frame_local | exact g_wr_frame | exact g_owned_align | exact g_owned_pos
        | exact (DInstance.zrdf_weak _ _) | exact Br_qz.dinvq_init
        | solve [eapply g_malloc_spec; gm_num] | solve [eapply g_free_spec; gm_num] | solve [eapply g_fresh_spec]
        | solve [eapply br_write_ok; gm_num] | solve [eapply br_memset] | solve [eapply br_memcpy]
        | lazymatch goal with |- _ = _ => solve [vm_compute; reflexivity] end
        (* gz_comp / gz_zero / gz_write store errno before each write (GzP/GzErrno14):
           its two cell laws at [genv], proved in GzOblRead *)
        | exact g_errno_cell | exact g_errno_write ].

Section Write.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation gops := (ggops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
                                gm_i_init2 gm_i_inflate gm_i_reset gm_i_end).
Local Notation stack_of := (gzio_stack_of gm_cs gm_xs).

(** snprintf's "%s%s%s" contract at the instance (GzC3.BrSnprintf.br_snprintf3), for gz_error. *)
Hypothesis HSNP3 : GzLibP.snprintf3_cspec gm_cs gaddr genv gframe.

Local Ltac gm_err := solve [eapply gm_gz_error; exact HSNP3].

Lemma gm_gz_init : gz_init_stmt psegs gops gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin gm_i_tout
                     gm_dblocks gm_iblocks genv gframe.
Proof.
  eapply GzInit.gz_init_ok with (cstack_of := gm_cs).
  all: first [ gm_whyp | gm_err
             | solve [eapply DInit2Spec.dinit2_spec_ok with (cstack_of := gm_cs); gm_whyp] ].
Qed.

Lemma gm_gz_comp2 : gz_comp_stmt2 psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                      gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof.
  eapply GzComp.gz_comp_ok2 with (cstack_of := gm_cs).
  all: first [ gm_whyp | gm_err | exact gm_gz_init
             | solve [eapply DSpecsI.deflate_spec_i with (cstack_of := gm_cs); gm_whyp]
             | solve [eapply DSpecsI.dreset_spec_i with (cstack_of := gm_cs); gm_whyp] ].
Qed.

Lemma gm_gz_comp : gz_comp_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                     gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof. apply gz_comp_stmt2_weak. exact gm_gz_comp2. Qed.

Lemma gm_gz_zero : gz_zero_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                     gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof.
  eapply GzZero.gz_zero_ok with (cstack_of := gm_cs).
  all: first [ gm_whyp | exact gm_gz_init | exact gm_gz_comp2 ].
Qed.

Lemma gm_gz_write : gz_write_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                      gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof.
  eapply GzWriteP.gz_write_ok with (cstack_of := gm_cs).
  all: first [ gm_whyp | exact gm_gz_init | exact gm_gz_comp2 | exact gm_gz_zero ].
Qed.

End Write.
