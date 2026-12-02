(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells Mem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UCallees UGzLibP UGzFlush UGzPutc UGzPuts UGzFwrite UGzCloseW
  UGzSetparams.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UEnv UMem UStackTable UBudgets UZri.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require UBridgesF UBridgesStr UBridgesC1 UOblLib UOblW.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** A budget fact at [ucs] / [uxs], by computation (UObl's). *)
Local Ltac ub_num := first [ apply Z.leb_le; vm_compute; reflexivity
                           | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity ].

Section Api.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Context {DS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (gptr + Z).
Variable i_inflate : gptr -> list Z -> Z -> M GSt (gptr * Z * list Z * Z * option (list Z)).
Variable i_reset : gptr -> gptr.
Variable i_end : gptr -> M GSt Z.
Hypothesis GEND : forall i, i_end i = IInstance.gi_end_of g_free i.
Variable gfuel : nat.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variables (d_tin d_tout : DS -> Z).
Variable dblocks : DS -> list (gptr * Z).
Hypothesis ZRD_KEEP : zrd_keep_law usegs gaddr zrd dblocks.
Hypothesis ZRD_FRAME : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (dblocks d)) ->
  zrd b m' S d.
Hypothesis ZRD_WEAK : zrd_weak_law zrd.

Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).
Local Notation stack_of := (gzio_stack_of_u ucs uxs).
Local Notation iblocks := IInstance.iblocks.
Local Notation i_tin := IInstance.i_tin.
Local Notation i_tout := IInstance.i_tout.

Hypothesis DINIT : dinit2_spec usegs gops gzio_callee_pc_u ucs gaddr zrd d_tin d_tout dblocks genv gframe.
Hypothesis DEFL : deflate_spec usegs gops gzio_callee_pc_u ucs gaddr zrd d_tin d_tout dblocks genv gframe.
Hypothesis DRESET : dreset_spec usegs gops gzio_callee_pc_u ucs gaddr zrd d_tin d_tout dblocks genv gframe.
Hypothesis DEND : dend_spec usegs gops gzio_callee_pc_u ucs gaddr zrd dblocks genv gframe.
Hypothesis DPARAMS : dparams_spec usegs gops gzio_callee_pc_u ucs gaddr zrd d_tin d_tout dblocks genv gframe.
(** snprintf3 at usegs [U6 Part A]. *)
Hypothesis HSNP3 : UGzLibP.snprintf3_cspec ucs gaddr genv gframe.

Lemma uc_gz_error2 : gz_error_stmt2 usegs gops gzio_pc_u stack_of gaddr genv gframe.
Proof.
  eapply UGzLibP.gz_error_ok2 with (cstack_of := ucs);
    first [ solve [intros; reflexivity] | exact g_env_laws | exact g_owned_align | exact g_owned_slack | exact HSNP3
          | solve [eapply g_free_spec; ub_num] | solve [eapply g_malloc_spec; ub_num]
          | solve [eapply UBridgesStr.br_strlen] | solve [ub_num] ].
Qed.

Lemma uc_gz_error : gz_error_stmt usegs gops gzio_pc_u stack_of gaddr genv gframe.
Proof. apply gz_error_stmt2_weak. exact uc_gz_error2. Qed.

(** UOblW's contracts at this section's terms. *)
Lemma uc_init : gz_init_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks
  genv gframe.
Proof. eapply UOblW.uob_init; eassumption. Qed.
Lemma uc_comp : gz_comp_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok.
Proof. eapply UOblW.uob_comp; eassumption. Qed.
Lemma uc_comp2 : gz_comp_stmt2 usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok.
Proof. eapply UOblW.uob_comp2; eassumption. Qed.
Lemma uc_zero : gz_zero_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok.
Proof. eapply UOblW.uob_zero; eassumption. Qed.
Lemma uc_write : gz_write_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok.
Proof. eapply UOblW.uob_write; eassumption. Qed.

(** A section hypothesis of a U write API walk, at the instance. *)
Ltac uc_hyp :=
  first [ solve [intros; reflexivity]
        | exact g_env_laws | exact g_client_laws | exact g_heap_below | exact g_wr_frame | exact g_owned_align
        | exact g_owned_slack | exact g_mem_inv | exact g_client_sep | exact g_client_sp | exact g_sp_bound
        | exact ZRD_FRAME | exact zriU_frame | exact ZRD_KEEP | exact zriU_keep | exact ZRD_WEAK
        | exact DEND | exact DPARAMS | exact uc_gz_error2 | exact uc_gz_error
        | exact uc_init | exact uc_comp | exact uc_comp2 | exact uc_zero | exact uc_write
        | solve [eapply g_free_spec; ub_num] | solve [eapply g_malloc_spec; ub_num]
        | solve [eapply UBridgesStr.br_strlen]
        | solve [unfold UGzCloseW.close_wr_spec; eapply UBridgesC1.br_close_wr; ub_num]
        | solve [ub_num] ].

Lemma uob_gzflush : gzflush_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok.
Proof. eapply UGzFlush.gzflush_ok. all: uc_hyp. Qed.

Lemma uob_gzputc : gzputc_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok.
Proof. eapply UGzPutc.gzputc_ok_u. all: uc_hyp. Qed.

Lemma uob_gzputs : gzputs_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok.
Proof. eapply UGzPuts.gzputs_ok_u with (cstack_of := ucs). all: uc_hyp. Qed.

Lemma uob_gzfwrite : gzfwrite_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok.
Proof. eapply UGzFwrite.gzfwrite_ok. all: uc_hyp. Qed.

Lemma uob_gzclose_w : gzclose_w_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout
  dblocks iblocks genv gframe wr_ok.
Proof. eapply UGzCloseW.gzclose_w_ok with (cstack_of := ucs). all: uc_hyp. Qed.

Lemma uob_gzsetparams : gzsetparams_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout
  dblocks iblocks genv gframe wr_ok.
Proof. eapply UGzSetparams.gzsetparams_ok with (cstack_of := ucs). all: uc_hyp. Qed.

(** gzclose whole: UOblLib's with this write arm. *)
Lemma uob_gzclose_all : gzclose_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout
  dblocks iblocks genv gframe wr_ok rd_eof.
Proof.
  eapply UOblLib.uob_gzclose; first [ eassumption | exact uob_gzclose_w ].
Qed.

End Api.
