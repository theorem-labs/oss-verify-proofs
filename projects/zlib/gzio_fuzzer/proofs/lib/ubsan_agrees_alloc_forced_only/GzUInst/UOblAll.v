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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UGzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UEnv UMem UStackTable UBudgets UZri.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require UObl UOblRead UOblLib UOblC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUC3 Require UBrSnprintf.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section All.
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
(** inflate's models (IInstance's: eq_refl at the U models) *)
Hypothesis GINIT : i_init2 = IInstance.gi_init2_of g_malloc.
Hypothesis GEND : forall i, i_end i = IInstance.gi_end_of g_free i.
(** inflateReset's model keeps the handle (UOblRead's GRESET: zlib 1.4's gz_look resets a 'G' handle). *)
Hypothesis GRESET : forall i, i_reset i = i.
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

(** A premise of a U9 obligation lemma: this section's, U6's two snprintf contracts, or U9's own gz_error / gzclose_w. *)
Local Ltac ua :=
  first [ eassumption
        | exact UBrSnprintf.br_snprintf1_ucs | exact UBrSnprintf.br_snprintf3_ucs
        | solve [eapply UOblLib.uob_gz_error; ua]
        | solve [eapply UOblC.uob_gzclose_w; ua] ].

Lemma ua_gzopen : gzopen_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks
  genv gframe.
Proof. eapply UOblLib.uob_gzopen; ua. Qed.

Lemma ua_gzclose : gzclose_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok rd_eof.
Proof. eapply UOblC.uob_gzclose_all; ua. Qed.

Lemma ua_zri_keep : zri_keep_law usegs gaddr zriU iblocks.
Proof. exact UObl.uob_zri_keep. Qed.

Lemma ua_gztell : gztell_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks
  genv gframe.
Proof. eapply UObl.uob_gztell; ua. Qed.

Lemma ua_gzeof : gzeof_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks
  genv gframe.
Proof. eapply UObl.uob_gzeof; ua. Qed.

Lemma ua_gzoffset : gzoffset_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe.
Proof. eapply UObl.uob_gzoffset; ua. Qed.

Lemma ua_gzclearerr : gzclearerr_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe.
Proof. eapply UObl.uob_gzclearerr; ua. Qed.

Lemma ua_gzrewind : gzrewind_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe.
Proof. eapply UObl.uob_gzrewind; ua. Qed.

Lemma ua_gzflush : gzflush_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok.
Proof. eapply UOblC.uob_gzflush; ua. Qed.

Lemma ua_gzputc : gzputc_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok.
Proof. eapply UOblC.uob_gzputc; ua. Qed.

Lemma ua_gzsetparams : gzsetparams_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout
  dblocks iblocks genv gframe wr_ok.
Proof. eapply UOblC.uob_gzsetparams; ua. Qed.

Lemma ua_gzputs : gzputs_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok.
Proof. eapply UOblC.uob_gzputs; ua. Qed.

Lemma ua_gzfwrite : gzfwrite_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok.
Proof. eapply UOblC.uob_gzfwrite; ua. Qed.

Lemma ua_gzbuffer : gzbuffer_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe.
Proof. eapply UObl.uob_gzbuffer; ua. Qed.

Lemma ua_gzseek : gzseek_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks
  genv gframe.
Proof. eapply UObl.uob_gzseek; ua. Qed.

(** At [aclient gclient]: UBSan checks errnum's alignment (GzU/UGzLeaf.gzerror_ok_u). *)
Lemma ua_gzerror : gzerror_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks
  genv gframe (UGzLeaf.aclient gclient).
Proof. eapply UObl.uob_gzerror; ua. Qed.

Lemma ua_gzgetc : gzgetc_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe rd_eof.
Proof. eapply UOblRead.uob_gzgetc; ua. Qed.

Lemma ua_gzgetc_ : gzgetc__stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe rd_eof.
Proof. eapply UOblRead.uob_gzgetc_; ua. Qed.

Lemma ua_gzdirect : gzdirect_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe rd_eof.
Proof. eapply UOblRead.uob_gzdirect; ua. Qed.

Lemma ua_gzungetc : gzungetc_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe rd_eof.
Proof. eapply UOblRead.uob_gzungetc; ua. Qed.

Lemma ua_gzread : gzread_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe gclient rd_eof.
Proof. eapply UOblRead.uob_gzread; ua. Qed.

Lemma ua_gzgets : gzgets_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe gclient rd_eof.
Proof. eapply UOblRead.uob_gzgets; ua. Qed.

Lemma ua_gzfread : gzfread_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe gclient rd_eof.
Proof. eapply UOblRead.uob_gzfread; ua. Qed.

End All.
