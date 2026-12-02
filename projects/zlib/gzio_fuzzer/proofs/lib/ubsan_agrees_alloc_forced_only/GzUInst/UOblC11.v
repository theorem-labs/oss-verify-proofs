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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UGzVprintf UGzPrintf UGzVacateS UGzVacate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UEnv UMem UStackTable UBudgets UZri.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require UOblW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUC3 Require UBrSnprintf UBrVsnprintf UPMemmove.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** A budget fact at [ucs] / [uxs], by computation (UObl's). *)
Local Ltac ub_num := first [ apply Z.leb_le; vm_compute; reflexivity
                           | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity ].

Section C11.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Context {DS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
(** the instance's vsnprintf is U6's printf model *)
Hypothesis HVS : forall fmt args, vsnprintf fmt args = gvs_of F_fpglue.FPP_gz fmt args.
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (gptr + Z).
Variable i_inflate : gptr -> list Z -> Z -> M GSt (gptr * Z * list Z * Z * option (list Z)).
Variable i_reset : gptr -> gptr.
Variable i_end : gptr -> M GSt Z.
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

(** vsnprintf's and memmove's calls at the instance (U6). *)
Lemma uc11_vsn : UGzVprintf.vsn_call_u gops gaddr genv gframe (uxs XVsnprintf).
Proof. eapply UBrVsnprintf.br_vsn_call_u; first [ exact HVS | intros; reflexivity | ub_num ]. Qed.

Lemma uc11_mmv : UGzVprintf.mmv_call_u gops gaddr genv gframe (uxs XMemmove).
Proof. eapply UPMemmove.mmv_call_u_ok; first [ intros; reflexivity | exact g_env_laws ]. Qed.

(** gz_error at the instance, the write walks' form (UOblW, under snprintf3 at usegs). *)
Lemma uc11_err2 : gz_error_stmt2 usegs gops gzio_pc_u stack_of gaddr genv gframe.
Proof. eapply UOblW.uw_gz_error2. exact UBrSnprintf.br_snprintf3_ucs. Qed.

(** zlib 1.4: gz_vacate's contract at the instance (GzU/UGzVacate), at UStackTable's budget. *)
Lemma uc11_vac : UGzVacateS.gz_vacate_stmt_u gops gfuel gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks genv gframe
  wr_ok (sk_Gz_vacate_u ucs uxs).
Proof.
  eapply UGzVacate.gz_vacate_ok_u.
  all: first [ solve [intros; reflexivity] | exact g_env_laws | exact g_owned_align | exact ZRD_FRAME | exact zriU_frame
             | exact g_wr_frame
             | solve [eapply UOblW.uob_comp2; first [eassumption | exact UBrSnprintf.br_snprintf3_ucs]]
             | solve [ub_num] ].
Qed.

(** A premise of U2's gzvprintf / gzprintf walks at the instance. *)
Local Ltac c11 :=
  first [ solve [intros; reflexivity]
        | exact g_env_laws | exact g_owned_align | exact ZRD_FRAME | exact zriU_frame | exact ZRD_KEEP
        | exact zriU_keep | exact g_wr_frame | exact uc11_vsn | exact uc11_mmv | exact uc11_err2 | exact uc11_vac
        | solve [eapply UOblW.uob_init; first [eassumption | exact UBrSnprintf.br_snprintf3_ucs]]
        | solve [eapply UOblW.uob_zero; first [eassumption | exact UBrSnprintf.br_snprintf3_ucs]]
        | solve [eapply UOblW.uob_comp2; first [eassumption | exact UBrSnprintf.br_snprintf3_ucs]]
        | solve [ub_num] | eassumption ].

Lemma uob_gzvprintf : gzvprintf_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout
  dblocks iblocks genv gframe wr_ok.
Proof.
  eapply UGzVprintf.gzvprintf_ok_u with (vsn_stk := uxs XVsnprintf) (mmv_stk := uxs XMemmove)
                                      (vac_stk := sk_Gz_vacate_u ucs uxs).
  all: c11.
Qed.

Lemma uob_gzprintf : gzprintf_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout
  dblocks iblocks genv gframe wr_ok.
Proof. eapply UGzPrintf.gzprintf_ok_u. all: first [ exact uob_gzvprintf | c11 ]. Qed.

End C11.
