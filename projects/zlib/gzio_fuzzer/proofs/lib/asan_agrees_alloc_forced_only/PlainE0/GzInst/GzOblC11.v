(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioHarness GzStackTable HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require HarnessCase11.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzObl GzOblRead GzOblLib GzOblW GzOblC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzPf80 PMemmove BrVsnprintf.
(* E0's editions of the 1.4 printf walks, over E0's GzC3/GzPrintf (as BrVsnprintf) *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require PGzPrintf PGzVprintf PGzVacate.
Import ListNotations.
Open Scope Z_scope.

Section C11.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable gfuel : nat.

Local Notation vsn := (gvs_of F_fpglue.FPP_gz).
Local Notation gops := (ggops gm_strerror vsn gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
                                gm_i_init2 gm_i_inflate gm_i_reset gm_i_end).
Local Notation stack_of := (gzio_stack_of gm_cs gm_xs).

(** The harness's five texts at [gvs_of FPP_gz]: each exists, and none is longer than 80 bytes. *)
Lemma gm_pf_some : HarnessCase11.pf_some gops.
Proof.
  unfold HarnessCase11.pf_some, SN_TEXT_MAX.
  split; [intros v _; destruct (GzPf80.gvs_d v) as (o & E & L); exists o; split; [exact E | lia]|].
  split; [intros b Hb; destruct (GzPf80.gvs_f b Hb) as (o & E & L); exists o; split; [exact E | lia]|].
  split; [intros c _; destruct (GzPf80.gvs_c c) as (o & E & L); exists o; split; [exact E | lia]|].
  split; [intros s Hs _; destruct (GzPf80.gvs_s s Hs) as (o & E & L); exists o; split; [exact E | lia]|].
  intros s Hs _; destruct (GzPf80.gvs_text s Hs) as (o & E & L); exists o; split; [exact E | lia].
Qed.

(** gzvprintf_ok's section hypotheses at the instance. *)
Local Ltac gm_vp :=
  first [ solve [eapply BrVsnprintf.br_vsn_call; [intros; reflexivity | intros; reflexivity | gm_num]]
        | gm_whyp
        | solve [eapply gm_gz_init; exact gm_snprintf3]
        | solve [eapply gm_gz_zero; exact gm_snprintf3]
        | solve [eapply gm_gz_comp2; exact gm_snprintf3]
        | solve [eapply PMemmove.mmv_call_ok; gm_whyp]
        | solve [gm_num] ].

(** gzvprintf's second vacate is a call to gz_vacate (GzC3/PGzVacate), whose stack
    budget is the table's [sk_gz_vacate]; gz_vacate calls gz_comp. *)
Lemma gm_gz_vacate : PGzVacate.gz_vacate_stmt gops gfuel gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin gm_i_tout
                       gm_dblocks gm_iblocks genv gframe wr_ok (sk_gz_vacate gm_cs gm_xs).
Proof.
  eapply PGzVacate.gz_vacate_ok with (client := gclient) (stack_of := stack_of).
  all: first [ gm_vp | solve [unfold sk_gz_vacate; apply fr_call; in_tac] ].
Qed.

Lemma gm_gzvprintf : gzvprintf_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof.
  eapply PGzVprintf.gzvprintf_ok with (client := gclient) (vsn_stk := gm_xs XVsnprintf)
                                      (vac_stk := sk_gz_vacate gm_cs gm_xs).
  all: first [ gm_vp | exact gm_gz_vacate | solve [pose proof (lb_sk_gz_vacate gm_cs gm_xs); lia]
             (* zlib 1.4: gzvprintf takes gz_error's strong form (GzOblLib.gm_gz_error2) *)
             | solve [eapply gm_gz_error2; exact gm_snprintf3] ].
Qed.

Lemma gm_gzprintf : gzprintf_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                      gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof.
  eapply PGzPrintf.gzprintf_ok with (client := gclient).
  all: first [ exact gm_gzvprintf | gm_whyp | solve [gm_num] ].
Qed.

(** Harness case 11 at the instance (GzTop's [ob_case11]). *)
Lemma gm_case11 : case_stmt gops ghops gfuel gaddr (gzio_gz_stack gm_cs gm_xs) gm_zrd gm_zri gm_d_tin gm_d_tout
                    gm_i_tin gm_i_tout gm_dblocks gm_iblocks genv gframe gclient 11.
Proof.
  pose proof (gzio_STK gm_cs gm_xs) as STK. pose proof g_env_laws as LAWS.
  pose proof g_fclient as L_fclient. pose proof g_csub as L_csub.
  pose proof (gzops_bind gm_strerror vsn gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2
                gm_i_inflate gm_i_reset gm_i_end) as GBIND.
  pose proof (gzops_ret gm_strerror vsn gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2
                gm_i_inflate gm_i_reset gm_i_end) as GRET.
  pose proof (g_vla_open_spec gm_strerror vsn gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2
                gm_i_inflate gm_i_reset gm_i_end emit_out) as VLA_OPEN.
  pose proof (g_vla_close_spec gm_strerror vsn gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2
                gm_i_inflate gm_i_reset gm_i_end emit_out) as VLA_CLOSE.
  pose proof g_wr_env as L_wr_env.
  pose proof gm_gzprintf as GZPRINTF. pose proof gm_pf_some as PFS.
  eapply HarnessCase11.case11 with (wr_ok := wr_ok) (stack_of := stack_of); try eassumption.
  - exact gm_ob_zrd_keep.
  - exact gm_ob_zri_keep.
Qed.

(** GzOblC's open list, closed at [gvs_of FPP_gz]. *)
Theorem gm_open_c_inst : gm_open_c vsn gfuel.
Proof. constructor. exact gm_case11. Qed.

End C11.
