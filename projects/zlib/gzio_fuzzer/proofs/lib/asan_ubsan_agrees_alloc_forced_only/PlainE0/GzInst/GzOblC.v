(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzBridgesStr GzBridgesC1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzObl GzOblRead GzOblLib GzOblW GzOblAll.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Br_qz Br_dpq DA_ParamsBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require DP_Stmt DP_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzDP Require DP_Closed.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DSpecsI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require GzLibP GzOpenP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require BrSnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC2W Require PGzFlush.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC2W Require PGzPutc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC2W Require PGzPuts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC2W Require PGzFwrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC2W Require PGzCloseW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC2W Require PGzSetparams.
Import ListNotations.
Open Scope Z_scope.

Section Snp.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma gm_snprintf1 : GzOpenP.snprintf1_cspec gm_cs gaddr genv gframe.
Proof. eapply BrSnprintf.br_snprintf1. gm_num. Qed.

Lemma gm_snprintf3 : GzLibP.snprintf3_cspec gm_cs gaddr genv gframe.
Proof. eapply BrSnprintf.br_snprintf3. gm_num. Qed.

End Snp.

(** deflateParams' path facts at [dinvq] (DP_Bridge's DP_PATH, DP_DINV, DP_STRM, DP_LIVE): DA_ParamsBr's at
    [dinv] (dinvq's first half), Br_dpq's invariant. *)
Ltac gm_dp :=
  first [ exact DP_Closed.deflateParams_g4
        | solve [ let Hq := fresh "Hq" in
                  intros ? ? ? ? Hq ? ? ?; cbv zeta;
                  (* one lemma per conclusion shape: a failed unification here is the expensive part *)
                  lazymatch goal with
                  | |- DP_Stmt.dparams_path4 _ _ _ _ _ =>
                      eapply DA_ParamsBr.dparams_path_intro; first [exact (proj1 Hq) | eassumption]
                  | |- _ /\ _ => eapply DA_ParamsBr.dparams_strm; first [exact (proj1 Hq) | eassumption]
                  | |- _ -> _ => intros ?; eapply DA_ParamsBr.dparams_live; first [exact (proj1 Hq) | eassumption]
                  | |- _ => eapply Br_dpq.dparams_dinvq; eassumption
                  end ] ].

Section C.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation gops := (ggops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
                                gm_i_init2 gm_i_inflate gm_i_reset gm_i_end).
Local Notation stack_of := (gzio_stack_of gm_cs gm_xs).

(** GzOblW's internal write contracts, at snprintf3's contract proved, and the write side's callees. *)
Local Ltac gm_c :=
  lazymatch goal with
  | |- context [PGzCloseW.close_wr_spec] =>
      let O := fresh "O" in let fd := fresh "fd" in let H := fresh "Hfd" in
      intros O fd H; eapply br_close_wr; [gm_num | exact H]
  | |- context [GzDeflCalls.dparams_spec] =>
      eapply DP_Bridge.dparams_spec_inst with (cstack_of := gm_cs); first [gm_dp | gm_whyp]
  | |- context [GzDeflCalls.dend_spec] => eapply DSpecsI.dend_spec_i with (cstack_of := gm_cs); gm_whyp
  | |- context [gz_zero_stmt] => eapply gm_gz_zero; exact gm_snprintf3
  | |- context [gz_comp_stmt] => eapply gm_gz_comp; exact gm_snprintf3
  | |- context [gz_write_stmt] => eapply gm_gz_write; exact gm_snprintf3
  | |- context [gz_error_stmt2] => eapply gm_gz_error2; exact gm_snprintf3
  | |- context [GzLibP.strlen_cspec] => exact (br_strlen gm_cs)
  | _ => gm_whyp
  end.

Lemma gm_ob_gzflush : gzflush_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                        gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof. eapply PGzFlush.gzflush_ok; gm_c. Qed.

Lemma gm_ob_gzputc : gzputc_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof. eapply PGzPutc.gzputc_ok; gm_c. Qed.

Lemma gm_ob_gzputs : gzputs_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof. eapply PGzPuts.gzputs_ok with (cstack_of := gm_cs); gm_c. Qed.

Lemma gm_ob_gzfwrite : gzfwrite_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                         gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof. eapply PGzFwrite.gzfwrite_ok; gm_c. Qed.

Lemma gm_ob_gzclose_w : gzclose_w_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout
                          gm_i_tin gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof. eapply PGzCloseW.gzclose_w_ok with (cstack_of := gm_cs); gm_c. Qed.

Lemma gm_ob_gzsetparams : gzsetparams_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout
                            gm_i_tin gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof. eapply PGzSetparams.gzsetparams_ok with (cstack_of := gm_cs); gm_c. Qed.

(** What is left of the machine side's open list: harness case 11 (gzprintf), written on the patched harness. *)
Record gm_open_c : Prop := {
  oc_case11 : case_stmt gops ghops gfuel gaddr (gzio_gz_stack gm_cs gm_xs) gm_zrd gm_zri gm_d_tin gm_d_tout
                gm_i_tin gm_i_tout gm_dblocks gm_iblocks genv gframe gclient 11 }.

Theorem gm_open_of_c : gm_open_c -> gm_open vsnprintf gfuel.
Proof.
  intros [C11]. constructor.
  - exact gm_snprintf1.
  - exact gm_snprintf3.
  - exact gm_ob_gzclose_w.
  - exact gm_ob_gzflush.
  - exact gm_ob_gzputc.
  - exact gm_ob_gzsetparams.
  - exact gm_ob_gzputs.
  - exact gm_ob_gzfwrite.
  - exact C11.
Qed.

End C.
