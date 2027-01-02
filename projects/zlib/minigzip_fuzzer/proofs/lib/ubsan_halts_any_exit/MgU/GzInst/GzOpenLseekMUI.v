(** * MgU.GzInst.GzOpenLseekMUI — open and lseek at minigzip's UBSan image MU, at the instance (       , 2026-11-04;
      TL 07:38Z item 1)

           's MgU/MgH/MgU6Inst premises [HOPEN] / [HLSEEK], word for word:
    - [gu_open_mu]: MgU/GzInst/GzOpenMgU's [br_openMg] (GzInst/GzOpenMg at MU:    's __wrap_open at 0x25110, the
      sealed path) at [gr_opsMg vs] and rme's MU table [gr_csMgU] (COpen 192);
    - [gu_lseek_mu]: MgU/GzInst/GzLseekU's [br_lseekW_u] (musl's lseek at 0x2e4ec), read at [gr_opsMg vs], whose
      lseek is gzopsW's.
    [UCallees.open_cspec] carries plain GzP/GzOpenP's [str_slack] (fix9), as amended in this handback.
    NEW. Every proof ends in Qed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzEnvW GzLawsW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzOblMgEU GzOpenMgU GzLseekU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UCallees.
Import ListNotations.
Open Scope Z_scope.

Section OpenLseekMU.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** MgU6Inst's [HOPEN] *)
Lemma gu_open_mu : forall vs, UCallees.open_cspec (gr_opsMg vs) MgU.GzInst.GzOblMgEU.gr_csMgU gaddr genvW gframeW.
Proof.
  intros vs.
  exact (MgU.GzInst.GzOpenMgU.br_openMg GzStrerrorW.gm_strerrorW vs gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
           gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end MgU.GzInst.GzOblMgEU.gr_csMgU
           ltac:(vm_compute; discriminate)).
Qed.

(** MgU6Inst's [HLSEEK] *)
Lemma gu_lseek_mu : forall vs, UCallees.lseek_cspec (gr_opsMg vs) MgU.GzInst.GzOblMgEU.gr_csMgU gaddr genvW gframeW.
Proof.
  intros vs.
  exact (MgU.GzInst.GzLseekU.br_lseekW_u GzStrerrorW.gm_strerrorW vs gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
           gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end MgU.GzInst.GzOblMgEU.gr_csMgU
           ltac:(vm_compute; discriminate)).
Qed.
End OpenLseekMU.
