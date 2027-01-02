(** * MgU.MgH.MgU6Ro — U6's up_gzopen_ro at minigzip's UBSan image MU (              , 2026-11-04; TL 07:38Z item 1)

    MgFu's [mgc_gzopen_ro] (gzopen on a rodata path, its slack and mode in rodata too) from GzU/UGzOpenRoP's
    [gzopen_ok_ro_u] at U6's instance, as        's MgU6Inst [u6_gzopen] takes UGzOpenP's [gzopen_ok_u]:
    - [u6_gzopen_ro_stmt]: [gzopen_stmt_ro_u] at the instance; its callees as u6_gzopen's (malloc / free from
             's GzOblMgRd, strlen / snprintf "%s" from GzBridgesTWU, stack bounds by computation), and the same two
      open MU callees [HOPEN] / [HLSEEK] as Section hypotheses (MgU6Inst's);
    - [u6_gzopen_ro]: [mgc_gzopen_ro], whose rodata conjuncts are the right or left sides of gzopen_stmt_ro_u's
      disjunctions.
    So MgU6Inst's [HGORO] becomes [u6_gzopen_ro HOPEN HLSEEK]: U6's fifteen named premises drop to fourteen.
    Nothing is assumed beyond the two Section hypotheses. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzEnvW GzLawsW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require GzStackTableMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzZrdU GzOblMgEU GzOblMgRd GzBridgesTWU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UCallees UGzOpenRoP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstRUi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgFu.
Import ListNotations.
Open Scope Z_scope.

Section U6Ro.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The open MU callees of gzopen (MgU6Inst's HOPEN / HLSEEK). *)
Hypothesis HOPEN : forall vs, UCallees.open_cspec (gr_opsMg vs) MgU.GzInst.GzOblMgEU.gr_csMgU gaddr genvW gframeW.
Hypothesis HLSEEK : forall vs, UCallees.lseek_cspec (gr_opsMg vs) MgU.GzInst.GzOblMgEU.gr_csMgU gaddr genvW gframeW.

Local Ltac num := first [ apply Z.leb_le; vm_compute; reflexivity
                        | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity ].

(** gzopen with a rodata slack at the instance (the UBSan walk GzU/UGzOpenRoP). *)
Lemma u6_gzopen_ro_stmt : forall vs, GzU.UGzOpenRoP.gzopen_stmt_ro_u (gr_opsMg vs) MgU.GzH.GzStackTableMU.gzio_stack_of_mu
  gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
  genvW gframeW.
Proof.
  intro vs.
  eapply GzU.UGzOpenRoP.gzopen_ok_ro_u with (cstack_of := MgU.GzInst.GzOblMgEU.gr_csMgU) (client := gclientW).
  all: first [ solve [intros; reflexivity] | exact gW_owned_align | exact gW_env_laws | exact gW_heap_below
             | exact (MgU.GzInst.GzOblMgRd.gu_malloc vs) | exact (MgU.GzInst.GzOblMgRd.gu_free vs)
             | exact (MgU.GzInst.GzBridgesTWU.br_strlenW _)
             | (apply MgU.GzInst.GzBridgesTWU.br_snprintf1W; num)
             | exact (HOPEN vs) | exact (HLSEEK vs) | num ].
Qed.

(** U6's up_gzopen_ro: MgFu's rodata-path gzopen. *)
Lemma u6_gzopen_ro : forall vs, MgU.MgH.MgFu.mgc_gzopen_ro vs.
Proof.
  intros vs. unfold MgU.MgH.MgFu.mgc_gzopen_ro, call_contract. intros path mode P Mo Hpl Hml.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         Henv Hpre Hlo Hsp Hfc.
  pose proof (u6_gzopen_ro_stmt vs) as H. unfold GzU.UGzOpenRoP.gzopen_stmt_ro_u, call_contract in H.
  apply (H path mode P Mo Hpl Hml ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc m c s lo Henv); [| exact Hlo| exact Hsp| exact Hfc].
  destruct Hpre as (Hc & Hro & (sl & Hb & Hrs & H8) & Hcm & Hrm & Ea0 & Ea1).
  split; [exact Hc|]. split; [left; exact Hro|].
  split; [exists sl; split; [exact Hb|]; split; [exact H8| right; exact Hrs]|].
  split; [exact Hcm|]. split; [left; exact Hrm|]. split; [exact Ea0| exact Ea1].
Qed.

End U6Ro.
