(** * MgH.MgGzopenRo — gzopen on a rodata path at minigzip's instance (       , 2026-11-03, minigzip S2)

    GzP/GzOpenRoP's [gzopen_ok_ro] at the instance GzInst/GzOblMg's [grM_gzopen] uses: [gr_opsMg], [gr_csMg],
    [gclientW]; strlen and snprintf("%s") by GzBridgesTW, open by GzOpenMg's [br_openMg] (        13:00Z: new files
    only, GzOpenP / GzContracts untouched).  [mgc_gzopen_ro_ok] gives MgFu's [mgc_gzopen_ro]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzEnv GzEnvW GzModelsRS GzModelsRSW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzLawsW GzOpenMg GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBridgesTW GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzOpenRoP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgFu.
Import ListNotations.
Open Scope Z_scope.

Section GoRo.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).

Local Notation gops := (gr_opsMg vsnprintf).
Local Notation stack_of := (gzio_stack_of gr_csMg gr_xs).

(** gzopen with the path's slack above sp or in rodata, at the instance: GzOblMg's [grM_gzopen] with each Section
    hypothesis of the generic proof discharged by name (the callee facts at gr_opsW read at gr_opsMg).  open is
    [br_openMg] with every argument given: [apply br_openMg] against the folded [gr_opsMg vsnprintf] ran over 40 s
    (probe goroT3), the explicit term takes 0.001 s (goroT4). *)
Lemma grM_gzopen_ro : gzopen_stmt_ro gops stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
                        gr_dblocks gr_iblocks genvW gframeW.
Proof.
  eapply GzOpenRoP.gzopen_ok_ro with (cstack_of := gr_csMg) (client := gclientW);
    [ intros; reflexivity | intros; reflexivity | exact gW_env_laws | exact gW_heap_below
    | exact (grW_malloc vsnprintf) | exact (grW_free vsnprintf) | exact (GzBridgesTW.br_strlenW gr_csMg)
    | apply GzBridgesTW.br_snprintf1W; grM_num
    | exact (br_openMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params gr_d_end
               gr_i_init2 gr_i_inflate gr_i_reset gr_i_end gr_csMg ltac:(grM_num))
    | exact (grW_lseek vsnprintf)
    | grM_num | grM_num | grM_num | grM_num | grM_num | grM_num | grM_num ].
Qed.

(** MgFu's shape (path and mode in rodata) follows. *)
Lemma mgc_gzopen_ro_ok : mgc_gzopen_ro vsnprintf.
Proof.
  intros path mode P Mo Hp Hm. pose proof (grM_gzopen_ro path mode P Mo Hp Hm) as H.
  unfold call_contract in *.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  apply (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m c s lo Henv); [| exact Hlo | exact Hsp | exact Hfc].
  destruct Hpre as (HcP & HrP & (sl & Hb & Hro & H8) & HcM & HrM & E0 & E1).
  split; [exact HcP|]. split; [left; exact HrP|].
  split; [exists sl; split; [exact Hb| split; [exact H8| right; exact Hro]]|].
  split; [exact HcM|]. split; [left; exact HrM|]. split; [exact E0| exact E1].
Qed.

End GoRo.
