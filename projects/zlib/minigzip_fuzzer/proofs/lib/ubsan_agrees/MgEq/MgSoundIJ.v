(** * MgEq.MgSoundIJ — S5 at        's IJUNK (       , 2026-11-03; S5 + IJUNK Route I)

           's          (MgEq/MgIJunk e557a7dc: [RI_mg] and [HI_init2_mg] / [HI_inflate_mg] / [HI_reset_mg] /
    [HI_end_mg], proved at S5's [RMiE]) plugged into MgNameOk's two tops:
    - [sound_P_so_mg_ij]:        's SIMW (MgPDHarness 5a27ecb2) at nameok := [nameok_mg], [call_pre_mg] unfolded;
    - [sound_P_mg_ij]: MgSoundStmt's [SIM_CALL_SOUND_P] (the statement of record).
    What is left: [NE_NOMEM] (the row's) and [H_UNC] (file_uncompress;        's, from [H_GZU] by
    MgRelHU). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzStdioMg GzModelsRS GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgPDNodes MgRef MgHarnessG MgSoundStmt MgSound MgSoundZ MgSoundAll MgNameOk MgIJunk.
Import ListNotations.
Local Open Scope Z_scope.

Section IJ.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable ne : node -> Model -> Prop.
Hypothesis NE_NOMEM : forall n mo, ne n mo -> no_enomemG n mo.
Local Notation ops1 := (gr_opsMg vsnprintf).
Hypothesis H_UNC : forall fuel,
  RMiE nameok_mg ne eq
    (mgg_file_uncompress ops1 gfuel true mg_fopen_at mg_fwrite mg_fclose (mg_perror gm_strerrorW) mg_unlink
       stderr_fprintf fuel)
    (mg_file_uncompress_r gm_strerrorW vsnprintf gfuel fuel).

Theorem sound_P_so_mg_ij : forall d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b) d -> (gs_fds s = m_fds mo /\ gs_fs s = m_fs mo /\ nameok_mg (m_fs mo)) ->
  wpathP (Pn ne) (mg_fuzz_one ops1 gfuel gm_strerrorW d s) mo w tr (Exc.Ok (r, s')) mo' w' ->
  exists outs, mg_ref_call gm_strerrorW vsnprintf gfuel d (m_fds mo) (m_fs mo) w
                 = Some (r, outs, m_fds mo', m_fs mo', w')
    /\ tr = evws outs /\ Prog.ps_so (gs_p s') = Prog.ps_so (gs_p s)
    /\ (gs_fds s' = m_fds mo' /\ gs_fs s' = m_fs mo' /\ nameok_mg (m_fs mo')).
Proof.
  exact (sound_P_so_mg_nm vsnprintf gfuel ne NE_NOMEM RI_mg (HI_init2_mg vsnprintf nameok_mg ne NE_NOMEM)
           (HI_inflate_mg vsnprintf nameok_mg ne NE_NOMEM) (HI_reset_mg vsnprintf)
           (HI_end_mg vsnprintf nameok_mg ne NE_NOMEM) H_UNC).
Qed.

Theorem sound_P_mg_ij :
  SIM_CALL_SOUND_P ops1 gm_strerrorW gfuel (fun _ _ => True) nameok_mg (mg_ref_call gm_strerrorW vsnprintf gfuel) ne.
Proof.
  exact (sound_P_mg_nm vsnprintf gfuel ne NE_NOMEM RI_mg (HI_init2_mg vsnprintf nameok_mg ne NE_NOMEM)
           (HI_inflate_mg vsnprintf nameok_mg ne NE_NOMEM) (HI_reset_mg vsnprintf)
           (HI_end_mg vsnprintf nameok_mg ne NE_NOMEM) H_UNC).
Qed.

End IJ.
