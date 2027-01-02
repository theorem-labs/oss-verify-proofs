(** * MgEq.MgSoundAll — S5's SOUND_P at minigzip's instance, from the premises still open (       , 2026-11-03;
      S5 P6)

    MgRelH's [sound_P_mg] at strerror := GzStrerrorW's [gm_strerrorW] (the plain record's own), with its gz premises
    discharged by MgSoundGz at MgSoundRH's record [RH_mg].  What is left:
    - the node facts [NE_NOMEM] (the row side's, S9: true at        's [ne := no_enomemG /\ open_room]);
    - the name facts on [nameok] (         collected when nameok is fixed);
    - the inflate fields at [RI] ([HI_*]: IJUNK, Route I) and file_uncompress ([H_UNC]): the IJUNK route. *)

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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgPDNodes MgRef MgHarnessG MgSoundStmt MgSound MgSoundZ MgRelH MgSoundGz.
Import ListNotations.
Local Open Scope Z_scope.

Section All.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable nameok : Fs.Fs -> Prop.
Variable ne : node -> Model -> Prop.
Hypothesis NE_NOMEM : forall n mo, ne n mo -> no_enomemG n mo.
Hypothesis NAMEOK_OPEN : forall fs p fl, nameok fs -> nameok (open_fs fs p fl).
Hypothesis NAMEOK_SET : forall fs i d, nameok fs -> nameok (Fs.fs_set_ino_data fs i d).
Hypothesis NAMEOK_REM : forall fs p, nameok fs -> nameok (unlink_fs fs p false).

Local Notation ops1 := (gr_opsMg vsnprintf).
Local Notation ops2 := (mrefops vsnprintf).

Variable RI : GISR -> MRIS -> Prop.
Hypothesis HI_init2 : RMiE nameok ne (Rsum RI eq) (gi_init2 ops1) (gi_init2 ops2).
Hypothesis HI_inflate : forall i1 i2 inb ao, RI i1 i2 ->
  RMiE nameok ne
    (fun r1 r2 => RI (iz_st r1) (iz_st r2) /\ iz_used r1 = iz_used r2 /\ iz_out r1 = iz_out r2 /\ iz_rc r1 = iz_rc r2
                  /\ iz_msg r1 = iz_msg r2 /\ 0 <= iz_used r1 <= zlen inb /\ zlen (iz_out r1) <= Z.max 0 ao)
    (gi_inflate ops1 i1 inb ao) (gi_inflate ops2 i2 inb ao).
Hypothesis HI_reset : forall i1 i2, RI i1 i2 -> RI (gi_reset ops1 i1) (gi_reset ops2 i2).
Hypothesis HI_end : forall i1 i2, RI i1 i2 -> RMiE nameok ne eq (gi_end ops1 i1) (gi_end ops2 i2).

Hypothesis H_UNC : forall fuel,
  RMiE nameok ne eq
    (mgg_file_uncompress ops1 gfuel true mg_fopen_at mg_fwrite mg_fclose (mg_perror gm_strerrorW) mg_unlink
       stderr_fprintf fuel)
    (mg_file_uncompress_r gm_strerrorW vsnprintf gfuel fuel).

Theorem sound_P_mg_inst :
  SIM_CALL_SOUND_P ops1 gm_strerrorW gfuel (fun _ _ => True) nameok (mg_ref_call gm_strerrorW vsnprintf gfuel) ne.
Proof.
  apply (sound_P_mg vsnprintf gfuel gm_strerrorW STRERR_LEN_W nameok ne NE_NOMEM NAMEOK_OPEN
           NAMEOK_SET NAMEOK_REM RI).
  - apply (H_gzopen_mg vsnprintf nameok ne NE_NOMEM NAMEOK_OPEN NAMEOK_SET RI
             HI_init2 HI_inflate HI_reset HI_end).
  - apply (H_gzwrite_mg vsnprintf gfuel nameok ne NE_NOMEM NAMEOK_OPEN NAMEOK_SET RI
             HI_init2 HI_inflate HI_reset HI_end).
  - apply (H_gzclose_mg vsnprintf gfuel nameok ne NE_NOMEM NAMEOK_OPEN NAMEOK_SET RI
             HI_init2 HI_inflate HI_reset HI_end).
  - exact H_UNC.
Qed.

(**        's SIMW shape at minigzip's instance: SOUND_P plus "the call keeps stdout's state". *)
Theorem sound_P_so_mg_inst : forall d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b) d -> (gs_fds s = m_fds mo /\ gs_fs s = m_fs mo /\ nameok (m_fs mo)) ->
  wpathP (Pn ne) (mg_fuzz_one ops1 gfuel gm_strerrorW d s) mo w tr (Exc.Ok (r, s')) mo' w' ->
  exists outs, mg_ref_call gm_strerrorW vsnprintf gfuel d (m_fds mo) (m_fs mo) w
                 = Some (r, outs, m_fds mo', m_fs mo', w')
    /\ tr = evws outs /\ Prog.ps_so (gs_p s') = Prog.ps_so (gs_p s)
    /\ (gs_fds s' = m_fds mo' /\ gs_fs s' = m_fs mo' /\ nameok (m_fs mo')).
Proof.
  apply (sound_P_so_mg vsnprintf gfuel gm_strerrorW STRERR_LEN_W nameok ne NE_NOMEM NAMEOK_OPEN
           NAMEOK_SET NAMEOK_REM RI).
  - apply (H_gzopen_mg vsnprintf nameok ne NE_NOMEM NAMEOK_OPEN NAMEOK_SET RI
             HI_init2 HI_inflate HI_reset HI_end).
  - apply (H_gzwrite_mg vsnprintf gfuel nameok ne NE_NOMEM NAMEOK_OPEN NAMEOK_SET RI
             HI_init2 HI_inflate HI_reset HI_end).
  - apply (H_gzclose_mg vsnprintf gfuel nameok ne NE_NOMEM NAMEOK_OPEN NAMEOK_SET RI
             HI_init2 HI_inflate HI_reset HI_end).
  - exact H_UNC.
Qed.

End All.
