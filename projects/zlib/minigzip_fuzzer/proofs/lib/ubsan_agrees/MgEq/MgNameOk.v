(** * MgEq.MgNameOk — the name premise of MgSoundAll's [sound_P_mg_inst] at minigzip's row

    On the e839c model MgSoundO's opens read no name fact: a read open of "." resolves by the walk to a folder in
    lps and in the ghost alike ([GzSt.open_target]).  So [nameok_mg] holds of every file system, and its three
    preservation facts ([GzSt.open_fs], [Fs.fs_set_ino_data], [GzSt.unlink_fs]) and [nameok_valid] are trivial;
    [sound_P_mg_nm]: MgSoundAll's [sound_P_mg_inst] at [nameok_mg]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzGhost GzOpenMg GzStdioMg GzModelsRS GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgPDNodes MgRef MgHarnessG MgSoundStmt MgSound MgSoundZ MgSoundAll.
Import ListNotations.
Local Open Scope Z_scope.

Definition nameok_mg (fs : Fs.Fs) : Prop := True.

Lemma nameok_set : forall fs i d, nameok_mg fs -> nameok_mg (Fs.fs_set_ino_data fs i d).
Proof. intros fs i d _. exact I. Qed.

Lemma nameok_open : forall fs p fl, nameok_mg fs -> nameok_mg (open_fs fs p fl).
Proof. intros fs p fl _. exact I. Qed.

Lemma nameok_rem : forall fs p, nameok_mg fs -> nameok_mg (unlink_fs fs p false).
Proof. intros fs p _. exact I. Qed.

Lemma nameok_valid : forall inp, valid_input inp -> nameok_mg (in_fs inp).
Proof. intros inp _. exact I. Qed.

(** SOUND_P at [nameok_mg]. *)
Section Nm.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable ne : node -> Model -> Prop.
Hypothesis NE_NOMEM : forall n mo, ne n mo -> no_enomemG n mo.
Local Notation ops1 := (gr_opsMg vsnprintf).
Local Notation ops2 := (mrefops vsnprintf).
Variable RI : GISR -> MRIS -> Prop.
Hypothesis HI_init2 : RMiE nameok_mg ne (Rsum RI eq) (gi_init2 ops1) (gi_init2 ops2).
Hypothesis HI_inflate : forall i1 i2 inb ao, RI i1 i2 ->
  RMiE nameok_mg ne
    (fun r1 r2 => RI (iz_st r1) (iz_st r2) /\ iz_used r1 = iz_used r2 /\ iz_out r1 = iz_out r2 /\ iz_rc r1 = iz_rc r2
                  /\ iz_msg r1 = iz_msg r2 /\ 0 <= iz_used r1 <= zlen inb /\ zlen (iz_out r1) <= Z.max 0 ao)
    (gi_inflate ops1 i1 inb ao) (gi_inflate ops2 i2 inb ao).
Hypothesis HI_reset : forall i1 i2, RI i1 i2 -> RI (gi_reset ops1 i1) (gi_reset ops2 i2).
Hypothesis HI_end : forall i1 i2, RI i1 i2 -> RMiE nameok_mg ne eq (gi_end ops1 i1) (gi_end ops2 i2).
Hypothesis H_UNC : forall fuel,
  RMiE nameok_mg ne eq
    (mgg_file_uncompress ops1 gfuel true mg_fopen_at mg_fwrite mg_fclose (mg_perror gm_strerrorW) mg_unlink
       stderr_fprintf fuel)
    (mg_file_uncompress_r gm_strerrorW vsnprintf gfuel fuel).

Theorem sound_P_mg_nm :
  SIM_CALL_SOUND_P ops1 gm_strerrorW gfuel (fun _ _ => True) nameok_mg (mg_ref_call gm_strerrorW vsnprintf gfuel) ne.
Proof.
  exact (sound_P_mg_inst vsnprintf gfuel nameok_mg ne NE_NOMEM nameok_open nameok_set nameok_rem
           RI HI_init2 HI_inflate HI_reset HI_end H_UNC).
Qed.

(**        's SIMW (MgPDHarness 5a27ecb2) at nameok := [nameok_mg], its [call_pre_mg] unfolded: SOUND_P plus "the
    call keeps stdout's state" (TL 22:55Z item 3). *)
Theorem sound_P_so_mg_nm : forall d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b) d -> (gs_fds s = m_fds mo /\ gs_fs s = m_fs mo /\ nameok_mg (m_fs mo)) ->
  wpathP (Pn ne) (mg_fuzz_one ops1 gfuel gm_strerrorW d s) mo w tr (Exc.Ok (r, s')) mo' w' ->
  exists outs, mg_ref_call gm_strerrorW vsnprintf gfuel d (m_fds mo) (m_fs mo) w
                 = Some (r, outs, m_fds mo', m_fs mo', w')
    /\ tr = evws outs /\ Prog.ps_so (gs_p s') = Prog.ps_so (gs_p s)
    /\ (gs_fds s' = m_fds mo' /\ gs_fs s' = m_fs mo' /\ nameok_mg (m_fs mo')).
Proof.
  exact (sound_P_so_mg_inst vsnprintf gfuel nameok_mg ne NE_NOMEM nameok_open nameok_set nameok_rem
           RI HI_init2 HI_inflate HI_reset HI_end H_UNC).
Qed.

End Nm.
