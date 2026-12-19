(** * MgEq.MgRelHU — file_uncompress around gz_uncompress (       , 2026-11-03; S5 P5)

    MgSoundAll's [H_UNC] (one file_uncompress, plain against reference) from the gz_uncompress step alone ([H_GZU]),
    which is the IJUNK route's (Route I: a lockstep through gzread; Route S: MgRef's summary and        's S2' /
    S3').  Around it: gzopen(OUT_NAME, "rb") (MgSoundGz), the sealed fopen of IN_NAME, the refused fopen's perror and
    0003 r2's gzclose of the read handle, and the unlink of OUT_NAME. *)

From Stdlib Require Import ZArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzStdioMg GzModelsRS GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel MRelO MRelRA.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgPDNodes MgRef MgHarnessG MgSoundStmt MgSound MgSoundO MgSoundS MgSoundE MgSoundZ MgRelH MgSoundGz.
Import ListNotations.
Local Open Scope Z_scope.

Section U.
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

Local Notation RGo := (RGo RDz RI).

(** The gz_uncompress step (the route's). *)
Hypothesis H_GZU : forall fuel fin1 fin2 out rout,
  RGo fin1 fin2 -> IOKm fin1 -> RKo fin1 -> MBo fin1 -> RF out rout ->
  RMiE nameok ne (fun _ _ => True)
    (mgg_gz_uncompress ops1 gfuel mg_fwrite mg_fclose stderr_fprintf fuel fin1 out)
    (mg_gz_uncompress_r vsnprintf gfuel fuel fin2 rout).

Local Ltac lit := vm_compute; reflexivity.

Theorem R_file_uncompress : forall fuel,
  RMiE nameok ne eq
    (mgg_file_uncompress ops1 gfuel true mg_fopen_at mg_fwrite mg_fclose (mg_perror gm_strerrorW) mg_unlink
       stderr_fprintf fuel)
    (mg_file_uncompress_r gm_strerrorW vsnprintf gfuel fuel).
Proof.
  intros fuel. unfold mg_file_uncompress_r, mgg_file_uncompress.
  apply (RMiE_bind nameok ne) with (Ra := fun f1 f2 => RGo f1 f2 /\ IOKm f1 /\ RKo f1 /\ MBo f1);
    [apply (H_gzopen_mg vsnprintf nameok ne NE_NOMEM NAMEOK_OPEN NAMEOK_SET RI
              HI_init2 HI_inflate HI_reset HI_end)|].
  intros o1 o2 (HG & HI & HK & HM). destruct o1 as [g1|], o2 as [g2|]; cbn in HG; try contradiction.
  - apply (RMiE_bind nameok ne) with (Ra := Rsum RF eq); [apply (RMiE_fopen_in nameok ne NE_NOMEM NAMEOK_OPEN)|].
    intros [out|e1] [rout|e2] H; cbn in H; try contradiction.
    + apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True); [apply H_GZU; [exact HG| exact HI| exact HK| exact HM| exact H]|].
      intros ? ? _. apply (RMiE_bind nameok ne) with (Ra := eq);
        [unfold mg_unlink, r_unlink; apply (RMiE_unlinkW nameok ne NAMEOK_REM)|].
      intros ? ? _. apply (RMiE_ret nameok ne). reflexivity.
    + subst e2. apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
        [apply (RMiE_perror nameok ne NE_NOMEM gm_strerrorW STRERR_LEN_W); lit|].
      intros ? ? _. apply (RMiE_bind nameok ne) with (Ra := Ro (RG RDz RI));
        [apply (H_gzclose_mg vsnprintf gfuel nameok ne NE_NOMEM NAMEOK_OPEN NAMEOK_SET RI
                  HI_init2 HI_inflate HI_reset HI_end); [exact HG| exact HK]|].
      intros ? ? _. apply (RMiE_ret nameok ne). reflexivity.
  - apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
      [apply (RMiE_eprintf nameok ne NE_NOMEM); apply pieces_cant_gzopen_ok; lit|].
    intros ? ? _. apply (RMiE_ret nameok ne). reflexivity.
Qed.

End U.
