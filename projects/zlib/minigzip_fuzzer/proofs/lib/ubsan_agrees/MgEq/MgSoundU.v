(** * MgEq.MgSoundU — file_uncompress's gz_uncompress step, plain against reference (       , 2026-11-03; S5, IJUNK
      Route I)

    [H_GZU_mg]: MgRelHU's [H_GZU], by the lockstep of [mgg_uncompress_loop] through gzread (GzM/MRelRA's [R_gzread]
    at [RH_mg], with MgSoundMR's [MB_READ_U] for the message error() prints), fwrite, then the tail (fclose, gzclose).
    [H_UNC_mg]: MgRelHU's [R_file_uncompress] from it.  The inflate fields are the section's [RI] / [HI_*]
    (       's MgIJunk discharges them: MgSoundIJ). *)

From Stdlib Require Import ZArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzStdioMg GzModelsRS GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel MRelO MRelRA.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgPDNodes MgRef MgHarnessG MgSoundStmt MgSound MgSoundO MgSoundS MgSoundE MgSoundZ MgSoundRH MgRelH MgSoundGz MgSoundMR MgRelHU.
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

Local Notation RH := (RH_mg vsnprintf nameok ne NE_NOMEM NAMEOK_OPEN NAMEOK_SET RI
                        HI_init2 HI_inflate HI_reset HI_end).
Local Notation RGo := (RGo RDz RI).
Local Notation RG := (RG RDz RI).

Local Ltac lit := vm_compute; reflexivity.

(** One gzread with its message fact. *)
Lemma R_gzread_mb : forall f1 f2, RGo f1 f2 -> RKo f1 -> MBo f1 ->
  RMiE nameok ne
    (fun r1 r2 => (Rprod (Ro RG) eq r1 r2 /\ RKo (fst (fst r1)) /\ HR f1 (fst (fst r1))) /\ MBo (fst (fst r1)))
    (gzread ops1 gfuel f1 MG_BUFLENW) (gzread ops2 gfuel f2 MG_BUFLENW).
Proof.
  intros f1 f2 HG HK HM.
  apply (RMiE_plain nameok ne
           (fun r1 r2 => Rprod (Ro RG) eq r1 r2 /\ RKo (fst (fst r1)) /\ HR f1 (fst (fst r1)))
           (fun r => MBo (fst (fst r)))).
  - eapply (R_gzread RH); [exact HG| exact HK| unfold MG_BUFLENW; lia].
  - intros s mo w tr r s' mo' w' Hp. exact (MB_READ_U vsnprintf gfuel ne f1 MG_BUFLENW s mo w tr r s' mo' w' HM Hp).
Qed.

Lemma R_uncompress_loop : forall fuel fin1 fin2 out rout, RGo fin1 fin2 -> RKo fin1 -> MBo fin1 -> RF out rout ->
  RMiE nameok ne (fun a b => RGo (fst a) (fst b) /\ RKo (fst a) /\ RF (snd a) (snd b))
       (mgg_uncompress_loop ops1 gfuel mg_fwrite stderr_fprintf fuel fin1 out)
       (mgg_uncompress_loop ops2 gfuel r_fwrite r_eprintf fuel fin2 rout).
Proof.
  induction fuel as [|fuel IH]; intros fin1 fin2 out rout HG HK HM HF; cbn [mgg_uncompress_loop];
    [apply (RMiE_unr nameok ne)|].
  apply (RMiE_bind nameok ne)
    with (Ra := fun r1 r2 => (Rprod (Ro RG) eq r1 r2 /\ RKo (fst (fst r1)) /\ HR fin1 (fst (fst r1)))
                             /\ MBo (fst (fst r1)));
    [apply R_gzread_mb; assumption|].
  intros [[f1' l1] b1] [[f2' l2] b2] ((((HR' & El) & Eb) & HK' & _) & HM').
  cbn [fst snd] in HR', El, Eb, HK', HM'. subst l2 b2. apply Ropt_RGo in HR'. cbv beta iota.
  apply RMiE_if.
  - pose proof (err_msg_ok f1' HM') as Hmsg. rewrite (RGo_gzerror _ _ _ _ HR') in Hmsg |- *.
    destruct (gzerror f2') as [msg err]. cbn [fst] in Hmsg. cbv beta iota.
    apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
      [unfold massert; apply RMiE_if; [apply (RMiE_ret nameok ne); exact I| apply (RMiE_unr nameok ne)]|].
    intros ? ? _. apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
      [apply (RMiE_error nameok ne NE_NOMEM); [reflexivity| exact Hmsg]|].
    intros ? ? _. apply (RMiE_ret nameok ne). cbn [fst snd]. split; [exact HR'| split; [exact HK'| exact HF]].
  - apply RMiE_if; [apply (RMiE_ret nameok ne); cbn [fst snd]; split; [exact HR'| split; [exact HK'| exact HF]]|].
    apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
      [unfold massert; apply RMiE_if; [apply (RMiE_ret nameok ne); exact I| apply (RMiE_unr nameok ne)]|].
    intros ? ? _. apply (RMiE_bind nameok ne) with (Ra := RFR);
      [eapply RMiE_fwrite; first [exact NE_NOMEM | exact NAMEOK_SET | exact HF]|].
    intros [w1 o1] [w2 o2] [Ew HF1]. cbn [fst snd] in Ew, HF1. subst w2. cbv beta iota.
    apply RMiE_if; [apply IH; assumption|].
    apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True); [apply (RMiE_error nameok ne NE_NOMEM); [reflexivity| lit]|].
    intros ? ? _. apply (RMiE_ret nameok ne). cbn [fst snd]. split; [exact HR'| split; [exact HK'| exact HF1]].
Qed.

(** MgRelHU's [H_GZU]. *)
Theorem H_GZU_mg : forall fuel fin1 fin2 out rout,
  RGo fin1 fin2 -> IOKm fin1 -> RKo fin1 -> MBo fin1 -> RF out rout ->
  RMiE nameok ne (fun _ _ => True)
    (mgg_gz_uncompress ops1 gfuel mg_fwrite mg_fclose stderr_fprintf fuel fin1 out)
    (mg_gz_uncompress_r vsnprintf gfuel fuel fin2 rout).
Proof.
  intros fuel fin1 fin2 out rout HG _ HK HM HF. unfold mg_gz_uncompress_r, mgg_gz_uncompress.
  apply (RMiE_bind nameok ne) with (Ra := fun a b => RGo (fst a) (fst b) /\ RKo (fst a) /\ RF (snd a) (snd b));
    [apply R_uncompress_loop; assumption|].
  intros [f1 o1] [f2 o2] (HG1 & HK1 & HF1). cbn [fst snd] in HG1, HK1, HF1. cbv beta iota.
  unfold mgg_gzu_tail.
  apply (RMiE_bind nameok ne) with (Ra := eq); [eapply RMiE_fclose; first [exact NE_NOMEM | exact NAMEOK_SET | exact HF1]|].
  intros r r' <-. apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True).
  { apply RMiE_if; [apply (RMiE_ret nameok ne); exact I| apply (RMiE_error nameok ne NE_NOMEM); [reflexivity| lit]]. }
  intros ? ? _. unfold mgg_gzu_end.
  apply (RMiE_bind nameok ne) with (Ra := Ro RG);
    [apply (H_gzclose_mg vsnprintf gfuel nameok ne NE_NOMEM NAMEOK_OPEN NAMEOK_SET RI
              HI_init2 HI_inflate HI_reset HI_end); [exact HG1| exact HK1]|].
  intros [c1 rc1] [c2 rc2] [_ Erc]. cbn [snd] in Erc. subst rc2. cbv beta iota.
  apply RMiE_if; [apply (RMiE_ret nameok ne); exact I| apply (RMiE_error nameok ne NE_NOMEM); [reflexivity| lit]].
Qed.

(** MgSoundAll's [H_UNC]. *)
Theorem H_UNC_mg : forall fuel,
  RMiE nameok ne eq
    (mgg_file_uncompress ops1 gfuel true mg_fopen_at mg_fwrite mg_fclose (mg_perror gm_strerrorW) mg_unlink
       stderr_fprintf fuel)
    (mg_file_uncompress_r gm_strerrorW vsnprintf gfuel fuel).
Proof.
  exact (R_file_uncompress vsnprintf gfuel nameok ne NE_NOMEM NAMEOK_OPEN NAMEOK_SET NAMEOK_REM RI
           HI_init2 HI_inflate HI_reset HI_end H_GZU_mg).
Qed.

End U.
