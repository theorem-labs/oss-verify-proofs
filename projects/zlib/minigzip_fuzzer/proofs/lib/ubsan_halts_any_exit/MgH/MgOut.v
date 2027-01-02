(** * MgH.MgOut — minigzip's OUT (       , 2026-11-03; census row B7, TL 20:13Z item 4)

    The adapter's line on stdout, "0\n" or "-1\n" ([MgDrvDefs.emit_out_mg], the lift of [emit_model_mg], printf's
    pieces of "%d\n"), keeps [MOwn.own_k X F FS]: the allocator still owns [X] and the ghost is still lps's fd table
    [F] and file system [FS].  This is the Section hypothesis [OUT] of             's MgP/MgHrun and MgHcallB (and
           's MgHalts / MgHaltsB / MgHaltsC), word for word.
    The proof: the line is [Spec.Stdio.stdout_vprintf] at [PState] ([ps_so] / [set_so_ps]); [GzM.MStdio]'s
    [stdout_vprintf_R] gives it for any assertion that bounds stdout's buffer and survives setting it, which
    [Spec.KStep.OWN X (MOwn.Gg F FS)] does ([OWN_G], [OWN_other]: the buffer is the only field the write changes);
    [MOwn.mspec_lift] carries it through [GzSt.lift], which keeps the ghost. *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzD Require Import EmitM1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MStdio MOwn MSafeFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgDrvDefs.
Import ListNotations.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling}.

(** printf's pieces of "0\n" and "-1\n" are short. *)
Lemma pieces_emit_short : forall l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  Forall (fun p => zlength p < 2^62) (if list_eq_dec Z.eq_dec l [48; 10] then pieces_emit_0 else pieces_emit_m1).
Proof.
  intros l _. destruct (list_eq_dec Z.eq_dec l [48; 10]); unfold pieces_emit_0, pieces_emit_m1;
    repeat constructor; unfold zlength; cbn; lia.
Qed.

(** At [PState]: the line keeps [OWN X (Gg F FS)]. *)
Lemma emit_model_mg_own : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec (OWN X (Gg F FS)) (emit_model_mg l) (fun _ => OWN X (Gg F FS)).
Proof.
  intros X F FS l Hl.
  assert (HR : forall ps, Forall (fun p => zlength p < 2^62) ps ->
            mspec (OWN X (Gg F FS)) (stdout_vprintf ps_so set_so_ps ps) (fun _ => OWN X (Gg F FS))).
  { intros ps Hps. apply (stdout_vprintf_R ps_so set_so_ps (OWN X (Gg F FS))).
    - intros s mo H. exact (proj1 (OWN_G _ _ _ _ H)).
    - intros s mo v H Hv. destruct (OWN_G _ _ _ _ H) as (_ & E1 & E2).
      eapply OWN_other; [exact H| reflexivity| reflexivity|]. split; [exact Hv| split; assumption].
    - intros v s. reflexivity.
    - exact Hps. }
  pose proof (pieces_emit_short l Hl) as Hps.
  unfold emit_model_mg.
  destruct (list_eq_dec Z.eq_dec l [48; 10]) as [_|N1]; [exact (HR _ Hps)|].
  destruct (list_eq_dec Z.eq_dec l [45; 49; 10]) as [_|N2]; [exact (HR _ Hps)|].
  exfalso. destruct Hl; contradiction.
Qed.

(** OUT: the adapter's line keeps [own_k X F FS], at forced_only. *)
Theorem mg_out_ok : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec_fo (own_k X F FS) (emit_out_mg l) (fun _ => own_k X F FS).
Proof.
  intros X F FS l Hl. apply mspec_fo_of. unfold emit_out_mg, own_k, own_g, ghost_is.
  apply (mspec_lift (emit_model_mg l) (fun F' FS' p mo => OWN X (Gg F' FS') p mo /\ (F' = F /\ FS' = FS))
           (fun _ F' FS' p mo => OWN X (Gg F' FS') p mo /\ (F' = F /\ FS' = FS))).
  intros F' FS'. apply mspec_pure. intros HE.
  eapply mspec_post; [apply emit_model_mg_own; exact Hl|]. intros a p mo H. split; [exact H| exact HE].
Qed.

End WithCeiling.
