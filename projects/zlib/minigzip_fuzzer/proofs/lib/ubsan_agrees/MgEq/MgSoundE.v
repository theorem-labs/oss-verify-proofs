(** * MgEq.MgSoundE — S5's stderr: the plain stderr writes against the reference's log (       , 2026-11-03; S5 P3b)

    stderr is unbuffered.  A plain write of [bs] is Spec/Stdio's [stdio_writev 2], which lps may answer in parts;
           's MgPDStdio ([stderr_fwrite_W], [stderr_fprintf_W], gzio's PDStdio over [rword]) shows its events are
    [evw 2 bs] whatever the parts, the state, model and word kept.  The reference appends the chunk [(2, bs)] to its
    log, so [TrR] holds.
    - [RMiE_efwrite]: fwrite / fputc to stderr ([stderr_fwrite] / [r_efwrite]);
    - [RMiE_perror]: perror (GzStdioMg's [mg_perror] / MgRef's [r_perror]), at a strerror whose texts are bounded;
    - [RMiE_eprintf]: fprintf(stderr, ..) of printf pieces ([stderr_fprintf] / [r_eprintf]): the reference's
      chunks ([r_epieces]) concatenate to the pieces. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Prog Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgPDNodes MgPDStdio MgRef MgSoundStmt MgSound.
Import ListNotations.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree.Exc.
Local Open Scope Z_scope.

Lemma ms_set_log_set_log : forall l1 l2 rs, ms_set_log l2 (ms_set_log l1 rs) = ms_set_log l2 rs.
Proof. intros l1 l2 [g n w l]. reflexivity. Qed.

Lemma evw_app' : forall fd l1 l2, evw fd (l1 ++ l2) = evw fd l1 ++ evw fd l2.
Proof. intros fd l1 l2. unfold evw. apply map_app. Qed.

(** The reference's stderr write: the log grows by [(2, bs)] when [bs] is not empty. *)
Lemma r_efwrite_ev : forall bs rs, exists outs,
  mrpure (r_efwrite bs) rs = Some (tt, ms_set_log (ms_log rs ++ outs) rs) /\ evws outs = evw 2 bs.
Proof.
  intros bs rs. unfold r_efwrite, r_log, mrpure, mupd, mret.
  destruct (0 <? zlength bs) eqn:E.
  - exists [(2, bs)]. split; [reflexivity|]. cbn. apply app_nil_r.
  - exists []. rewrite app_nil_r. split; [destruct rs; reflexivity|].
    apply Z.ltb_ge in E. destruct bs; [reflexivity| unfold zlength in E; cbn in E; lia].
Qed.

Lemma r_epieces_ev : forall ps buf rs, exists outs buf',
  mrpure (r_epieces buf ps) rs = Some (buf', ms_set_log (ms_log rs ++ outs) rs)
  /\ evws outs ++ evw 2 buf' = evw 2 (buf ++ concat ps).
Proof.
  induction ps as [|p ps IH]; intros buf rs; cbn [r_epieces].
  - exists [], buf. rewrite !app_nil_r. split; [destruct rs; reflexivity| reflexivity].
  - destruct (INTERNAL_BUFSIZ - zlength buf <? zlength p).
    + destruct (r_efwrite_ev (buf ++ p) rs) as (o1 & E1 & V1).
      destruct (IH [] (ms_set_log (ms_log rs ++ o1) rs)) as (o2 & buf' & E2 & V2).
      exists (o1 ++ o2), buf'. split.
      * rewrite (mrpure_bind _ _ rs tt _ E1), E2, ms_set_log_set_log. cbn [ms_log ms_set_log].
        rewrite app_assoc. reflexivity.
      * rewrite evws_app, <- app_assoc, V2, V1. cbn [app concat]. rewrite <- evw_app', app_assoc. reflexivity.
    + destruct (IH (buf ++ p) rs) as (o & buf' & E & V). exists o, buf'. split; [exact E|].
      rewrite V. cbn [concat]. rewrite app_assoc. reflexivity.
Qed.

Lemma r_eprintf_ev : forall ps rs, exists outs,
  mrpure (r_eprintf ps) rs = Some (tt, ms_set_log (ms_log rs ++ outs) rs) /\ evws outs = evw 2 (concat ps).
Proof.
  intros ps rs. unfold r_eprintf.
  destruct (r_epieces_ev ps [] rs) as (o1 & buf' & E1 & V1).
  destruct (r_efwrite_ev buf' (ms_set_log (ms_log rs ++ o1) rs)) as (o2 & E2 & V2).
  exists (o1 ++ o2). split.
  - rewrite (mrpure_bind _ _ rs buf' _ E1), E2, ms_set_log_set_log. cbn [ms_log ms_set_log].
    rewrite app_assoc. reflexivity.
  - rewrite evws_app, V2, V1. reflexivity.
Qed.

Section Stderr.
Variable nameok : Fs.Fs -> Prop.
Variable ne : node -> Model -> Prop.
Hypothesis NE_NOMEM : forall n mo, ne n mo -> no_enomemG n mo.

Local Notation RMiE := (RMiE nameok ne).
Local Notation SR := (SR nameok).

(** A plain stderr action whose events are [evw 2 t], the state, model and word kept, against a reference action
    that only appends chunks whose events are those. *)
Lemma RMiE_stderr : forall {A B} (m1 : M GSt A) (m2 : M MSt B) (t : list Z),
  (forall s mo w, mspecW no_enomemG (fun _ => True) (fun s0 mo0 w0 tr0 => (s0 = s /\ mo0 = mo /\ w0 = w) /\ tr0 = [])
                    m1 (fun _ s1 mo1 w1 tr1 => (s1 = s /\ mo1 = mo /\ w1 = w) /\ tr1 = [] ++ evw 2 t)) ->
  (forall rs, exists b outs, mrpure m2 rs = Some (b, ms_set_log (ms_log rs ++ outs) rs) /\ evws outs = evw 2 t) ->
  RMiE (fun _ _ => True) m1 m2.
Proof.
  intros A B m1 m2 t H1 H2. apply (RMiE_W nameok ne). intros s mo w rs HS.
  eapply mspecW_conseq; [eapply (mspecW_ne_mono no_enomemG ne); [exact NE_NOMEM| exact (H1 s mo w)]| |].
  - intros s0 mo0 w0 tr0 (-> & -> & -> & ->). split; [auto| reflexivity].
  - intros a s1 mo1 w1 tr1 ((-> & -> & ->) & ->). destruct (H2 rs) as (b & outs & E & V).
    exists b, (ms_set_log (ms_log rs ++ outs) rs). split; [exact E|]. split; [exact I|].
    split; [exists outs; split; [reflexivity| rewrite V; reflexivity]|].
    split; [|reflexivity]. destruct HS as (Hg & R1 & R2 & R3). split; [exact Hg|]. destruct rs. split; [exact R1|]. split; [exact R2| exact R3].
Qed.

Lemma RMiE_efwrite : forall bs, zlength bs < 2 ^ 61 -> RMiE (fun _ _ => True) (stderr_fwrite bs) (r_efwrite bs).
Proof.
  intros bs Hb. apply (RMiE_stderr _ _ bs).
  - intros s mo w. exact (stderr_fwrite_W (fun _ => True) bs [] (fun s1 mo1 w1 => s1 = s /\ mo1 = mo /\ w1 = w) Hb).
  - intros rs. destruct (r_efwrite_ev bs rs) as (outs & E & V). exists tt, outs. auto.
Qed.

Lemma RMiE_eprintf : forall ps, Forall (fun p => zlength p < 2 ^ 61) ps ->
  RMiE (fun _ _ => True) (stderr_fprintf ps) (r_eprintf ps).
Proof.
  intros ps Hps. apply (RMiE_stderr _ _ (concat ps)).
  - intros s mo w. exact (stderr_fprintf_W (fun _ => True) ps [] (fun s1 mo1 w1 => s1 = s /\ mo1 = mo /\ w1 = w) Hps).
  - intros rs. destruct (r_eprintf_ev ps rs) as (outs & E & V). exists tt, outs. auto.
Qed.

Section Perror.
Context {CE__ : Ceiling}.
Variable strerror : Z -> list Z.
Hypothesis STRERR_LEN : forall e, zlength (strerror e) < 2 ^ 61.

Lemma RMiE_perror : forall msg e, zlength msg < 2 ^ 61 ->
  RMiE (fun _ _ => True) (mg_perror strerror msg e) (r_perror strerror msg e).
Proof.
  intros msg e Hm. unfold mg_perror, r_perror.
  assert (Hc : forall c, RMiE (fun _ _ => True) (stderr_fwrite [c]) (r_efwrite [c]))
    by (intros c; apply RMiE_efwrite; unfold zlength; cbn; lia).
  apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True).
  - destruct (zlen msg =? 0); [apply (RMiE_ret nameok ne); exact I|].
    apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True); [apply RMiE_efwrite; exact Hm|]. intros ? ? _.
    apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True); [apply Hc|]. intros ? ? _. apply Hc.
  - intros ? ? _. apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True); [apply RMiE_efwrite; apply STRERR_LEN|].
    intros ? ? _. apply Hc.
Qed.

End Perror.
End Stderr.
