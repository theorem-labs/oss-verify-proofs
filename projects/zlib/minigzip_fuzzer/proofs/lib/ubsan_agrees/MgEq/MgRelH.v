(** * MgEq.MgRelH — S5's harness lockstep: one call of the plain minigzip_fuzzer against the reference's (       ,
      2026-11-03; S5 P5, gzio's GzM/MRelH in minigzip's form)

    MgHarnessG's [mgg_fuzz_one] at the plain instance (       's [mg_fuzz_one], by [mgg_fuzz_one_is_mg]) and at the
    reference's ([mg_fuzz_one_r]), related by MgSound's [RMiE].  The FILE / stderr / unlink actions are MgSoundS /
    MgSoundE / MgSoundO's; the gz calls are taken in GzM/MRel's shapes as section hypotheses, with what the walk
    needs carried on the plain handle:
    - [IOKm] (MRelWA's IOK: gzwrite's input rule), [RKo] (MRelRA: gzclose's read side), and
    - [MBo]: the handle's message is short, so [error(gzerror(..))]'s pieces are within MgPDStdio's 2^61 bound.
      GzM/MRel's results do not carry it; it is an obligation of the gz walk ([H_gzopen] / [H_gzwrite]).
    - file_uncompress is [H_UNC] as a whole: its route (IJUNK: Route I lockstep or Route S summary) is the TL's call.
    The harness opens only its two sealed names, which [open_pathb] admits. *)

From Stdlib Require Import ZArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes MuslSealMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzStdioMg GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel MRelO MRelRA.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgPDNodes MgRef MgHarnessG MgSoundStmt MgSound MgSoundF MgSoundO MgSoundS MgSoundE MgSoundZ.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* What the walk carries on a handle                                         *)
(* ------------------------------------------------------------------------- *)

(** MRelWA's [IOK] (a local notation there).  zlib 1.4 (      , 2026-11-12; S1's kit m1-gzm-rel): on a write handle
    next_in points into [in] and the pending input lies in it ([MRelW1.ins]); the 1.3.1 form named the error. *)
Definition IOKm {ptr DS IS} (f : option (gzst ptr DS IS)) : Prop :=
  match f with
  | Some g => g_mode g = GZ_WRITE -> in_user g = false /\ MRelW1.ins g
  | None => True
  end.

(** The handle's message is short, and so is its path (gz_error builds a message from the path). *)
Definition MBo {ptr DS IS} (f : option (gzst ptr DS IS)) : Prop :=
  match f with
  | Some g => (match g_msg g with Some (_, m) => zlength m < 2 ^ 60 | None => True end)
              /\ zlength (snd (g_path g)) < 2 ^ 59
  | None => True
  end.

Lemma Ropt_RGo : forall {p1 p2 DS1 DS2 IS1 IS2} (RD : DS1 -> DS2 -> Prop) (RI : IS1 -> IS2 -> Prop)
    (f1 : option (gzst p1 DS1 IS1)) (f2 : option (gzst p2 DS2 IS2)),
  Ropt (RG RD RI) f1 f2 -> RGo RD RI f1 f2.
Proof. intros p1 p2 DS1 DS2 IS1 IS2 RD RI [g1|] [g2|] H; exact H. Qed.

Lemma RGo_wr_ok : forall {p1 p2 DS1 DS2 IS1 IS2} (RD : DS1 -> DS2 -> Prop) (RI : IS1 -> IS2 -> Prop)
    (f1 : option (gzst p1 DS1 IS1)) (f2 : option (gzst p2 DS2 IS2)),
  RGo RD RI f1 f2 -> mgg_wr_handle_ok f1 = mgg_wr_handle_ok f2.
Proof.
  intros p1 p2 DS1 DS2 IS1 IS2 RD RI [g1|] [g2|] H; cbn in H; try contradiction; [|reflexivity].
  pose proof (rg_c _ _ _ _ H) as C. unfold mgg_wr_handle_ok, in_off.
  rewrite (rc_ain _ _ C), (rc_src _ _ C), (rc_size _ _ C). reflexivity.
Qed.

Lemma RGo_gzerror : forall {p1 p2 DS1 DS2 IS1 IS2} (RD : DS1 -> DS2 -> Prop) (RI : IS1 -> IS2 -> Prop)
    (f1 : option (gzst p1 DS1 IS1)) (f2 : option (gzst p2 DS2 IS2)),
  RGo RD RI f1 f2 -> gzerror f1 = gzerror f2.
Proof.
  intros p1 p2 DS1 DS2 IS1 IS2 RD RI [g1|] [g2|] H; cbn in H; try contradiction; [|reflexivity].
  pose proof (rg_c _ _ _ _ H) as C. unfold gzerror, not_rw.
  rewrite (rc_mode _ _ C), (rc_err _ _ C).
  pose proof (rc_msg _ _ C) as Em.
  destruct (g_msg g1) as [[q1 m1]|], (g_msg g2) as [[q2 m2]|]; cbn in Em; try discriminate Em;
    [injection Em as ->|]; reflexivity.
Qed.

Lemma zlength_cstr : forall l, zlength (cstr l) <= zlength l.
Proof.
  induction l as [|x l IH]; cbn [cstr]; [unfold zlength; cbn; lia|].
  destruct (x =? 0); unfold zlength in *; cbn [length]; lia.
Qed.

Lemma pieces_error_ok : forall m, zlength m < 2 ^ 60 -> Forall (fun p => zlength p < 2 ^ 61) (pieces_error m).
Proof. intros m Hm. unfold pieces_error. repeat constructor; try (unfold zlength; cbn; lia). lia. Qed.

Lemma pieces_cant_gzopen_ok : forall m, zlength m < 2 ^ 60 ->
  Forall (fun p => zlength p < 2 ^ 61) (pieces_cant_gzopen m).
Proof. intros m Hm. unfold pieces_cant_gzopen. repeat constructor; try (unfold zlength; cbn; lia). lia. Qed.

(** The message error() prints of a short handle (or a literal, or NULL) is short. *)
Lemma err_msg_ok : forall {ptr DS IS} (f : option (gzst ptr DS IS)), MBo f ->
  zlength (match fst (gzerror f) with Some s => cstr s | None => NULL_STR end) < 2 ^ 60.
Proof.
  intros ptr DS IS [g|] H; cbn [gzerror fst]; [|unfold zlength; cbn; lia].
  destruct (not_rw g); [unfold zlength; cbn; lia|]. cbn [fst].
  eapply Z.le_lt_trans; [apply zlength_cstr|].
  destruct (g_err g =? Z_MEM_ERROR); [unfold zlength; cbn; lia|].
  cbn in H. destruct H as [H _]. destruct (g_msg g) as [[q m]|]; [exact H| unfold zlength; cbn; lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* The lockstep                                                              *)
(* ------------------------------------------------------------------------- *)

Section H.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Hypothesis STRERR_LEN : forall e, zlength (strerror e) < 2 ^ 61.
Variable nameok : Fs.Fs -> Prop.
Variable ne : node -> Model -> Prop.
Hypothesis NE_NOMEM : forall n mo, ne n mo -> no_enomemG n mo.
Hypothesis NAMEOK_OPEN : forall fs p fl, nameok fs -> nameok (open_fs fs p fl).
Hypothesis NAMEOK_SET : forall fs i d, nameok fs -> nameok (Fs.fs_set_ino_data fs i d).
Hypothesis NAMEOK_REM : forall fs p, nameok fs -> nameok (unlink_fs fs p false).
Variable RI : GISR -> MRIS -> Prop.

Local Notation ops1 := (gr_opsMg vsnprintf).
Local Notation ops2 := (mrefops vsnprintf).
Local Notation RMiE := (RMiE nameok ne).
Local Notation RGo := (RGo RDz RI).
Local Notation RG := (RG RDz RI).

(** The gz calls the compress side makes, in GzM/MRel's shapes, with [IOKm] / [RKo] / [MBo] carried. *)
Hypothesis H_gzopen : forall mode,
  RMiE (fun f1 f2 => RGo f1 f2 /\ IOKm f1 /\ RKo f1 /\ MBo f1) (gzopen ops1 OUT_NAME mode) (gzopen ops2 OUT_NAME mode).
Hypothesis H_gzwrite : forall f1 f2 buf len, RGo f1 f2 -> IOKm f1 -> RKo f1 -> MBo f1 -> 0 <= len <= zlen buf ->
  RMiE (fun r1 r2 => Ro RG r1 r2 /\ IOKm (fst r1) /\ RKo (fst r1) /\ MBo (fst r1))
       (gzwrite ops1 gfuel f1 buf len) (gzwrite ops2 gfuel f2 buf len).
Hypothesis H_gzclose : forall f1 f2, RGo f1 f2 -> RKo f1 ->
  RMiE (Ro RG) (gzclose ops1 gfuel f1) (gzclose ops2 gfuel f2).

(** The sealed names: nonempty, shorter than PATH_MAX, and short messages. *)
Lemma in_name_ok : bytes_of (sealZ IN_NAME) <> [] /\ (length (bytes_of (sealZ IN_NAME)) < path_max)%nat.
Proof. apply sealZ_ok. vm_compute. reflexivity. Qed.

Lemma RMiE_fopen_in : forall wr, RMiE (Rsum RF eq) (mg_fopen_at IN_NAME wr) (r_fopen_at IN_NAME wr).
Proof.
  intros wr. unfold mg_fopen_at, r_fopen_at. destruct in_name_ok as [H1 H2].
  eapply RMiE_fopen; first [exact NE_NOMEM | exact NAMEOK_OPEN | assumption].
Qed.

Lemma RMiE_error : forall msg1 msg2,
  msg1 = msg2 -> zlength (match msg1 with Some s => cstr s | None => NULL_STR end) < 2 ^ 60 ->
  RMiE (fun _ _ => True) (mgg_error stderr_fprintf msg1) (mgg_error r_eprintf msg2).
Proof.
  intros msg1 msg2 <- Hm. unfold mgg_error.
  apply (RMiE_eprintf nameok ne NE_NOMEM). apply pieces_error_ok. exact Hm.
Qed.

Lemma lit_ok : forall s, zlength (match Some (str s) with Some s => cstr s | None => NULL_STR end) < 2 ^ 60 ->
  zlength (match Some (str s) with Some s => cstr s | None => NULL_STR end) < 2 ^ 60.
Proof. auto. Qed.

Local Ltac lit := vm_compute; reflexivity.

Lemma R_compress_loop : forall fuel fin rf out1 out2, RF fin rf -> RGo out1 out2 -> IOKm out1 -> RKo out1 -> MBo out1 ->
  RMiE (fun a b => RF (fst a) (fst b) /\ RGo (snd a) (snd b) /\ RKo (snd a))
       (mgg_compress_loop ops1 gfuel mg_fread stderr_fprintf fuel fin out1)
       (mgg_compress_loop ops2 gfuel r_fread r_eprintf fuel rf out2).
Proof.
  induction fuel as [|fuel IH]; intros fin rf out1 out2 HF HG HI HK HM; cbn [mgg_compress_loop];
    [apply (RMiE_unr nameok ne)|].
  apply (RMiE_bind nameok ne) with (Ra := RFR); [apply (RMiE_fread nameok ne); exact HF|].
  intros [bs fin'] [bs' rf'] [Hb HF']. cbn [fst snd] in Hb, HF'. subst bs'. cbv beta iota.
  apply RMiE_if; [apply (RMiE_ret nameok ne); split; [exact HF'| split; assumption]|].
  apply (RMiE_bind nameok ne) with (Ra := fun r1 r2 => Ro RG r1 r2 /\ IOKm (fst r1) /\ RKo (fst r1) /\ MBo (fst r1));
    [apply H_gzwrite; [exact HG| exact HI| exact HK| exact HM| unfold zlen; lia]|].
  intros [o1 r1] [o2 r2] ((HR & Er) & HI' & HK' & HM'). cbn [fst snd] in HR, Er, HI', HK', HM'. subst r2.
  apply Ropt_RGo in HR. cbv beta iota.
  rewrite (RGo_wr_ok _ _ _ _ HR).
  apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
    [unfold massert; apply RMiE_if; [apply (RMiE_ret nameok ne); exact I| apply (RMiE_unr nameok ne)]|].
  intros ? ? _. apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True).
  - apply RMiE_if; [apply (RMiE_ret nameok ne); exact I|].
    apply RMiE_error; [rewrite (RGo_gzerror _ _ _ _ HR); reflexivity| apply err_msg_ok; exact HM'].
  - intros ? ? _. apply IH; assumption.
Qed.

Lemma R_gz_compress : forall fuel fin rf out1 out2, RF fin rf -> RGo out1 out2 -> IOKm out1 -> RKo out1 -> MBo out1 ->
  RMiE (fun _ _ => True)
       (mgg_gz_compress ops1 gfuel mg_fread mg_fclose stderr_fprintf fuel fin out1)
       (mgg_gz_compress ops2 gfuel r_fread r_fclose r_eprintf fuel rf out2).
Proof.
  intros fuel fin rf out1 out2 HF HG HI HK HM. unfold mgg_gz_compress.
  apply (RMiE_bind nameok ne) with (Ra := fun a b => RF (fst a) (fst b) /\ RGo (snd a) (snd b) /\ RKo (snd a));
    [apply R_compress_loop; assumption|].
  intros [fin1 o1] [rf1 o2] (HF1 & HG1 & HK1). cbn [fst snd] in HF1, HG1, HK1. cbv beta iota.
  apply (RMiE_bind nameok ne) with (Ra := eq); [eapply RMiE_fclose; first [exact NE_NOMEM | exact NAMEOK_SET | exact HF1]|].
  intros ? ? _. apply (RMiE_bind nameok ne) with (Ra := Ro RG); [apply H_gzclose; assumption|].
  intros [c1 rc1] [c2 rc2] [_ Erc]. cbn [snd] in Erc. subst rc2. cbv beta iota.
  apply RMiE_if; [apply (RMiE_ret nameok ne); exact I|]. apply RMiE_error; [reflexivity| lit].
Qed.

Lemma R_file_compress : forall fuel mode,
  RMiE eq (mgg_file_compress ops1 gfuel mg_fopen_at mg_fread mg_fclose (mg_perror strerror) mg_unlink stderr_fprintf
             fuel mode)
          (mg_file_compress_r strerror vsnprintf gfuel fuel mode).
Proof.
  intros fuel mode. unfold mg_file_compress_r, mgg_file_compress.
  apply (RMiE_bind nameok ne) with (Ra := Rsum RF eq); [apply RMiE_fopen_in|].
  intros [fin|e1] [rf|e2] H; cbn in H; try contradiction.
  - apply (RMiE_bind nameok ne) with (Ra := fun f1 f2 => RGo f1 f2 /\ IOKm f1 /\ RKo f1 /\ MBo f1); [apply H_gzopen|].
    intros o1 o2 (HG & HI & HK & HM). destruct o1 as [g1|], o2 as [g2|]; cbn in HG; try contradiction.
    + apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True); [apply R_gz_compress; assumption|].
      intros ? ? _. apply (RMiE_bind nameok ne) with (Ra := eq);
        [unfold mg_unlink, r_unlink; apply (RMiE_unlinkW nameok ne NAMEOK_REM)|].
      intros ? ? _. apply (RMiE_ret nameok ne). reflexivity.
    + apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
        [apply (RMiE_eprintf nameok ne NE_NOMEM); apply pieces_cant_gzopen_ok; lit|].
      intros ? ? _. apply (RMiE_bind nameok ne) with (Ra := eq);
        [eapply RMiE_fclose; first [exact NE_NOMEM | exact NAMEOK_SET | exact H]|].
      intros ? ? _. apply (RMiE_ret nameok ne). reflexivity.
  - subst e2. apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
      [apply (RMiE_perror nameok ne NE_NOMEM strerror STRERR_LEN); lit|].
    intros ? ? _. apply (RMiE_ret nameok ne). reflexivity.
Qed.

Lemma R_check_loop : forall fuel d f rf off, RF f rf ->
  RMiE RF (mgg_check_loop mg_fread fuel d f off) (mgg_check_loop r_fread fuel d rf off).
Proof.
  induction fuel as [|fuel IH]; intros d f rf off HF; cbn [mgg_check_loop]; [apply (RMiE_unr nameok ne)|].
  apply (RMiE_bind nameok ne) with (Ra := RFR); [apply (RMiE_fread nameok ne); exact HF|].
  intros [bs f1] [bs' rf1] [Hb HF1]. cbn [fst snd] in Hb, HF1. subst bs'. cbv beta iota.
  apply RMiE_if; [apply (RMiE_ret nameok ne); exact HF1|].
  apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
    [unfold massert; apply RMiE_if; [apply (RMiE_ret nameok ne); exact I| apply (RMiE_unr nameok ne)]|].
  intros ? ? _. apply IH. exact HF1.
Qed.

(** file_uncompress as a whole (its route is the TL's call:         22:16Z). *)
Hypothesis H_UNC : forall fuel,
  RMiE eq (mgg_file_uncompress ops1 gfuel true mg_fopen_at mg_fwrite mg_fclose (mg_perror strerror) mg_unlink
             stderr_fprintf fuel)
          (mg_file_uncompress_r strerror vsnprintf gfuel fuel).

(** ONE CALL: the plain harness (MgHarnessG at        's actions) against the reference's. *)
Theorem R_fuzz_one : forall d,
  RMiE eq (mgg_fuzz_one ops1 gfuel true mg_fopen_at mg_fread mg_fwrite mg_fclose (mg_perror strerror) mg_unlink
             stderr_fprintf d)
          (mg_fuzz_one_r strerror vsnprintf gfuel d).
Proof.
  intros d. unfold mg_fuzz_one_r, mgg_fuzz_one.
  apply RMiE_if; [apply (RMiE_ret nameok ne); reflexivity|]. cbv zeta.
  apply (RMiE_bind nameok ne) with (Ra := Rsum RF eq); [apply RMiE_fopen_in|].
  intros [f|e1] [rf|e2] H; cbn in H; try contradiction.
  - apply (RMiE_bind nameok ne) with (Ra := RFR); [eapply RMiE_fwrite; first [exact NAMEOK_SET | exact H]|].
    intros [w f1] [w' rf1] [Hw HF1]. cbn [fst snd] in Hw, HF1. subst w'. cbv beta iota.
    apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
      [apply RMiE_if; [apply (RMiE_ret nameok ne); exact I| apply RMiE_error; [reflexivity| lit]]|].
    intros ? ? _. apply (RMiE_bind nameok ne) with (Ra := eq);
      [eapply RMiE_fclose; first [exact NE_NOMEM | exact NAMEOK_SET | exact HF1]|].
    intros r1 r2 <-. apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
      [apply RMiE_if; [apply (RMiE_ret nameok ne); exact I| apply RMiE_error; [reflexivity| lit]]|].
    intros ? ? _. apply (RMiE_bind nameok ne) with (Ra := eq); [apply R_file_compress|].
    (* mgz-ag1: the fixed harness (20a1fa55) reads back only after file_uncompress returned 0 *)
    intros rc rc' <-. apply RMiE_if; [|apply (RMiE_ret nameok ne); reflexivity].
    apply (RMiE_bind nameok ne) with (Ra := eq); [apply H_UNC|]. intros ru ru' <-.
    apply RMiE_if; [|apply (RMiE_ret nameok ne); reflexivity].
    apply (RMiE_bind nameok ne) with (Ra := Rsum RF eq); [apply RMiE_fopen_in|].
    intros [g|e3] [rg|e4] H2; cbn in H2; try contradiction.
    + apply (RMiE_bind nameok ne) with (Ra := RF); [apply R_check_loop; exact H2|].
      intros g1 rg1 HG1. apply (RMiE_bind nameok ne) with (Ra := eq);
        [eapply RMiE_fclose; first [exact NE_NOMEM | exact NAMEOK_SET | exact HG1]|].
      intros r3 r4 <-. apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
        [apply RMiE_if; [apply (RMiE_ret nameok ne); exact I| apply RMiE_error; [reflexivity| lit]]|].
      intros ? ? _. apply (RMiE_ret nameok ne). reflexivity.
    + subst e4. apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
        [apply (RMiE_perror nameok ne NE_NOMEM strerror STRERR_LEN); lit|].
      intros ? ? _. apply (RMiE_ret nameok ne). reflexivity.
  - subst e2. apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True);
      [apply (RMiE_perror nameok ne NE_NOMEM strerror STRERR_LEN); lit|].
    intros ? ? _. apply (RMiE_ret nameok ne). reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* SOUND (P6): MgSoundStmt's statement of record                            *)
(* ------------------------------------------------------------------------- *)

Theorem sound_P_mg :
  SIM_CALL_SOUND_P ops1 strerror gfuel (fun _ _ => True) nameok (mg_ref_call strerror vsnprintf gfuel) ne.
Proof.
  intros d s mo w tr r s' mo' w' (_ & G1 & G2 & Hn) Hp.
  rewrite <- mgg_fuzz_one_is_mg in Hp.
  set (rs0 := mg_ref_init (m_fds mo) (m_fs mo) w).
  assert (HS : SR nameok s mo w rs0) by (unfold SR; repeat split; assumption).
  destruct (R_fuzz_one d s mo w rs0 tr r s' mo' w' HS Hp) as (b & rs' & Er & <- & (outs & El & ->) & HS' & _).
  destruct HS' as ((G1' & G2' & Hn') & R1' & R2' & R3').
  exists outs. split; [|split; [reflexivity| unfold call_pre; repeat split; assumption]].
  unfold mg_ref_call. fold rs0. rewrite Er. rewrite El, R1', R2', R3'. reflexivity.
Qed.

(**        's SIMW (MgPDHarness 5a27ecb2) at this section: SOUND_P from [call_pre_mg] (MgEqStmt's [call_pre] at
    ainv := True, unfolded) to [call_pre_mg] again, plus: the call keeps stdout's state (TL 22:55Z item 3). *)
Theorem sound_P_so_mg : forall d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b) d -> (gs_fds s = m_fds mo /\ gs_fs s = m_fs mo /\ nameok (m_fs mo)) ->
  wpathP (Pn ne) (mg_fuzz_one ops1 gfuel strerror d s) mo w tr (Exc.Ok (r, s')) mo' w' ->
  exists outs, mg_ref_call strerror vsnprintf gfuel d (m_fds mo) (m_fs mo) w = Some (r, outs, m_fds mo', m_fs mo', w')
    /\ tr = evws outs /\ Prog.ps_so (gs_p s') = Prog.ps_so (gs_p s)
    /\ (gs_fds s' = m_fds mo' /\ gs_fs s' = m_fs mo' /\ nameok (m_fs mo')).
Proof.
  intros d s mo w tr r s' mo' w' _ (G1 & G2 & Hn) Hp.
  rewrite <- mgg_fuzz_one_is_mg in Hp.
  set (rs0 := mg_ref_init (m_fds mo) (m_fs mo) w).
  assert (HS : SR nameok s mo w rs0) by (unfold SR; repeat split; assumption).
  destruct (R_fuzz_one d s mo w rs0 tr r s' mo' w' HS Hp) as (b & rs' & Er & <- & (outs & El & ->) & HS' & Hso).
  destruct HS' as ((G1' & G2' & Hn') & R1' & R2' & R3').
  exists outs. split; [|split; [reflexivity| split; [exact Hso| repeat split; assumption]]].
  unfold mg_ref_call. fold rs0. rewrite Er. rewrite El, R1', R2', R3'. reflexivity.
Qed.

End H.
