(** * MgEq.MgPDHarness — the harness's word spec from SOUND: S9's [H_RUN] (       , 2026-11-03;         22:05Z took
      the offer; gzio's PlainE0/GzEq/PDHarness)

    [H_RUN_mg] is MgEq/MgCanonRow's [H_RUN] at minigzip's adapter ([run_mg] over GzOblMg's [gr_opsMg], the line
    writer [emit_out_mg]), at the node fact [ne] (a section variable with [NE_NOMEM]), from:
    - [SIMW]: one call's simulation on the [Pn ne] word paths (       's S5, MgSoundStmt's [SIM_CALL_SOUND_P] at
      ainv := True and S2's [mg_ref_call]), with the one conjunct the composition needs beyond it: the call keeps
      stdout's state (a call writes only to stderr, which musl does not buffer);
    - [NOEXIT]: a call's tree has no exit node (gzio's GzM/MNoExit [noexit], whose text is copied here).
    The pieces, as gzio's: [wpathP_twfW] (a tree with no exit meets twfW's post if every word path ending in [Ok]
    does), [fuzz_one_W] (one call: its writes are the reference's), [emit_W] (one adapter line: the first written at
    once, later ones buffered; MgPDStdio's emits), [run_calls_W] (the later calls, buffered phase), and [H_RUN_mg]
    (the payload's copy, the first call and line, the later calls, the free).  Unlike gzio's, a call writes (its
    stderr chunks), so the trace so far is the early chunks [E] and the buffered bytes [B] ([SOM]).  No heap
    invariant: on [Pn ne] paths the plain malloc answers NULL only at an overflowing size.  No Axiom, no Admitted.
    NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOpenMg GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgDrvDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgNodesMF MgPDW MgPDNodes MgPDMalloc MgPDStdio MgPDPaths MgRef MgCanon MgPDDriver.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(* ------------------------------------------------------------------------- *)
(* Trees with no exit node; word paths give twfW                             *)
(* ------------------------------------------------------------------------- *)

(** gzio's GzM/MNoExit text. *)
Definition not_exit (n : node) : Prop := match n with NExit _ => False | _ => True end.

Fixpoint noexit {R} (t : itree node R) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => not_exit n /\ forall rsp, noexit (k rsp)
  | Pick k => forall bs, noexit (k bs)
  end.

Section Paths.
Variable ne : node -> Model -> Prop.
Variable X : list event -> Prop.

Lemma wpathP_twfW : forall {R} (t : itree node (exc R)) mo w tr0 (Post : R -> Model -> rword -> list event -> Prop),
  noexit t ->
  (forall tr r mo' w', wpathP (Pn ne) t mo w tr (Ok r) mo' w' -> Post r mo' w' (tr0 ++ tr)) ->
  twfW ne X t mo w tr0 Post.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo w tr0 Post Hne H; cbn [twfW].
  - destruct r0 as [|a]; [exact I|]. rewrite <- (app_nil_r tr0). apply H. cbn. auto.
  - destruct Hne as [Hn Hk]. split.
    + intros code mo' Hex. destruct n; try contradiction; destruct Hex.
    + intros rsp mo' evs (HP & Hst & Hb). apply IH; [apply Hk|].
      intros tr r mo'' w'' Hp. rewrite <- app_assoc. apply H. cbn [wpathP]. split; [exact HP|].
      exists rsp, mo', evs, tr. split; [exact Hst|]. split; [reflexivity|].
      unfold wbit, wrest in *. destruct (fs_refusable n mo); [split; [exact Hb| exact Hp]| exact Hp].
  - intros bs. apply IH; [apply Hne|]. intros tr r mo' w' Hp. apply H. cbn [wpathP]. exists bs. exact Hp.
Qed.

End Paths.

Lemma evws_app : forall (a b : list (Z * list Z)), evws (a ++ b) = evws a ++ evws b.
Proof. intros a b. unfold evws. rewrite map_app, concat_app. reflexivity. Qed.

Definition line_ok (l : list Z) : Prop := l = [48; 10] \/ l = [45; 49; 10].

Lemma zlength_lines : forall L, Forall line_ok L -> zlength (concat L) <= 3 * Z.of_nat (length L).
Proof.
  induction L as [|l L IH]; intros H; [unfold zlength; cbn; lia|].
  inversion H as [|l' L' Hl HL E]; subst. cbn [concat length]. rewrite zlen_app.
  specialize (IH HL). destruct Hl as [->| ->]; unfold zlength at 1; cbn [length Z.of_nat]; lia.
Qed.

Lemma calls_pos : forall c, (1 <= Z.to_nat (Z.land c 3 + 1) <= 4)%nat.
Proof.
  intros c. pose proof (Z.land_ones c 2 ltac:(lia)) as E. change (Z.ones 2) with 3 in E. rewrite E.
  pose proof (Z.mod_pos_bound c (2 ^ 2) ltac:(lia)). change (2 ^ 2) with 4 in *. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The harness                                                               *)
(* ------------------------------------------------------------------------- *)

Section Harness.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable nameok : Fs -> Prop.
Variable ne : node -> Model -> Prop.
Hypothesis NE_NOMEM : forall n mo, ne n mo -> no_enomemG n mo.

Local Notation gops := (gr_opsMg vsnprintf).
Local Notation rcall := (mg_ref_call gm_strerrorW vsnprintf gfuel).
Local Notation rcalls := (mg_calls gm_strerrorW vsnprintf gfuel).

(** A call's starting state (MgEqStmt's [call_pre] at ainv := True). *)
Definition call_pre_mg (s : GSt) (mo : Model) : Prop :=
  gs_fds s = m_fds mo /\ gs_fs s = m_fs mo /\ nameok (m_fs mo).

(** SOUND on the [Pn ne] word paths (MgSoundStmt's SIM_CALL_SOUND_P), plus: the call keeps stdout's state. *)
Hypothesis SIMW : forall d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b) d -> call_pre_mg s mo ->
  wpathP (Pn ne) (mg_fuzz_one gops gfuel gm_strerrorW d s) mo w tr (Ok (r, s')) mo' w' ->
  exists outs, rcall d (m_fds mo) (m_fs mo) w = Some (r, outs, m_fds mo', m_fs mo', w')
    /\ tr = evws outs /\ ps_so (gs_p s') = ps_so (gs_p s) /\ call_pre_mg s' mo'.

(** A call issues no exit. *)
Hypothesis NOEXIT : forall d s, noexit (mg_fuzz_one gops gfuel gm_strerrorW d s).

Lemma call_pre_mg_so : forall s mo so, call_pre_mg s mo -> call_pre_mg (set_p (set_so_ps so (gs_p s)) s) mo.
Proof. intros s mo so H. exact H. Qed.

Section X.
Variable X : list event -> Prop.

(** One call, from SIMW: its writes are the reference's, stdout's state is kept, [call_pre_mg] again. *)
Lemma fuzz_one_W : forall d s0 mo0 w0 tr0, Forall (fun b => 0 <= b) d -> call_pre_mg s0 mo0 ->
  mspecW ne X (fun s mo w tr => s = s0 /\ mo = mo0 /\ w = w0 /\ tr = tr0) (mg_fuzz_one gops gfuel gm_strerrorW d)
    (fun r s mo w tr => exists outs, tr = tr0 ++ evws outs /\ ps_so (gs_p s) = ps_so (gs_p s0)
       /\ rcall d (m_fds mo0) (m_fs mo0) w0 = Some (r, outs, m_fds mo, m_fs mo, w) /\ call_pre_mg s mo).
Proof using SIMW NOEXIT.
  intros d s0 mo0 w0 tr0 Hd Hpre s mo w tr (-> & -> & -> & ->). apply wpathP_twfW; [apply NOEXIT|].
  intros tr [r s'] mo' w' Hp. destruct (SIMW d s0 mo0 w0 tr r s' mo' w' Hd Hpre Hp) as (outs & Href & -> & Hso & Hpre').
  exists outs. cbn [fst snd]. auto.
Qed.

(** stdout's state and the trace: [fd] says whether the first line is out; [E] the chunks written so far, [B] the
    buffered bytes. *)
Definition SOM (tr0 : list event) (fd : bool) (E : list (Z * list Z)) (B : list Z) (s : GSt) (tr : list event)
    : Prop :=
  ps_so (gs_p s) = (if fd then mkStdout true B false false else stdout_init) /\ tr = tr0 ++ evws E
  /\ (fd = false -> B = []).

Local Notation mspecG := (mspecW no_enomemG X).

(** One adapter line: the first one is written at once, a later one is buffered. *)
Lemma emit_W : forall tr0 fd E B l s0 mo0 w0 tr1, SOM tr0 fd E B s0 tr1 -> zlength B + 3 <= STDOUT_BUFSIZ ->
  mspecG (fun s mo w tr => s = s0 /\ mo = mo0 /\ w = w0 /\ tr = tr1) (emit_out_mg l)
    (fun _ s mo w tr => line_ok l /\ mo = mo0 /\ w = w0
       /\ SOM tr0 true (if fd then E else E ++ [(1, l)]) (if fd then B ++ l else []) s tr
       /\ s = set_p (set_so_ps (ps_so (gs_p s)) (gs_p s0)) s0).
Proof.
  intros tr0 fd E B l s0 mo0 w0 tr1 HS HB. unfold emit_out_mg.
  set (Ks := fun p : PState => p = set_so_ps (ps_so p) (gs_p s0)).
  assert (HKs : forall v p, Ks p -> Ks (set_so_ps v p)).
  { unfold Ks. intros v p ->. reflexivity. }
  assert (HK0 : Ks (gs_p s0)). { unfold Ks. destruct (gs_p s0). reflexivity. }
  set (Km := fun mo w => mo = mo0 /\ w = w0).
  set (POST := fun s tr => SOM tr0 true (if fd then E else E ++ [(1, l)]) (if fd then B ++ l else []) s tr).
  assert (Hlift : forall so1 so2 tr3 (c : Monad.M PState unit),
            ps_so (gs_p s0) = so1 ->
            mspecW no_enomemG X (SoA ps_so Ks Km so1 tr1) c (fun _ => SoA ps_so Ks Km so2 tr3) ->
            (forall s, ps_so (gs_p s) = so2 -> POST s tr3) ->
            line_ok l ->
            mspecG (fun s mo w tr => s = s0 /\ mo = mo0 /\ w = w0 /\ tr = tr1) (lift c)
              (fun _ s mo w tr => line_ok l /\ mo = mo0 /\ w = w0 /\ POST s tr
                 /\ s = set_p (set_so_ps (ps_so (gs_p s)) (gs_p s0)) s0)).
  { intros so1 so2 tr3 c E1 Hc HSO Hl.
    eapply mspecW_conseq; [apply (mspecW_lift_at X c s0 (SoA ps_so Ks Km so1 tr1)); exact Hc| |].
    - intros s mo w tr (-> & -> & -> & ->). split; [reflexivity|]. unfold SoA, Km. splits; auto.
    - intros u s mo w tr (p & -> & HKp & (Hm & Hw) & Hso & ->). unfold Ks in HKp. rewrite HKp.
      cbn [set_p gs_p]. rewrite Hso. split; [exact Hl|]. split; [exact Hm|]. split; [exact Hw|].
      split; [apply HSO; reflexivity| reflexivity]. }
  destruct HS as (Hso & Htr & HB0).
  unfold emit_model_mg. destruct (list_eq_dec Z.eq_dec l [48; 10]) as [Eq|NE].
  - subst l. destruct fd.
    + eapply (Hlift (mkStdout true B false false) (mkStdout true (B ++ [48; 10]) false false) tr1);
        [exact Hso| | |left; reflexivity].
      * apply (stdout_emit_next_0 ps_so set_so_ps X (fun _ _ => eq_refl) Ks HKs Km). lia.
      * intros s Hso'. unfold POST, SOM. splits; [exact Hso'| exact Htr| intros H; discriminate H].
    + rewrite (HB0 eq_refl) in *.
      eapply (Hlift stdout_init (mkStdout true [] false false) (tr1 ++ evw 1 [48; 10])); [exact Hso| | |left; reflexivity].
      * apply (stdout_emit_first_0 ps_so set_so_ps X (fun _ _ => eq_refl) Ks HKs Km tr1).
      * intros s Hso'. unfold POST, SOM. splits; [exact Hso'| |intros H; discriminate H].
        rewrite Htr, evws_app_1, app_assoc. reflexivity.
  - destruct (list_eq_dec Z.eq_dec l [45; 49; 10]) as [Eq'|NE'].
    + subst l. destruct fd.
      * eapply (Hlift (mkStdout true B false false) (mkStdout true (B ++ [45; 49; 10]) false false) tr1);
          [exact Hso| | |right; reflexivity].
        -- apply (stdout_emit_next_m1 ps_so set_so_ps X (fun _ _ => eq_refl) Ks HKs Km). lia.
        -- intros s Hso'. unfold POST, SOM. splits; [exact Hso'| exact Htr| intros H; discriminate H].
      * rewrite (HB0 eq_refl) in *.
        eapply (Hlift stdout_init (mkStdout true [] false false) (tr1 ++ evw 1 [45; 49; 10]));
          [exact Hso| | |right; reflexivity].
        -- apply (stdout_emit_first_m1 ps_so set_so_ps X (fun _ _ => eq_refl) Ks HKs Km tr1).
        -- intros s Hso'. unfold POST, SOM. splits; [exact Hso'| |intros H; discriminate H].
           rewrite Htr, evws_app_1, app_assoc. reflexivity.
    + intros s mo w tr _. exact I.
Qed.

(** The later calls, in the buffered phase, from the fd table [F], the file system [S] and the word [W]. *)
Lemma run_calls_W : forall d n bad tr0 E B F S W, Forall (fun b => 0 <= b) d ->
  zlength B + 3 * Z.of_nat n <= STDOUT_BUFSIZ ->
  mspecW ne X (fun s mo w tr => call_pre_mg s mo /\ m_fds mo = F /\ m_fs mo = S /\ w = W /\ SOM tr0 true E B s tr)
    (run_calls_mg gops gfuel gm_strerrorW emit_out_mg d n bad)
    (fun bad' s mo w tr => exists rcs outs fds',
       rcalls d n F S W = Some (rcs, outs, fds', m_fs mo, w) /\ bad' = bad || bad_of rcs
       /\ SOM tr0 true (E ++ outs) (B ++ concat (map dec_line rcs)) s tr
       /\ Forall line_ok (map dec_line rcs) /\ length rcs = n).
Proof using SIMW NOEXIT NE_NOMEM.
  intros d n. induction n as [|n IH]; intros bad tr0 E B F S W Hd HB; cbn [run_calls_mg].
  - apply mspecW_ret. intros s mo w tr (Hpre & HF & HS' & Hw & HSO). exists [], [], F. cbn [mg_calls map bad_of existsb concat].
    rewrite !app_nil_r, orb_false_r, HS', Hw. splits; [reflexivity| reflexivity| exact HSO| constructor| reflexivity].
  - apply mspecW_pointwise. intros s0 mo0 w0 tr1 (Hpre & HF & HS0 & -> & HS).
    eapply mspecW_bind; [apply (fuzz_one_W d s0 mo0 W tr1 Hd Hpre)|]. intros r.
    apply mspecW_pointwise. intros s1 mo1 w1 tr2 (outs1 & -> & Hso1 & Href & Hpre1).
    assert (HS1 : SOM tr0 true (E ++ outs1) B s1 (tr1 ++ evws outs1)).
    { destruct HS as (Hso & Htr & HB0). unfold SOM. rewrite Hso1. splits; [exact Hso| |exact HB0].
      rewrite Htr, evws_app, app_assoc. reflexivity. }
    eapply mspecW_bind.
    { apply (mspecW_anti _ _ NE_NOMEM). apply (emit_W tr0 true (E ++ outs1) B (dec_line r) s1 mo1 w1 _ HS1). lia. }
    intros u. apply mspecW_pointwise. intros s2 mo2 w2 tr3 (Hl & -> & -> & HS2 & Hs2). cbn iota in HS2.
    eapply mspecW_post; [eapply mspecW_pre; [apply (IH (bad || negb ((r =? 0) || (r =? -1))) tr0 (E ++ outs1)
        (B ++ dec_line r) (m_fds mo1) (m_fs mo1) w1 Hd)|]|].
    + rewrite zlen_app. destruct Hl as [-> | ->]; unfold zlength at 2; cbn [length Z.of_nat] in *; lia.
    + intros s mo w tr (-> & -> & -> & ->).
      splits; [rewrite Hs2; apply call_pre_mg_so; exact Hpre1| reflexivity| reflexivity| reflexivity| exact HS2].
    + intros bad' s mo w tr (rcs & outs2 & fds' & Hrcs & -> & HS3 & HL3 & Hn3). exists (r :: rcs), (outs1 ++ outs2), fds'.
      cbn [mg_calls]. rewrite HF, HS0 in Href. rewrite Href, Hrcs. cbn [map bad_of existsb concat length].
      rewrite <- (app_assoc E outs1 outs2), <- (app_assoc B (dec_line r)) in HS3. rewrite orb_assoc.
      splits; [reflexivity| reflexivity| exact HS3| constructor; [exact Hl| exact HL3]| rewrite Hn3; reflexivity].
Qed.

(** All the calls from the start: the first call and its line (written at once), then [run_calls_W]. *)
Lemma run_calls_first_W : forall d n' bad tr0 F FS W, Forall (fun b => 0 <= b) d -> (n' <= 3)%nat ->
  mspecW ne X (fun s mo w tr => call_pre_mg s mo /\ m_fds mo = F /\ m_fs mo = FS /\ w = W /\ SOM tr0 false [] [] s tr)
    (run_calls_mg gops gfuel gm_strerrorW emit_out_mg d (S n') bad)
    (fun bad' s mo w tr => exists r1 outs1 fds1 fs1 w1 rcs outs2 fds',
       rcall d F FS W = Some (r1, outs1, fds1, fs1, w1)
       /\ rcalls d n' fds1 fs1 w1 = Some (rcs, outs2, fds', m_fs mo, w)
       /\ bad' = bad || bad_of (r1 :: rcs)
       /\ SOM tr0 true (outs1 ++ [(1, dec_line r1)] ++ outs2) (concat (map dec_line rcs)) s tr
       /\ Forall line_ok (map dec_line rcs) /\ length rcs = n').
Proof using SIMW NOEXIT NE_NOMEM.
  intros d n' bad tr0 F FS W Hd Hn'. cbn [run_calls_mg].
  apply mspecW_pointwise. intros s0 mo0 w0 tr1 (Hpre & HF & HS0 & -> & HS).
  eapply mspecW_bind; [apply (fuzz_one_W d s0 mo0 W tr1 Hd Hpre)|]. intros r1.
  apply mspecW_pointwise. intros s1 mo1 w1 tr2 (outs1 & -> & Hso1 & Href & Hpre1).
  assert (HS1 : SOM tr0 false outs1 [] s1 (tr1 ++ evws outs1)).
  { destruct HS as (Hso & Htr & _). unfold SOM. rewrite Hso1. splits; [exact Hso| |intros _; reflexivity].
    rewrite Htr. change (evws []) with (@nil event). rewrite app_nil_r. reflexivity. }
  eapply mspecW_bind.
  { apply (mspecW_anti _ _ NE_NOMEM). apply (emit_W tr0 false outs1 [] (dec_line r1) s1 mo1 w1 _ HS1).
    unfold zlength, STDOUT_BUFSIZ. cbn. lia. }
  intros u. apply mspecW_pointwise. intros s2 mo2 w2 tr3 (Hl1 & -> & -> & HS2 & Hs2). cbv beta iota in HS2.
  eapply mspecW_post; [eapply mspecW_pre; [apply (run_calls_W d n' (bad || negb ((r1 =? 0) || (r1 =? -1))) tr0
      (outs1 ++ [(1, dec_line r1)]) [] (m_fds mo1) (m_fs mo1) w1 Hd)|]|].
  - unfold zlength, STDOUT_BUFSIZ. cbn [length Z.of_nat]. lia.
  - intros s mo w tr (-> & -> & -> & ->).
    splits; [rewrite Hs2; apply call_pre_mg_so; exact Hpre1| reflexivity| reflexivity| reflexivity| exact HS2].
  - intros bad' s mo w tr (rcs & outs2 & fds' & Hrcs & -> & HS3 & HL3 & Hn3).
    exists r1, outs1, (m_fds mo1), (m_fs mo1), w1, rcs, outs2, fds'. rewrite HF, HS0 in Href.
    rewrite <- (app_assoc outs1 [(1, dec_line r1)] outs2) in HS3.
    splits; [exact Href| exact Hrcs| | exact HS3| exact HL3| exact Hn3].
    cbn [bad_of existsb]. rewrite orb_assoc. reflexivity.
Qed.

End X.

(** THE HARNESS'S WORD SPEC: MgCanonRow's [H_RUN] at minigzip's adapter, for any allocator invariant [Ia] the driver
    carries (the harness needs none). *)
Theorem H_RUN_mg : forall Ia X fs cfg payload wh tr0, zlength payload < 67108864 -> Forall (fun b => 0 <= b) payload ->
  nameok fs ->
  mspecW ne X (run_pre Ia fs wh tr0) (run_mg gops gfuel gm_strerrorW emit_out_mg cfg payload)
    (fun status => run_post (fcalls_of_mg gm_strerrorW vsnprintf gfuel) fs payload (Z.to_nat (Z.land cfg 3 + 1)) wh tr0
                     status).
Proof using SIMW NOEXIT NE_NOMEM.
  intros Ia X fs cfg payload wh tr0 Hz Hd HN. unfold run_mg, target_run_mg. cbn [gmalloc gfree gzopsMg].
  apply mspecW_pointwise. intros s0 mo0 w1 tr1 (Hfd0 & Hfs0 & Hso0 & (HG1 & HG2) & _ & -> & ->).
  set (K := fun s mo w tr => m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init
              /\ gs_fds s = fds_std /\ gs_fs s = fs /\ w = wh /\ tr = tr0).
  assert (HK : fstableG K).
  { intros s mo w tr p' mo' (H1 & H2 & H3 & H4 & H5 & H6 & H7) Hso Hfd Hfs. unfold K. cbn [set_p gs_p gs_fds gs_fs].
    split; [rewrite Hfd; exact H1|]. split; [rewrite Hfs; exact H2|]. split; [rewrite Hso; exact H3|]. auto. }
  eapply mspecW_bind with (Q1 := fun a s mo w tr => K s mo w tr /\ a <> None).
  { destruct (zlen payload =? 0).
    - apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). unfold K. splits; auto; discriminate.
    - eapply mspecW_bind; [eapply mspecW_pre; [apply (mspecW_anti _ _ NE_NOMEM); apply (g_malloc_W X (zlen payload) K HK)|]|].
      + apply size_ok. unfold zlen, zlength in *. lia.
      + intros s mo w tr (-> & -> & -> & ->). unfold K. splits; auto.
      + intros [q|]; [|apply mspecW_pure; intros []; reflexivity]. apply mspecW_pure. intros _.
        apply mspecW_ret. intros s mo w tr H. split; [exact H| discriminate]. }
  intros [owned|]; [|apply mspecW_pure; intros []; reflexivity]. apply mspecW_pure. intros _.
  apply mspecW_pointwise. intros s1 mo1 w2 tr2 (Hfd1 & Hfs1 & Hso1 & HG1' & HG2' & -> & ->).
  assert (Hpre : call_pre_mg s1 mo1).
  { unfold call_pre_mg. rewrite Hfs1. splits; [congruence| congruence| exact HN]. }
  pose proof (calls_pos cfg) as Hn.
  destruct (Z.to_nat (Z.land cfg 3 + 1)) as [|n'] eqn:En; [lia|].
  eapply mspecW_bind.
  { eapply mspecW_pre; [apply (run_calls_first_W X payload n' false tr0 fds_std fs wh Hd); lia|].
    intros s mo w tr (-> & -> & -> & ->).
    splits; [exact Hpre| exact Hfd1| exact Hfs1| reflexivity|].
    unfold SOM. splits; [exact Hso1| |intros _; reflexivity].
    change (evws []) with (@nil event). rewrite app_nil_r. reflexivity. }
  intros bad. apply mspecW_pointwise.
  intros s4 mo4 w5 tr5 (r1 & outs1 & fds1 & fs1 & w1 & rcs & outs2 & fds' & Href1 & Hrcs & -> & HS4 & HL4 & Hn4).
  eapply mspecW_seq.
  { eapply mspecW_pre; [apply (mspecW_anti _ _ NE_NOMEM); apply (g_free_W X owned (fun s mo w tr => m_fs mo = m_fs mo4
        /\ ps_so (gs_p s) = ps_so (gs_p s4) /\ tr = tr5))|].
    - intros s mo w tr p' mo' (H1 & H2 & H3) Hso Hfd Hfs. cbn [set_p gs_p]. splits; congruence.
    - intros s mo w tr (-> & -> & -> & ->). splits; auto. }
  intros _. apply mspecW_ret. intros s mo w tr (Hfs & Hso & ->).
  destruct HS4 as (Hso4 & Htr4 & _).
  exists (r1 :: rcs), (outs1 ++ [(1, dec_line r1)] ++ outs2), (concat (map dec_line rcs)).
  unfold fcalls_of_mg. rewrite Href1. cbn [Nat.pred]. rewrite Hrcs, Hfs.
  pose proof (zlength_lines _ HL4) as Hz4. rewrite length_map, Hn4 in Hz4.
  rewrite Hso, Hso4. cbn [so_buf]. splits.
  - reflexivity.
  - reflexivity.
  - lia.
  - rewrite Htr4, <- (app_assoc tr0). reflexivity.
Qed.

End Harness.
