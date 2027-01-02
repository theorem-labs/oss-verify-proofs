(** * MgEq.MgCanonInst — S9 at minigzip's plain instance (       , 2026-11-03; TL 21:39Z item 1; gzio's
      PlainE0/GzEq/PDInst). r2: on        's mgr3 (B6) with             's MgP/MgTopMF, so FIN1 / FIN2 are gone; and
      [canon_row_inst_sound], with H_RUN from MgEq/MgPDHarness.  r3: H_ROOM discharged by        's MgR (TL 23:01Z
      item 2: [h_room_of_safe], here [h_room]).

    [canon_row_inst]: MgEq/MgCanonRow's [canon_row_plain_room] at the 0003 r2 plain image (Lib/Image's [psegs],
    [Src_zlib_minigzip_fuzzer_repro]'s entry and headers), the adapter's line [emit_out_mg] and the strerror
    [gm_strerrorW], at any vsnprintf, gz fuel and limit.  MgCanonRow's premises:
    - H_IMPL:        's MgH/ImplMgClosed [impl_mg_closed] (no premise), through             's MgP/MgMain
      [prog_mg_s_eq] on a valid argv ([h_impl]);
    - H_SAFE:             's S7 with FIN1T / FIN2T plugged, MgP/MgTopMF [prog_mg_s_model_ok_MF], at the run's ceiling
      and the entry's own draw, with        's MgH/MgHaltsG [mg_se] and the adapter's line at [mspec]
      ([mg_out_ok_m],        's MgH/MgOut without its last [mspec_fo_of]).  S7's GFUEL and R2L stay premises, as in
             's [mg_halts_plain_g] (        plugs GFUEL with [mg_gfuel] at gfuel := Z.to_nat (2^62 + 4));
    - H_ROOM (       's ruled [open_room] along the tree):        's count of opens ([h_room], from H_SAFE);
    - H_NOMEM (the budget: no ENOMEM along the tree) and H_RUN stay premises.
    [canon_row_inst_sound]: the same with H_RUN from MgPDHarness's [H_RUN_mg] at [ne_room]: its premise SIMW (S5's
    SOUND on [Pn ne_room] paths, plus stdout kept) replaces H_RUN; NOEXIT is MgEq/MgNoExit's [noexit_mg].  No Axiom,
    no Admitted. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Ceiling Image Stage.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS3J.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzD Require Import EmitM1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgDrvDefs MgOut MgHalts MgHaltsG ImplMg ImplMgClosed.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgMain.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgPW Require Import MgTopMW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgEqStmt MgPDW MgPDNodes MgPDPaths MgRef MgPDDriver MgCanon MgSoundStmt MgCanonRow MgPDHarness MgNoExit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgR Require Import OCnt OCntFd OCntMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation PC := Src_zlib_minigzip_fuzzer_repro.M.init_pc.
Local Notation PH := Src_zlib_minigzip_fuzzer_repro.M.phdrs.

(** The adapter's line at [mspec] (S7's OUTM):        's MgH/MgOut [mg_out_ok] before its [mspec_fo_of]. *)
Lemma mg_out_ok_m : forall {CE__ : Ceiling} X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec (own_k X F FS) (emit_out_mg l) (fun _ => own_k X F FS).
Proof.
  intros CE__ X F FS l Hl. unfold emit_out_mg, own_k, own_g, ghost_is.
  apply (mspec_lift (emit_model_mg l) (fun F' FS' p mo => OWN X (Gg F' FS') p mo /\ (F' = F /\ FS' = FS))
           (fun _ F' FS' p mo => OWN X (Gg F' FS') p mo /\ (F' = F /\ FS' = FS))).
  intros F' FS'. apply mspec_pure. intros HE.
  eapply mspec_post; [apply emit_model_mg_own; exact Hl|]. intros a p mo H. split; [exact H| exact HE].
Qed.

Section Inst.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable lim : Z.
(** minigzip's name premise on the input file system. *)
Variable nameok : Fs -> Prop.

Local Notation fcallsR := (fcalls_of_mg gm_strerrorW vsnprintf gfuel).
Local Notation treeR := (tree_of vsnprintf gfuel lim emit_out_mg).
Local Notation preR := (row_pre PC PH nameok).

(** S7's premises (MgP/MgTopMF) other than SE and OUTM. *)
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Hypothesis R2 : R2L.
(** MgCanonRow's open premises on the tree. *)
Hypothesis H_NOMEM : forall en inp, preR en inp -> tsafe nstep no_enomemG (treeR en inp) (mo0 psegs lim en inp).

(** H_IMPL: the sealed program refines the plain image (ImplMgClosed, unsealed, on a valid argv). *)
Lemma h_impl : forall en inp, preR en inp ->
  impl psegs (at_node psegs) (treeR en inp) (epost (fun (_ : unit) (_ : machine_state) => True))
    (ms0 psegs PC PH en inp).
Proof.
  intros en inp (Hve & Hvi & _). unfold tree_of.
  rewrite prog_mg_s_eq by exact (proj1 Hvi).
  exact (impl_mg_closed vsnprintf gfuel en inp (mo0 psegs lim en inp)
           (gfd_ok_init psegs (segments_reserved psegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) Hve Hvi).
Qed.

(** H_SAFE: S7 (FIN1T / FIN2T plugged) at the run's ceiling and the entry's draw. *)
Lemma h_safe : forall en inp, preR en inp ->
  leaves_unreachable_m nstep (treeR en inp) (mo0 psegs lim en inp)
  /\ tsafe nstep nsafe (treeR en inp) (mo0 psegs lim en inp).
Proof using GFUEL R2.
  intros en inp (Hve & Hvi & _).
  (* mgz-ag1 (lps 7706b902 / the halts tree's MgH/MgHalts): the va_size fact by its lemma; the RunRnd of the run *)
  pose proof (valid_input_va_size _ Hvi) as HSv.
  exact (@prog_mg_s_model_ok_MF (ceiling_of_sp (bv_unsigned (en_sp en)))
           (run_rnd_of inp (en_sp en) (en_mmap_base en) (en_draw en))
           vsnprintf gfuel gm_strerrorW GFUEL mg_se R2 pstage emit_out_mg mg_out_ok_m
           psegs PC PH lim en inp mg_segs_ok Hve (valid_input_either_of_valid_input _ Hvi)
           (mg_run_ceiling_eq _ _ _ en inp HSv Hve)).
Qed.

(** H_ROOM:        's MgR/RoomInst [h_room_of_safe] (the program opens at most 25 descriptors on any branch: MgR/OCnt,
    OCntFd, OCntMg), from S7's safety; its text, so this file does not import RoomInst (which imports this one). *)
Lemma h_room : forall en inp, preR en inp -> tsafe nstep open_room (treeR en inp) (mo0 psegs lim en inp).
Proof using GFUEL R2.
  intros en inp Hpre. pose proof (proj2 (h_safe en inp Hpre)) as Hs.
  apply (tsafe_room_of_ocnt _ _ 25 Hs).
  - unfold tree_of. exact (oc_prog_mg_s _ (gok_grMg vsnprintf) gfuel gm_strerrorW emit_out_mg oc_emit_out_mg _ _ _ _).
  - assert (Hfd : m_fds (mo0 psegs lim en inp) = fds_std)
      by (unfold mo0; exact (m_fds_init_model (segments_reserved psegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp)).
    rewrite Hfd. apply Nat.leb_le. vm_compute. reflexivity.
Qed.

Section WithRun.
(** S5's object at the ruled node fact. *)
Hypothesis H_RUN : forall (CE : Ceiling) X fs cfg payload wh tr0,
  zlength payload < 67108864 -> Forall (fun b => 0 <= b) payload -> nameok fs ->
  mspecW ne_room X (run_pre (fun _ => True) fs wh tr0) (run_of vsnprintf gfuel emit_out_mg CE cfg payload)
    (fun status => run_post fcallsR fs payload (Z.to_nat (Z.land cfg 3 + 1)) wh tr0 status).

(** S9 AT THE PLAIN INSTANCE: MgEqStmt's CANON_ROW at the 0003 r2 plain image. *)
Theorem canon_row_inst : CANON_ROW nameok (ctrace_of gm_strerrorW vsnprintf gfuel) psegs PC PH lim.
Proof.
  exact (canon_row_plain_room vsnprintf gfuel PC PH lim emit_out_mg nameok h_impl h_safe H_NOMEM h_room H_RUN).
Qed.
End WithRun.

Section WithSound.
(** MgPDHarness's premises at [ne_room], at every ceiling. *)
Hypothesis SIMW : forall (CE : Ceiling) d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b) d -> call_pre_mg nameok s mo ->
  wpathP (Pn ne_room) (mg_fuzz_one (gr_opsMg vsnprintf) gfuel gm_strerrorW d s) mo w tr (Ok (r, s')) mo' w' ->
  exists outs, mg_ref_call gm_strerrorW vsnprintf gfuel d (m_fds mo) (m_fs mo) w = Some (r, outs, m_fds mo', m_fs mo', w')
    /\ tr = evws outs /\ ps_so (gs_p s') = ps_so (gs_p s) /\ call_pre_mg nameok s' mo'.

(** S9 AT THE PLAIN INSTANCE, with H_RUN from the simulation (NOEXIT: MgEq/MgNoExit's [noexit_mg]). *)
Theorem canon_row_inst_sound : CANON_ROW nameok (ctrace_of gm_strerrorW vsnprintf gfuel) psegs PC PH lim.
Proof.
  apply canon_row_inst. intros CE X fs cfg payload wh tr0 Hz Hd HN.
  exact (@H_RUN_mg CE vsnprintf gfuel nameok ne_room (fun n mo H => proj1 H) (SIMW CE)
           (fun d s => @noexit_mg CE vsnprintf gfuel d s) (fun _ => True) X fs cfg payload wh tr0 Hz Hd HN).
Qed.
End WithSound.

End Inst.
