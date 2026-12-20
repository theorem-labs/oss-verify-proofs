(** * MgEq.MgSoundStmt — S1's SOUND at the node facts of the row, and [open_room] (       , 2026-11-03;        's S5
      point (e), TL 21:39Z item 6)

    S1's [MgEqStmt.SIM_CALL_SOUND] quantifies over [wpathE] paths, which ask no node fact.  That is stronger than the
    row needs and FALSE from a state whose descriptor table is full: there lps answers an open with ANY of
    [openat_errnos], the node is not refusable (so no letter picks the errno), and minigzip's perror prints it.  gzio's
    E0 stated its SOUND on [PnG] paths for the same reason (PDCanonRow's SIMW_ALL).  So the statement of record is
    [SIM_CALL_SOUND_P ne]: SOUND along [wpathP (Pn ne)] paths, at the row's node fact [ne].
    - RULING (e): minigzip's [ne] is [no_enomemG] (       's MgPDNodes) and [open_room]: at an open the lowest
      descriptor is free.  The row side ([tsafe nstep (Pn ne)], S7 / S9) supplies [open_room] along the run (the
      safety kit tracks the fd table; the driver holds at most 0-3 and a call opens at most two).
    - [twfW_ne_mono]: a word spec proved at a weaker node fact (S8's [prog_twfW] at [no_enomemG]) holds at a stronger
      one, so S8 needs no change.
    - [sound_P_of_sound]: S1's form implies this one (every [wpathP] path is a [wpathE] path).
    - SIM_CALL_COMPLETE and CANON_TOTAL are NOT needed by the row: [MgPDRow.row_of_twfW] gets machine runs for every
      word from [MgWordRun.word_runE] (gzio's PDCanonRow takes no COMPLETE either). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prelim.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgNodesMF MgPDW MgPDPaths.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** At an open, the lowest descriptor is free. *)
Definition open_room (n : node) (mo : Model) : Prop :=
  match n with NOpen _ | NOpenF _ _ => fd_freeb mo = true | _ => True end.

(** A word spec at a weaker node fact holds at a stronger one. *)
Lemma twfW_ne_mono : forall (ne ne' : node -> Model -> Prop), (forall n mo, ne' n mo -> ne n mo) ->
  forall (X : list event -> Prop) {R} (t : itree node (exc R)) mo w tr P,
    twfW ne X t mo w tr P -> twfW ne' X t mo w tr P.
Proof.
  intros ne ne' Hn X R t. induction t as [r|n k IH|k IH]; intros mo w tr P H; cbn in *.
  - exact H.
  - destruct H as (Hx & Hk). split; [exact Hx|].
    intros rsp mo' evs (Hpn & Hst & Hb). apply IH. apply Hk. split; [|split; assumption].
    destruct Hpn as (Hs & Hne & Hmi & Hh). split; [exact Hs|]. split; [exact (Hn _ _ Hne)|]. split; assumption.
  - intros bs. apply IH. apply H.
Qed.

Section S.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable pops : gz_ops (M GSt) gptr DS IS.
Variable strerror : Z -> list Z.
Variable gfuel : nat.
Variable ainv : GSt -> Model -> Prop.
Variable nameok : Fs.Fs -> Prop.
Variable ref_call : list Z -> list (word * FdEntry) -> Fs.Fs -> rword ->
  option (Z * list (Z * list Z) * list (word * FdEntry) * Fs.Fs * rword).
(** The row's node fact. *)
Variable ne : node -> Model -> Prop.

(** SOUND along the word paths whose every step meets the row's node facts. *)
Definition SIM_CALL_SOUND_P : Prop :=
  forall d s mo w tr r s' mo' w',
    call_pre ainv nameok s mo ->
    wpathP (Pn ne) (mg_fuzz_one pops gfuel strerror d s) mo w tr (Ok (r, s')) mo' w' ->
    exists outs, ref_call d (m_fds mo) (m_fs mo) w = Some (r, outs, m_fds mo', m_fs mo', w')
                 /\ tr = evws outs /\ call_pre ainv nameok s' mo'.

Lemma sound_P_of_sound : SIM_CALL_SOUND pops strerror gfuel ainv nameok ref_call -> SIM_CALL_SOUND_P.
Proof.
  intros H d s mo w tr r s' mo' w' Hpre Hp. exact (H d s mo w tr r s' mo' w' Hpre (wpathP_wpathE _ _ _ _ _ _ _ _ Hp)).
Qed.

End S.
