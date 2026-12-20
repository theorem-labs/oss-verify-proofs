(** * MgEq.MgCanonNM — S9's H_NOMEM at minigzip's plain instance (       , 2026-11-03; H_NOMEM P5; gzio's
      GzLB/LBRow [prog_run_no_enomemG])

    [h_nomem]: no ENOMEM from an mmap / mprotect along the sealed plain program's tree, from
    - MgLB/LBDrv's [prog_run_noerr] (the program at the live budget, for a harness meeting [run_LS_stmt]),
    - MgLB/LBRunMg's [run_mg_LS_iface] (minigzip's adapter meets it, given P2's handle interface [HV_iface]),
    -             's MgP/MgMain [prog_rs_eq] (the sealed program is MgProg's [prog_r] on a valid argv),
    - MgCanonInst's [h_safe] (S7's [tsafe nstep nsafe]), and a limit of at least [KLIM + SMALLREQ] (the rows' source
      budgets are 2 GiB and 16 GiB: gzio's GzLB/LBRow [lim_sanitizer_ok] / [lim_shipped_ok]).
    [canon_row_nm] / [canon_row_nm_sound]: MgCanonInst's two rows with H_NOMEM so discharged: its premises become
    HLIM and HVI (P2's interface at every ceiling).  No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Ceiling Image Stage.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.Spec Require Import Unforced.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS3J.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzD Require Import EmitM1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgDrvDefs MgHalts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgMain.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgPW Require Import MgTopMW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LBDrv LBRunMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgEqStmt MgPDW MgPDNodes MgPDPaths MgRef MgPDDriver MgCanon MgSoundStmt MgCanonRow MgPDHarness MgNoExit MgCanonInst.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation PC := Src_zlib_minigzip_fuzzer_repro.M.init_pc.
Local Notation PH := Src_zlib_minigzip_fuzzer_repro.M.phdrs.

(** gzio's GzLB/LBRow [tsafe_noerr_G], word for word: [node_noerr] and [no_enomemG] are the same fact. *)
Lemma tsafe_noerr_G : forall {R} (t : itree node R) mo, tsafe nstep node_noerr t mo -> tsafe nstep no_enomemG t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo H; cbn in *; [exact I| |].
  - destruct H as [Hn H]. split; [exact Hn|]. intros rsp mo' evs Hst. apply IH. exact (H rsp mo' evs Hst).
  - intros bs. apply IH. exact (H bs).
Qed.

Section NM.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable lim : Z.
Variable nameok : Fs -> Prop.

Local Notation treeR := (tree_of vsnprintf gfuel lim emit_out_mg).
Local Notation preR := (row_pre PC PH nameok).

Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Hypothesis R2 : R2L.
(** the limit: the rows' source budgets meet it (gzio's GzLB/LBRow [lim_sanitizer_ok] / [lim_shipped_ok]) *)
Hypothesis HLIM : KLIM + SMALLREQ <= lim.
(** P2 (       ): the gz handles at the live budget, at every ceiling *)
Hypothesis HVI : forall CE : Ceiling, exists HV, @HV_iface CE vsnprintf gfuel HV.

(** H_NOMEM at the plain instance. *)
Lemma h_nomem : forall en inp, preR en inp -> tsafe nstep no_enomemG (treeR en inp) (mo0 psegs lim en inp).
Proof.
  intros en inp Hpre. pose proof (proj2 (h_safe vsnprintf gfuel lim nameok GFUEL R2 en inp Hpre)) as Hs.
  destruct Hpre as (Hve & Hvi & _).
  pose proof (valid_input_va_size _ Hvi) as HSv.
  destruct (HVI (ceiling_of_sp (bv_unsigned (en_sp en)))) as [HV Hif].
  unfold tree_of in *. unfold prog_mg_s in *.
  rewrite prog_rs_eq in Hs |- * by exact (proj1 Hvi).
  apply tsafe_noerr_G.
  exact (prog_run_noerr pstage _ (run_mg_LS_iface vsnprintf gfuel HV Hif) psegs PC PH lim en inp mg_segs_ok HLIM Hve
           (valid_input_either_of_valid_input _ Hvi) (mg_run_ceiling_eq _ _ _ en inp HSv Hve) Hs).
Qed.

Section WithRun.
Hypothesis H_RUN : forall (CE : Ceiling) X fs cfg payload wh tr0,
  zlength payload < 67108864 -> Forall (fun b => 0 <= b) payload -> nameok fs ->
  mspecW ne_room X (run_pre (fun _ => True) fs wh tr0) (run_of vsnprintf gfuel emit_out_mg CE cfg payload)
    (fun status => run_post (fcalls_of_mg gm_strerrorW vsnprintf gfuel) fs payload (Z.to_nat (Z.land cfg 3 + 1)) wh tr0
       status).

(** S9 at the plain instance, H_NOMEM discharged. *)
Theorem canon_row_nm : CANON_ROW nameok (ctrace_of gm_strerrorW vsnprintf gfuel) psegs PC PH lim.
Proof. exact (canon_row_inst vsnprintf gfuel lim nameok GFUEL R2 h_nomem H_RUN). Qed.
End WithRun.

Section WithSound.
Hypothesis SIMW : forall (CE : Ceiling) d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b) d -> call_pre_mg nameok s mo ->
  wpathP (Pn ne_room) (mg_fuzz_one (gr_opsMg vsnprintf) gfuel gm_strerrorW d s) mo w tr (Ok (r, s')) mo' w' ->
  exists outs, mg_ref_call gm_strerrorW vsnprintf gfuel d (m_fds mo) (m_fs mo) w = Some (r, outs, m_fds mo', m_fs mo', w')
    /\ tr = evws outs /\ ps_so (gs_p s') = ps_so (gs_p s) /\ call_pre_mg nameok s' mo'.

(** S9 at the plain instance from the simulation, H_NOMEM discharged. *)
Theorem canon_row_nm_sound : CANON_ROW nameok (ctrace_of gm_strerrorW vsnprintf gfuel) psegs PC PH lim.
Proof. exact (canon_row_inst_sound vsnprintf gfuel lim nameok GFUEL R2 h_nomem SIMW). Qed.
End WithSound.

End NM.
