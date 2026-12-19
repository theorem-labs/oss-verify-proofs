(** * MgEqU.MgCanonInstU — S9's instance at minigzip's UBSan image (       , 2026-11-04; E-ubsan E2; gzio's GzUE/EqLinkU
      [canon_row_inst_u])

           's MgEq/MgCanonInst and MgCanonNM at the UBSan image (       's MgU/Lib/ImageU [usegs] / [ustage_mg],
    Tgt_minigzip_fuzzer_ubsan's entry and headers), through MgEqU/MgCanonRowU's [canon_row_u_room]:
    - [usegs_ok_mg]: the UBSan segments meet the model side's layout facts (MgH/MgHalts' [mg_segs_ok], by vm_compute);
    - [h_impl_u]: H_IMPL from [H_IMPL_U], the UBSan code's refinement of the plain model's program, a named Section
      hypothesis in the form of MgH/ImplMgClosed's [impl_mg_closed] at [usegs] / [ustage_mg] / the UBSan entry (H-ubsan's
      U6,        ; stated at the PLAIN model constants,         01:23Z), through MgP/MgMain's [prog_mg_s_eq];
    - [h_safe_u]: S7 (MgP/MgTopMF's [prog_mg_s_model_ok_MF], generic in the segments and the stage) at the UBSan image;
    - [h_room_u]: MgCanonInst's [h_room] (       's open count) there;
    - [h_nomem_u]: MgCanonNM's [h_nomem] (the live budget) there;
    - [canon_row_nm_sound_u]: MgCanonNM's [canon_row_nm_sound] there: CANON_ROW at the UBSan image from SIMW (S5's
      SOUND, image-free) and H_IMPL_U. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.Spec Require Import Unforced.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS3J.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzD Require Import EmitM1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgDrvDefs MgOut MgHalts MgHaltsG ImplMg ImplMgClosed.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgMain.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgPW Require Import MgTopMW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LBDrv LBRunMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgEqStmt MgPDW MgPDNodes MgPDPaths MgRef MgPDDriver MgCanon MgSoundStmt MgCanonRow MgPDHarness MgNoExit MgCanonInst MgCanonNM.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgR Require Import OCnt OCntFd OCntMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEqU Require Import MgCanonRowU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation UPC := Tgt_minigzip_fuzzer_ubsan.M.init_pc.
Local Notation UPH := Tgt_minigzip_fuzzer_ubsan.M.phdrs.

(** The UBSan build's segments satisfy the model side's layout facts (MgH/MgHalts' [mg_segs_ok], gzio's [usegs_ok]). *)
Lemma usegs_ok_mg : MDriver.segs_ok usegs.
Proof. unfold MDriver.segs_ok. split; [| split]; vm_compute; first [reflexivity | intro H; discriminate H]. Qed.

Section InstU.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable lim : Z.
Variable nameok : Fs -> Prop.

Local Notation fcallsR := (fcalls_of_mg gm_strerrorW vsnprintf gfuel).
Local Notation treeR := (tree_of_u vsnprintf gfuel lim emit_out_mg).
Local Notation preR := (row_pre_u UPC UPH nameok).

(** MgCanonNM's premises. *)
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Hypothesis R2 : R2L.
Hypothesis HLIM : KLIM + SMALLREQ <= lim.
Hypothesis HVI : forall CE : Ceiling, exists HV, @HV_iface CE vsnprintf gfuel HV.
(** H-ubsan's U6 (       ): the UBSan code refines the plain model's program, MgH/ImplMgClosed's [impl_mg_closed] at the
    UBSan image (the plain model constants; the MgU copies are machine-side only). *)
Hypothesis H_IMPL_U : forall (en : ExecEntry) (inp : ProcInput) (mo : Model),
  gfd_ok (gs_init usegs mo) ->
  valid_entry (mkImage usegs UPC UPH) en inp ->
  valid_input inp ->
  impl usegs (at_node usegs)
    (@prog_mg (ceiling_of_sp (bv_unsigned (en_sp en))) _ _
       (@gr_opsMg (ceiling_of_sp (bv_unsigned (en_sp en))) vsnprintf) gfuel gm_strerrorW emit_out_mg
       usegs ustage_mg mo (in_argv inp))
    (epost (fun (_ : unit) (_ : machine_state) => True)) (ms0 usegs UPC UPH en inp).

(** H_IMPL at the UBSan image (MgCanonInst's [h_impl]). *)
Lemma h_impl_u : forall en inp, preR en inp ->
  impl usegs (at_node usegs) (treeR en inp) (epost (fun (_ : unit) (_ : machine_state) => True))
    (ms0 usegs UPC UPH en inp).
Proof using H_IMPL_U.
  intros en inp (Hve & Hvi & _). unfold tree_of_u.
  rewrite prog_mg_s_eq by exact (proj1 Hvi).
  exact (H_IMPL_U en inp (mo0 usegs lim en inp)
           (gfd_ok_init usegs (segments_reserved usegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) Hve Hvi).
Qed.

(** H_SAFE at the UBSan image (MgCanonInst's [h_safe]: S7 at the run's ceiling and the entry's draw). *)
Lemma h_safe_u : forall en inp, preR en inp ->
  leaves_unreachable_m nstep (treeR en inp) (mo0 usegs lim en inp)
  /\ tsafe nstep nsafe (treeR en inp) (mo0 usegs lim en inp).
Proof using GFUEL R2.
  intros en inp (Hve & Hvi & _).
  (* mgz-ag1 (lps 7706b902): the va_size fact by its lemma; the RunRnd of the run *)
  pose proof (valid_input_va_size _ Hvi) as HSv.
  exact (@prog_mg_s_model_ok_MF (ceiling_of_sp (bv_unsigned (en_sp en)))
           (run_rnd_of inp (en_sp en) (en_mmap_base en) (en_draw en))
           vsnprintf gfuel gm_strerrorW GFUEL mg_se R2 ustage_mg emit_out_mg mg_out_ok_m
           usegs UPC UPH lim en inp usegs_ok_mg Hve (valid_input_either_of_valid_input _ Hvi)
           (mg_run_ceiling_eq _ _ _ en inp HSv Hve)).
Qed.

(** H_ROOM at the UBSan image (MgCanonInst's [h_room]). *)
Lemma h_room_u : forall en inp, preR en inp -> tsafe nstep open_room (treeR en inp) (mo0 usegs lim en inp).
Proof using GFUEL R2.
  intros en inp Hpre. pose proof (proj2 (h_safe_u en inp Hpre)) as Hs.
  apply (tsafe_room_of_ocnt _ _ 25 Hs).
  - unfold tree_of_u. exact (oc_prog_mg_s _ (gok_grMg vsnprintf) gfuel gm_strerrorW emit_out_mg oc_emit_out_mg _ _ _ _).
  - assert (Hfd : m_fds (mo0 usegs lim en inp) = fds_std)
      by (unfold mo0; exact (m_fds_init_model (segments_reserved usegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp)).
    rewrite Hfd. apply Nat.leb_le. vm_compute. reflexivity.
Qed.

(** H_NOMEM at the UBSan image (MgCanonNM's [h_nomem]). *)
Lemma h_nomem_u : forall en inp, preR en inp -> tsafe nstep no_enomemG (treeR en inp) (mo0 usegs lim en inp).
Proof using GFUEL R2 HLIM HVI.
  intros en inp Hpre. pose proof (proj2 (h_safe_u en inp Hpre)) as Hs.
  destruct Hpre as (Hve & Hvi & _).
  pose proof (valid_input_va_size _ Hvi) as HSv.
  destruct (HVI (ceiling_of_sp (bv_unsigned (en_sp en)))) as [HV Hif].
  unfold tree_of_u in *. unfold prog_mg_s in *.
  rewrite prog_rs_eq in Hs |- * by exact (proj1 Hvi).
  apply tsafe_noerr_G.
  exact (prog_run_noerr ustage_mg _ (run_mg_LS_iface vsnprintf gfuel HV Hif) usegs UPC UPH lim en inp usegs_ok_mg HLIM
           Hve (valid_input_either_of_valid_input _ Hvi) (mg_run_ceiling_eq _ _ _ en inp HSv Hve) Hs).
Qed.

Section WithSound.
(** S5's SOUND at [ne_room], at every ceiling (MgCanonNM's SIMW: image-free). *)
Hypothesis SIMW : forall (CE : Ceiling) d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b) d -> call_pre_mg nameok s mo ->
  wpathP (Pn ne_room) (mg_fuzz_one (gr_opsMg vsnprintf) gfuel gm_strerrorW d s) mo w tr (Ok (r, s')) mo' w' ->
  exists outs, mg_ref_call gm_strerrorW vsnprintf gfuel d (m_fds mo) (m_fs mo) w = Some (r, outs, m_fds mo', m_fs mo', w')
    /\ tr = evws outs /\ ps_so (gs_p s') = ps_so (gs_p s) /\ call_pre_mg nameok s' mo'.

(** S9 AT THE UBSAN IMAGE: MgEqStmt's CANON_ROW there, from SIMW and H_IMPL_U. *)
Theorem canon_row_nm_sound_u : CANON_ROW nameok (ctrace_of gm_strerrorW vsnprintf gfuel) usegs UPC UPH lim.
Proof.
  apply (canon_row_u_room vsnprintf gfuel UPC UPH lim emit_out_mg nameok h_impl_u h_safe_u h_nomem_u h_room_u).
  intros CE X fs cfg payload wh tr0 Hz Hd HN.
  exact (@H_RUN_mg CE vsnprintf gfuel nameok ne_room (fun n mo H => proj1 H) (SIMW CE)
           (fun d s => @noexit_mg CE vsnprintf gfuel d s) (fun _ => True) X fs cfg payload wh tr0 Hz Hd HN).
Qed.
End WithSound.

End InstU.
