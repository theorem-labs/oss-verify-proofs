(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_asan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Canon.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import FO.FOCore FO.RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import FO.RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import A.Layout A.Shadow A.RT_iface A.RT_state A.RT_rep A.RT_artfacts A.RT_iclifts A.R_isPoisoned A.I_consts A.I_iodefs A.TopA_iodefs A.X_xdefs A.X_open A.X_close A.X_exit A.I_read A.I_fprintf A.I_fwrite A.I_vprintf A.L_libA A.X_trinit A.D_iface A.D_defs A.D_kit A.D_libiface A.D_clx A.D_trdefs A.D_trpro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzInst.GzNameOk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzM.MHarnessP GzM.MHarness GzM.MUniqSegW0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require EqRowA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzAInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzADrv.DrvTW GzADrv.T3W GzADrv.RetsW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzADrv.D_brGW GzADrv.TopEqWI GzADrv.RcaEqW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require PlainE0.GzEq.GzRef PlainE0.GzEq.GzCanon.
                                         
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzA.SimWE0AW GzA.I_alloca GzA.I_rtaGz GzA.ArtXit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzADrv.D_modelW GzADrv.D_modelWI GzADrv.NoBitsG GzADrv.NoBitsH GzADrv.NoBitsI GzADrv.NbInstW GzADrv.NoOUD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAInstP.HarnessMkA GzAInstP.HarnessMkW GzAInstP.HarnessCloseAW GzAInstP.HarnessRemoveW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require GzStackA GzZrdA GzZriA GzFkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Z.DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzPf80.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAH.HarnessGoW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAInst.GzEnvA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAInstP.HarnessLawsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require PlainE0.GzEq.GzEqStmt PlainE0.GzEq.PDNodes PlainE0.GzEq.PDPaths PlainE0.GzEq.PDInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require GzModelsL GzHaltsRows.
(* E0's row is stated at the LIGHT instance GzModelsL (GzEq/PDInst Requires it); since the K1 switch
   PlainE0/GzInst/GzModels is the FULL one (IRealS), so this text names GzModelsL, as D_modelWI / NoOUD / NbInstW *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzLB Require LBStub.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzD Require DrvGzDefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ITree.Exc.
Open Scope Z_scope.

Module SMonad := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Module GR := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzEq.GzRef.
Module GC := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzEq.GzCanon.
Module SCanon := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Canon.

Local Notation PIMG :=
  (mkImage Src_zlib_gzio_fuzzer_repro.M.loaded_segments Src_zlib_gzio_fuzzer_repro.M.init_pc
           Src_zlib_gzio_fuzzer_repro.M.phdrs).
Local Notation AIMG :=
  (mkImage Tgt_gzio_fuzzer_asan.M.loaded_segments Tgt_gzio_fuzzer_asan.M.init_pc Tgt_gzio_fuzzer_asan.M.phdrs).

(** The two copies of the driver's open classes agree. *)
Definition oc_match (a : SCanon.oclass) (b : GC.oclass) : Prop :=
  match a, b with
  | SCanon.OCFail, GC.OCFail => True
  | SCanon.OCDir, GC.OCDir => True
  | SCanon.OCFile d1, GC.OCFile d2 => d1 = d2
  | _, _ => False
  end.

Lemma oc_rel : forall path fs, oc_match (SCanon.open_class path fs) (GC.open_class path fs).
Proof.
  intros path fs. unfold SCanon.open_class, GC.open_class. cbv zeta.
  destruct (path_max <=? length (map (Z_to_bv 8) path))%nat; [exact I|].
  destruct (map (Z_to_bv 8) path) as [|b p]; [exact I|].
  destruct (path_eqb (b :: p) dot_path); [exact I|].
  destruct (fs_lookup fs (b :: p)); [reflexivity| exact I].
Qed.

(** A one-chunk run: the same events in both shapes. *)
Lemma ev1 : forall fd bs code fs,
  gz_eventsW (SCanon.mkCTc [(fd, bs)] code, fs) = GC.cg_events (GC.mkCTG [(fd, bs)] code fs).
Proof.
  intros fd bs code fs. unfold gz_eventsW, SCanon.ct_events, GC.cg_events, GC.evws.
  cbn [fst snd SCanon.ct_chunks SCanon.ct_code GC.cg_out GC.cg_code GC.cg_fs SCanon.evws map concat].
  rewrite app_nil_r. reflexivity.
Qed.

(** Two optional runs with the same events. *)
Definition orel (a : option (SCanon.ctrace * Fs)) (b : option GC.ctraceG) : Prop :=
  match a, b with
  | Some r, Some ct => gz_eventsW r = GC.cg_events ct
  | None, None => True
  | _, _ => False
  end.

Lemma canon_row_of_ext : forall (T1 T2 : list (list Z) -> Fs -> list event -> Prop) O lim,
  (forall argv fs tr, T1 argv fs tr <-> T2 argv fs tr) -> EqRowA.canon_row_of T1 O lim -> EqRowA.canon_row_of T2 O lim.
Proof.
  intros T1 T2 O lim E H en inp Hve Hvi N1 N2. destruct (H en inp Hve Hvi N1 N2) as (HT & HE).
  split; [| exact HE]. intros tr. rewrite HT. apply E.
Qed.

Section Ref.
Context {RIS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable ri_init2 : SMonad.M GR.RSt (RIS + Z).
Variable ri_inflate : RIS -> list Z -> Z -> SMonad.M GR.RSt (RIS * Z * list Z * Z * option (list Z)).  (* 1.4: monadic, as GzRef *)
Variable ri_reset : RIS -> RIS.
Variable ri_end : RIS -> SMonad.M GR.RSt Z.
Variable gfuel : nat.

Local Notation gcR := (GR.gz_call strerror vsnprintf ri_init2 ri_inflate ri_reset ri_end gfuel).
Local Notation callsR := (GR.gz_calls strerror vsnprintf ri_init2 ri_inflate ri_reset ri_end gfuel).
Local Notation canonR := (GC.canonG strerror vsnprintf ri_init2 ri_inflate ri_reset ri_end gfuel).
Local Notation ctgR := (GC.ctraceG_of strerror vsnprintf ri_init2 ri_inflate ri_reset ri_end gfuel).
Local Notation refopsR := (GR.refops strerror vsnprintf ri_init2 ri_inflate ri_reset ri_end).

(** The reference call returns 0 or -1 (its last line). *)
Lemma gz_call_01 : forall d fds fs w r fds' fs' w', gcR d fds fs w = Some (r, fds', fs', w') -> r = 0 \/ r = -1.
Proof.
  intros d fds fs w r fds' fs' w' H. unfold GR.gz_call, GR.rpure in H.
  destruct (fuzz_one_p refopsR GR.refhops gfuel d (GR.r_init fds fs w)) as [[|[r1 s1]]|n k|k] eqn:E;
    try discriminate H.
  injection H as <- _ _ _.
  exact (fuzz_one_p_ret01 refopsR GR.refhops gfuel (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl) d _ r1 s1 E).
Qed.

Lemma gz_calls_gzc : forall d n fds fs w, callsR d n fds fs w = gzc gcR d n fds fs w.
Proof.
  intros d n. induction n as [|n IH]; intros fds fs w; [reflexivity|].
  cbn [GR.gz_calls gzc]. destruct (gcR d fds fs w) as [[[[r fds1] fs1] w1]|]; [| reflexivity].
  rewrite IH. reflexivity.
Qed.

Lemma ctW_file_rel : forall data fs w,
  orel (ctW_file gcR fds0 data fs w) (GC.file_traceG strerror vsnprintf ri_init2 ri_inflate ri_reset ri_end gfuel data fs w).
Proof.
  intros data fs w. unfold ctW_file, GC.file_traceG. cbv zeta.
  change (GC.cfg_len data) with (SCanon.cfg_len data).
  destruct (67108864 <=? zlength data); [exact (ev1 2 SCanon.msg_too_big 2 fs)|].
  destruct (zlength data <? 6); [exact (ev1 2 SCanon.msg_short_hdr 2 fs)|].
  destruct (zlength data <? 6 + SCanon.cfg_len data); [exact (ev1 2 SCanon.msg_cfg_overrun 2 fs)|].
  change (GC.payload_of data) with (SCanon.payload_of data). change (GC.cfg_calls data) with (SCanon.cfg_calls data).
  change GC.fds_std with fds0. rewrite gz_calls_gzc.
  destruct (gzc gcR (SCanon.payload_of data) (SCanon.cfg_calls data) fds0 fs w) as [[[[rcs fds'] fs'] w']|];
    [| exact I].
  exact (ev1 1 (concat (map dec_line rcs)) (exitW data rcs) fs').
Qed.

Lemma ctW_rel : forall argv fs ok w, orel (ctW gcR fds0 argv fs ok w) (ctgR argv fs ok w).
Proof.
  intros argv fs ok w. unfold ctW, GC.ctraceG_of.
  destruct (negb (Z.of_nat (length argv) =? 2)); [exact (ev1 2 (SCanon.msg_usage (nth 0 argv [])) 2 fs)|].
  cbv zeta. destruct ok.
  - pose proof (oc_rel (nth 1 argv []) fs) as H.
    destruct (SCanon.open_class (nth 1 argv []) fs) as [| |d1], (GC.open_class (nth 1 argv []) fs) as [| |d2];
      cbn [oc_match] in H; try contradiction.
    + exact (ev1 2 (SCanon.msg_cannot_open (nth 1 argv [])) 2 fs).
    + exact (ev1 2 (SCanon.msg_read_error (nth 1 argv [])) 2 fs).
    + subst d2. apply ctW_file_rel.
  - exact (ev1 2 (SCanon.msg_cannot_open (nth 1 argv [])) 2 fs).
Qed.

(** T3's link: [ctW]'s trace set at the reference is canonG. *)
Theorem ctWT_canonG : forall argv fs tr, ctWT gcR fds0 argv fs tr <-> canonR argv fs tr.
Proof.
  intros argv fs tr. unfold ctWT, GC.canonG. split.
  - intros (ok & w & r & H & Hp). pose proof (ctW_rel argv fs ok w) as R. rewrite H in R.
    destruct (ctgR argv fs ok w) as [ct|] eqn:E; unfold orel in R; cbv beta iota in R; [| contradiction].
    exists ok, w, ct. split; [exact E| rewrite <- R; exact Hp].
  - intros (ok & w & ct & H & Hp). pose proof (ctW_rel argv fs ok w) as R. rewrite H in R.
    destruct (ctW gcR fds0 argv fs ok w) as [r|] eqn:E; unfold orel in R; cbv beta iota in R; [| contradiction].
    exists ok, w, r. split; [exact E| rewrite R; exact Hp].
Qed.

Section Row.
Context {DS IS : Type}.
Variable gops : gz_ops (SMonad.M GSt) gptr DS IS.
Variable out : list Z -> SMonad.M GSt unit.
Hypothesis GB : forall A B (m : SMonad.M GSt A) (k : A -> SMonad.M GSt B), gbind gops m k = SMonad.mbind m k.
Hypothesis GRt : forall A (a : A), gret gops a = SMonad.mret a.
Hypothesis SIMW : SIM_W gops gfuel gnstepAW gcR.
Hypothesis MODEL_WG : TopEqWI.model_wg_stmt gops out gfuel gcR.
Hypothesis FUZZW : GzADrv.D_brGW.fuzz_gzW_stmt gops (hzops out) gfuel RTA.

(** The ASan image's canonical row at E0's canonical set. *)
Theorem asan_canon_row_E0 : rz_cfg = alloc_forced_cfg ->
  EqRowA.canon_row_of canonR AIMG SanitizerBudgets.lim_target.
Proof.
  intros RZ. apply (canon_row_of_ext (ctWT gcR fds0)); [exact ctWT_canonG|].
  exact (TopEqWI.asan_canon_row_w gops out gfuel GB GRt gcR
           (fun d FS w r fds' FS' w' H => gz_call_01 d fds0 FS w r fds' FS' w' H) SIMW MODEL_WG GzADrv.RcaEqW.RCA_eq FUZZW RZ).
Qed.

(** The equivalence row: plain image (source) and ASan image (target) at alloc_forced_cfg and SanitizerBudgets. *)
Theorem gzio_asan_equiv_row : rz_cfg = alloc_forced_cfg ->
  EqRowA.canon_row_of canonR PIMG SanitizerBudgets.lim_source ->
  (forall inp, valid_input inp -> gzio_name_ok (in_fs inp) /\ gzio_name_canon (in_fs inp)) ->
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    PIMG AIMG.
Proof.
  intros RZ HP HN. exact (EqRowA.equiv_row_of_canon canonR HP (asan_canon_row_E0 RZ) HN).
Qed.

End Row.

(** The row at GzSt's records: GB / GR by conversion ([gzops]' bind / ret are Spec/Monad's), the stage's
    configuration by conversion (FO/RzCfg's rz_cfg is alloc_forced_cfg), the name premises from a valid input
. *)
Section Inst.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable m_strerror : Z -> list Z.
Variable m_vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable m_d_init2 : Z -> Z -> SMonad.M GSt (DS + Z).
Variable m_d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable m_d_reset : DS -> DS.
Variable m_d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable m_d_end : DS -> SMonad.M GSt Z.
Variable m_i_init2 : SMonad.M GSt (IS + Z).
Variable m_i_inflate : IS -> list Z -> Z -> SMonad.M GSt (IS * Z * list Z * Z * option (list Z)).  (* 1.4: monadic, as GzM/MLib *)
Variable m_i_reset : IS -> IS.
Variable m_i_end : IS -> SMonad.M GSt Z.
Variable out : list Z -> SMonad.M GSt unit.
Local Notation gopsM := (gzops m_strerror m_vsnprintf m_d_init2 m_d_deflate m_d_reset m_d_params m_d_end m_i_init2
                                m_i_inflate m_i_reset m_i_end).
Hypothesis SIMW : SIM_W gopsM gfuel gnstepAW gcR.
Hypothesis MODEL_WG : TopEqWI.model_wg_stmt gopsM out gfuel gcR.
Hypothesis FUZZW : GzADrv.D_brGW.fuzz_gzW_stmt gopsM (hzops out) gfuel RTA.

Theorem gzio_asan_equiv_row_gz : EqRowA.canon_row_of canonR PIMG SanitizerBudgets.lim_source ->
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    PIMG AIMG.
Proof.
  intros HP.
  exact (gzio_asan_equiv_row gopsM out (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl) SIMW MODEL_WG FUZZW eq_refl HP
           GzInst.GzNameOk.name_ok).
Qed.

End Inst.
End Ref.

Module E0Inst.
Import Spec.MSafe.
Import Gz.GzContracts Gz.GzClose.
Import GzM.MHarnessMF GzM.MApiS GzM.MUniqA GzM.MUniqHW GzM.MOkPP.
Import GzMW.MWarm.
Import GzAInst.GzObsA GzAInst.GzEnvA.
Import GzAInstP.HarnessLawsA.
Import GzADrv.NoOUG GzADrv.NoBitsG.
Import GzA.GzOpenAW GzA.I_alloca.
Import GzAS.GzCloseContractsA.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH.HarnessA GzAH.HarnessProP GzAH.HarnessDefsP GzAH.HarnessPreP GzAH.HarnessEpiP GzAH.HarnessBridgeW.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst.GzModelsL.
Module LBStub := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzLB.LBStub.
Module GzVsOf := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3.GzVsOf.
Module F_fpglue := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.P.F_fpglue.
Module GzHaltsRows := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst.GzHaltsRows.
Module DrvGzDefs := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzD.DrvGzDefs.
Module PDInst := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzEq.PDInst.
Module GzPf80 := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3.GzPf80.
Module GzStackA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst.GzStackA.
Module GzZrdA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst.GzZrdA.
Module GzZriA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst.GzZriA.
Module GzFkA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst.GzFkA.
Module GzPotA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW.GzPotA.
Module IInstance := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI.IInstance.

Local Notation amem := (word -> option byte).

Section E0.
Context {CE__ : Ceiling}.
(** PDInst's instance: LBStub's inflate stub in GzEqStmt's generic form (GzModels' [gm_i_*] by definition), the
    plain top's vsnprintf ([PlainE0/GzC3/GzVsOf.gvs_of F_fpglue.FPP_gz]) and fuel ([GzHaltsRows.gz_fuel]), and the plain
    driver's line ([GzD/DrvGzDefs.emit_out]). *)
Local Notation ISof := LBStub.ISs.
Local Notation i_init2_of := LBStub.i_init2_s.
Local Notation i_inflate_of := LBStub.i_inflate_s.
Local Notation i_reset_of := LBStub.i_reset_s.
Local Notation i_end_of := LBStub.i_end_s.
Local Notation vsnprintf := (GzVsOf.gvs_of F_fpglue.FPP_gz).
Local Notation gfuel := GzHaltsRows.gz_fuel.
Local Notation out := DrvGzDefs.emit_out.

Local Notation popsE := (@GzEqStmt.pops CE__ ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation rcallE := (GzEqStmt.ref_call ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf gfuel).
Local Notation canonE := (GzEqStmt.canon ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf gfuel).
Local Notation mi_init2 := (i_init2_of GSt gptr g_malloc g_free g_fresh).
Local Notation mi_inflate := (i_inflate_of gptr).
Local Notation mi_reset := (i_reset_of gptr).
Local Notation mi_end := (i_end_of GSt gptr g_free).
Local Notation hops := (hzops out).
Local Notation GstE := (gzst gptr GDS (ISof gptr)).

(** SIM_W: E0's SOUND premise (GzEq/PDCanonRow's [SIMW_ALL], in GzA/SimWE0AW's words). *)
Hypothesis SIMW_ALL : forall (CE : Ceiling) o d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b < 256) d -> call_pre_gA s mo ->
  PlainE0.GzEq.PDPaths.wpathP PlainE0.GzEq.PDNodes.PnG
    (fuzz_one_p (@GzEqStmt.pops CE ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf) (hzops o) gfuel d s)
    mo w tr (Ok (r, s')) mo' w' ->
  tr = [] /\ ps_so (gs_p s') = ps_so (gs_p s)
  /\ rcallE d (m_fds mo) (m_fs mo) w = Some (r, m_fds mo', m_fs mo', w') /\ call_pre_gA s' mo'.

Lemma simw_E0 : SIM_W popsE gfuel gnstepAW rcallE.
Proof. exact (SimWE0AW.SIM_W_AW ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf gfuel SIMW_ALL CE__). Qed.

(** MODEL_W: GzADrv/D_modelWI.model_w_inst (D_modelW's model_w_g with the instance's rows, caps and
    no-open facts closed); its fuel bound by computation, its PF80 GzC3/GzPf80's. Since patch 05 it has no HNE /
    HMK_W left. *)
Lemma model_wg_E0 : TopEqWI.model_wg_stmt popsE out gfuel rcallE.
Proof.
  exact (D_modelWI.model_w_inst vsnprintf gfuel GzHaltsRows.gz_fuel_ok out GzPf80.pf80_gvs rcallE simw_E0).
Qed.

Lemma mkstemp_E0 :
  mkstemp_stmtMW popsE gaddr genvA gframeA gclientA clA_live clA_frames RTA gnstepAW GzAInstP.HarnessMkA.MK_STK.
Proof.
  unfold GzEqStmt.pops.
  exact (GzAInstP.HarnessMkW.gA_mkstemp_stmtMW RTA rta_art_facts (rc_strlen RTA GzADrv.RcaEqW.RCA_eq) (rc_memset RTA GzADrv.RcaEqW.RCA_eq)
           (GzA.I_rtaGz.rta_strrchr GzA.ArtXit.rta_sr_flag) GzA.I_rtaGz.rta_with_fs _ _ _ _ _ _ _ _ _ _ _).
Qed.

Lemma close_E0 : close_stmtA popsE gaddr genvA gframeA clA_live clA_frames RTA gnstepAW.
Proof.
  unfold GzEqStmt.pops. eapply (GzAInstP.HarnessCloseAW.gA_close_stmtAW RTA rta_art_facts).
  all: first [exact NoOUD.noOUM_gm_d_init2 | exact NoOUD.noOUM_gm_d_end | exact NoOUD.noOUM_gm_i_init2
             | exact NoOUD.noOUM_gm_i_end].
Qed.

Lemma remove_E0 : remove_stmtMW popsE hops gaddr genvA gframeA clA_live clA_frames RTA gnstepAW.
Proof.
  unfold GzEqStmt.pops.
  exact (GzAInstP.HarnessRemoveW.gA_remove_stmtMW RTA rta_art_facts GzA.I_rtaGz.rta_with_fs _ _ _ _ _ _ _ _ _ _ _ _).
Qed.

(** fuzz_gzW: GzAH/HarnessGoW's [fuzz_gzW_open] at the ASan instance D_brGW's [fuzz_gzW_stmt] names (GzAInst/GzEnvA's
    [genvA] / [gframeA] / [gclientA] / [clA_live] / [clA_frames], [cl_pushA], the runtime [RTA], [gnstepAW]).
    Closed here: the instance's laws, RTA's art facts and contracts ([RCA_eq]'s stack_malloc 1, ASan memcpy and memset;
    GzA/I_alloca's alloca poison), the template cell (in RT_iface's [ACC_LITS]), the obsF step law, the record's bind /
    ret, the zero-filled cell's open, the four no-bit facts (GzADrv/NoBitsI at GzADrv/NbInstW's nouM facts), and
    mkstemp, close and remove ([mkstemp_E0], [close_E0], [remove_E0]), and every fact of the instance's tables
    below.  Named: the walk rows the halts row also leaves open (CASES, GZCLOSE, CR_CLOSE_A, TAIL, STKB) and gzopen
    [GZOPEN] (the halts row's GO_STEPF). *)
(** The instance's tables, as halts instance ([fuzz_walk_inst] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsWalkA.v) takes them: the
    entries and stack budgets GzAInst/GzStackA's [gpcA] / [gstkA] (at the callees' and interceptors' leaf budgets
    [cstack_of] / [xs]), the fake-frame, credit and live counts [fk_pcr] / [cr_pcr] (GzAH/HarnessA) and [lv_pd]
    (GzAInst/GzFkA), the stream relations GzAInst/GzZrdA's [zrdA] over the deflate state's projections and
    GzAInst/GzZriA's [zriA], their footprints [dblocksA] / GzI/IInstance's [iblocks], the environment's read / write
    facts GzInst/GzSt's [rd_eof] / [wr_ok], and the handle potential GzAW/GzPotA's [cr_potw]. *)
Variable dx : GDS -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z.DeflateState.deflate_state.
Variables (ds dw dp dh db : GDS -> gptr).
Variable dinv : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z.DeflateState.deflate_state -> Prop.
Variables (d_tin d_tout : GDS -> Z) (i_tin i_tout : ISof gptr -> Z).
Variable cstack_of : gz_callee -> Z.
Variable xs : GzStackA.gz_xcA -> Z.
Variables (crC crK : Z) (crphi : GDS -> Z) (crPHI0 : Z).
Local Notation pc_of := GzStackA.gpcA.
Local Notation stack_of := (GzStackA.gstkA cstack_of xs).
Local Notation zrd := (GzZrdA.zrdA gaddr dx ds dw dp dh db dinv).
(* the ASan image's light stream relation, IInstance's at asegs
   with the ASan zcalloc / zcfree (GzAInst/GzZriA's zriA is the same memory at the FULL instance's state type).
   inflate never runs on these paths: every read contract is under rd_ok rd_eof, discharged at the harness entry by
   GzADrv/D_modelG.s_at_gfd and kept by every call's frame. *)
Local Notation zri := (IInstance.zriG asegs OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A.Z_dimgA.ZA_ZCALLOC
                         OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A.Z_dimgA.ZA_ZCFREE gaddr).
Local Notation w_dblocks := (GzZrdA.dblocksA ds dw dp dh db).
Local Notation w_iblocks := IInstance.iblocks.
Local Notation fk_of := fk_pcr.
Local Notation cr_of := cr_pcr.
Local Notation lv_of := GzFkA.lv_pd.
Local Notation hpot := (@GzPotA.cr_potw gptr GDS (ISof gptr) crC crK crphi).

(** L_ssp: the stack guard's 8 bytes are a client static: one of A/RT_iface's CLIENT_STATIC ranges holds them, clear of RT_STATIC and of the
    lib's cells (D_libiface.LIB_FP, gclientA's clause since ENV_LIB (a')). *)
Local Ltac ssp_range pick :=
  eexists _, _; split; [unfold CLIENT_STATIC; cbn [In]; pick|];
  unfold A.D_iface.SSP_GUARD; split; [lia|]; split; [lia|];
  let x := fresh "x" in let Hx := fresh "Hx" in let Hin := fresh "Hin" in
  split;
  intros x Hx (? & ? & Hin & ?); cbv [RT_STATIC D_libiface.LIB_FP] in Hin; cbn [In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]); destruct Hin.

Lemma l_ssp_E0 : forall c s sp, gclientA c s sp A.D_iface.SSP_GUARD 8.
Proof.
  intros c s sp. right; left.
  first [ ssp_range ltac:(left; reflexivity) | ssp_range ltac:(right; left; reflexivity)
        | ssp_range ltac:(do 2 right; left; reflexivity) | ssp_range ltac:(do 3 right; left; reflexivity)
        | ssp_range ltac:(do 4 right; left; reflexivity) | ssp_range ltac:(do 5 right; left; reflexivity) ].
Qed.

(** Open at the instance, as in the halts row: the case statements, gzclose, its credit within the table's entry
    plus the handle's potential, the tail, the stack bound (projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsWalkA's gA_stkb gives it from leaf-budget bounds),
    and gzopen. *)
Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmtA popsE hops gfuel gaddr zrd zri d_tin d_tout i_tin i_tout w_dblocks w_iblocks genvA gframeA gclientA
    clA_live clA_frames cl_pushA RTA gnstepAW cr_of hpot cs.
Hypothesis GZCLOSE : gzclose_stmtAr popsE gfuel pc_of stack_of gaddr zrd zri d_tin d_tout i_tin i_tout w_dblocks
  w_iblocks genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepAW fk_of cr_of lv_of crC crK crphi crPHI0.
Hypothesis CR_CLOSE_A : forall f : option GstE, gz_room f 0 -> mode_ok f -> api_ok f ->
  cr_close cr_of crC crK crphi crPHI0 f <= hpot f + cr_of FGzclose.
Hypothesis TAIL : epi_tailA popsE hops gaddr genvA gframeA clA_live clA_frames RTA gnstepAW cl_pushA.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis GZOPEN : gzopen_stmtAW popsE pc_of stack_of gaddr zrd zri d_tin d_tout i_tin i_tout w_dblocks w_iblocks
  genvA gframeA gclientA clA_live clA_frames RTA gnstepAW fk_of cr_of lv_of.

(** The zlib models' init / end issue no refusable node. *)
Local Ltac nou_gm := first [exact GzADrv.NbInstW.nouM_gm_d_init2 | exact GzADrv.NbInstW.nouM_gm_d_end | exact GzADrv.NbInstW.nouM_gm_i_init2
                           | exact GzADrv.NbInstW.nouM_gm_i_end | exact GzADrv.NbInstW.nouM_gm_i_inflate].

Lemma fuzz_gzW_E0 : GzADrv.D_brGW.fuzz_gzW_stmt popsE hops gfuel RTA.
Proof.
  refine (GzAH.HarnessGoW.fuzz_gzW_open popsE hops gfuel pc_of stack_of gaddr zrd zri d_tin d_tout i_tin i_tout w_dblocks
            w_iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA rta_art_facts gnstepAW gAW_nstep_obs
            fk_of cr_of lv_of hpot (GzPotA.cr_potw_none crC crK crphi) (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl)
            gA_env_laws gA_client_laws gA_cl_push_laws
            (gA_law_A_keep RTA) gA_client_sp gA_client_sub (gA_law_fdropA RTA) (gA_law_A_client RTA) l_ssp_E0
            gA_law_A_cl (GzZrdA.gA_zrd_keep gaddr dx ds dw dp dh db dinv)
            (IInstance.zriG_keep asegs OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A.Z_dimgA.ZA_ZCALLOC
               OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A.Z_dimgA.ZA_ZCFREE gaddr) wr_ok rd_eof gA_rd_env
            gA_wr_env (rc_stack_malloc_1 RTA GzADrv.RcaEqW.RCA_eq)
            (rc_asan_memcpy RTA GzADrv.RcaEqW.RCA_eq) (rc_asan_memset RTA GzADrv.RcaEqW.RCA_eq) rta_alloca_poison
            (af_frames_wr RTA rta_art_facts) _ GzAInstP.HarnessMkA.MK_STK ltac:(unfold GzAInstP.HarnessMkA.MK_STK, RT_STACK; lia)
            mkstemp_E0 close_E0 _ (fun v => eq_refl) CASES _
            crC crK crphi crPHI0 GZCLOSE eq_refl CR_CLOSE_A _ remove_E0 TAIL _ credit_budget_pcr STKB
            ltac:(vm_compute; lia) ltac:(cbn [GzFkA.lv_pd]; lia)
            (fun f => GzAH.HarnessDefsP.owned_len w_dblocks w_iblocks 21 f
                        ltac:(intros d; cbn [GzZrdA.dblocksA length]; lia)
                        ltac:(intros i; cbn [IInstance.iblocks length]; lia))
            (GzPotA.pot_fresh_0 crC crK crphi) GZOPEN eq_refl).
  - (* the template's 12 bytes: one of RT_iface's ACC_LITS *)
    intros Σ m HA. pose proof (af_acc_lits RTA rta_art_facts Σ m HA) as L. rewrite Forall_forall in L.
    apply (L (0x21000, 12)). unfold ACC_LITS. cbn [In]. repeat first [left; reflexivity | right].
  - intros fd s mo.
    exact (NoBitsH.nobits_of_nou gnstepAW (c_close popsE fd) ltac:(apply NoBitsI.nouI_c_close; nou_gm) s mo).
  - intros r os s mo.
    exact (NoBitsH.nobits_of_nou gnstepAW (run_ops_p popsE hops gfuel r os)
             ltac:(apply NoBitsI.nouI_run_ops_p; nou_gm) s mo).
  - intros f s mo.
    exact (NoBitsH.nobits_of_nou gnstepAW (gzclose popsE gfuel f) ltac:(apply NoBitsI.nouI_gzclose; nou_gm) s mo).
  - intros stop s mo.
    exact (NoBitsH.nobits_of_nou gnstepAW _ (nouM_bind _ _ NoBitsI.nouM_g_vla_close (fun _ => nouM_ret _)) s mo).
Qed.

(** E0's plain row at the instance: PDInst's [canon_row_inst] at lim_source (its [KLIM + SMALLREQ <= lim_source]
    by computation), from the same [SIMW_ALL] ([call_pre_gA] is PDCanonRow's [call_pre_g]). *)
Lemma canon_row_plain_E0 : EqRowA.canon_row_of canonE PIMG SanitizerBudgets.lim_source.
Proof.
  (* PDInst's 1.4 SIMW premise names MSoundW.call_pre_g ([call_pre_gA] by
     conversion); the byte bound is SIMW_ALL's own. *)
  refine (PDInst.canon_row_inst SanitizerBudgets.lim_source ltac:(vm_compute; discriminate) _).
  intros CE o d s mo w tr r s' mo' w' Hd Hpre Hw.
  exact (SIMW_ALL CE o d s mo w tr r s' mo' w' Hd Hpre Hw).
Qed.

(** THE ROW at gzio's instance. *)
Theorem gzio_asan_equiv_row_inst :
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    PIMG AIMG.
Proof.
  exact (@gzio_asan_equiv_row (ISof Z) gm_strerror vsnprintf (i_init2_of GR.RSt Z GR.r_malloc GR.r_free GR.r_fresh)
           (i_inflate_of GR.RSt Z) (i_reset_of Z) (i_end_of GR.RSt Z GR.r_free) gfuel GDS (ISof gptr) popsE out
           (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl) simw_E0 model_wg_E0 fuzz_gzW_E0 eq_refl canon_row_plain_E0
           GzInst.GzNameOk.name_ok).
Qed.

End E0.
End E0Inst.
