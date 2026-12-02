(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree Nodes RzCPS ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import FO.FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import FO.RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Layout A.Shadow B.RT_iface B.RT_state B.RT_rep B.RT_artfacts B.RT_iclifts B.R_isPoisoned B.I_consts B.I_iodefs B.TopA_iodefs B.X_xdefs B.X_open B.X_close B.X_exit B.I_read B.I_fprintf B.I_fwrite B.I_vprintf B.L_libA B.X_trinit B.D_iface B.D_defs B.D_kit B.D_libiface B.D_clx B.D_trdefs B.D_trpro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzM.MHarnessP GzM.MHarness GzM.MUniqSegW0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzMW.MWarm.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA WPathA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzB.StartupGzB GzB.CanonRowB GzB.EqRowB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzADrv.DrvTW GzBDrv.DrvDefs GzBDrv.DrvDefsW GzBDrv.D_brGW GzADrv.T3W GzBDrv.T3Ref GzADrv.RetsW GzBDrv.TopEqW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBDrv.D_modelG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ITree.Exc.
Open Scope Z_scope.

(** This root's Spec/Monad (the stage's GzFPA re-root has another one under the same short path). *)
Module SMonad := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Monad.

Local Notation AIMG :=
  (mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs).

(** GzADrv/D_modelW's [model_w_g] (its [rc_of_w gc] / [fs_of_w gc] are T3W's [rc_c gc fds0] / [fs_c gc fds0]). *)
Definition model_wg_stmt {DS IS : Type} (gops : gz_ops (SMonad.M GSt) gptr DS IS)
    (out : list Z -> SMonad.M GSt unit) (gfuel : nat)
    (gc : list Z -> list (word * FdEntry) -> Fs -> list bool -> option (Z * list (word * FdEntry) * Fs * list bool))
    : Prop :=
  forall fs0 (d : list Z), gz_fs_ok fs0 -> Forall (fun x => 0 <= x < 256) d ->
  exists s : GSt, gfd_ok s /\ warm [] (ps_m (gs_p s)) /\ gs_fds s = fds0 /\ gs_fs s = fs0 /\
    forall mo, m_fds mo = fds0 -> m_fs mo = fs0 ->
    @ImplMA.unr_free node gnstepAW (Z * GSt) (fuzz_one_p gops (hzops out) gfuel d s) mo
    /\ ImplMA.prog_free node gnstepAW (fuzz_one_p gops (hzops out) gfuel d s) mo
    /\ forall (w : list bool) a s' mo1 w',
         wpathA gnstepAW (fuzz_one_p gops (hzops out) gfuel d s) mo w [] (Ok (a, s')) mo1 w' ->
         a = rc_c gc fds0 d fs0 w /\ m_fds mo1 = fds0 /\ m_fs mo1 = fs_c gc fds0 d fs0 w.

Section TopEqWI.
Context {DS IS : Type}.
Variable gops : gz_ops (SMonad.M GSt) gptr DS IS.
Variable out : list Z -> SMonad.M GSt unit.
Variable gfuel : nat.
Hypothesis GB : forall A B (m : SMonad.M GSt A) (k : A -> SMonad.M GSt B), gbind gops m k = SMonad.mbind m k.
Hypothesis GR : forall A (a : A), gret gops a = SMonad.mret a.
Local Notation hops := (hzops out).

(** The reference call (GzEq/GzRef's [gz_call ..]). *)
Variable gc : list Z -> list (word * FdEntry) -> Fs -> list bool -> option (Z * list (word * FdEntry) * Fs * list bool).
Hypothesis GC_01 : forall d FS w r fds' FS' w', gc d fds0 FS w = Some (r, fds', FS', w') -> r = 0 \/ r = -1.
Hypothesis SIMW : SIM_W gops gfuel gnstepAW gc.
Hypothesis MODEL_WG : model_wg_stmt gops out gfuel gc.

(** T3Ref's model premise at the reference call: MODEL_W's state, the model [mo_at FS]. *)
Lemma M_inst : forall d FS, DOKb d -> gz_fs_ok FS -> exists (t : itree node (exc (Z * GSt))) (mo : Model),
  (forall w, exists tr x mo' w', wpathA gnstepAW t mo w tr (Ok x) mo' w')
  /\ (forall w tr x mo' w', wpathA gnstepAW t mo w tr (Ok x) mo' w' ->
        gc d fds0 FS w = Some (fst x, fds0, m_fs mo', w') /\ gz_fs_ok (m_fs mo') /\ (fst x = 0 \/ fst x = -1)).
Proof.
  intros d FS HD HF.
  destruct (MODEL_WG FS d HF HD) as (s & _ & _ & Gfd & Gfs & HM).
  destruct (GzBDrv.D_modelG.mo_at_ok FS) as (MI & MH & MF & MS).
  destruct (HM (GzBDrv.D_modelG.mo_at FS) MF MS) as (UNR & PRG & UNQ).
  exists (fuzz_one_p gops hops gfuel d s), (GzBDrv.D_modelG.mo_at FS). split.
  - exact (wpathA_complete gnstepAW gAW_refex _ _ UNR PRG).
  - intros w tr [r s'] mo' w' Hp. cbn [fst].
    assert (CP : gs_fds s = m_fds (GzBDrv.D_modelG.mo_at FS) /\ gs_fs s = m_fs (GzBDrv.D_modelG.mo_at FS)
                 /\ gzio_name_ok (m_fs (GzBDrv.D_modelG.mo_at FS)) /\ gzio_name_canon (m_fs (GzBDrv.D_modelG.mo_at FS))).
    { rewrite MF, MS. split; [exact Gfd|]. split; [exact Gfs|]. exact HF. }
    assert (Hd0 : Forall (fun b => 0 <= b < 256) d) by (eapply Forall_impl; [| exact HD]; intros x Hx; exact Hx).
    destruct (SIMW out d s _ w tr r s' mo' w' Hd0 MI MH CP Hp) as (-> & _ & Ecall & (_ & _ & K1 & K2)).
    destruct (UNQ w r s' mo' w' Hp) as (_ & Efd & _).
    rewrite MF, MS, Efd in Ecall.
    split; [exact Ecall|]. split; [split; [exact K1| exact K2]|].
    exact (fuzz_one_p_wpath01 gops hops gfuel GB GR gnstepAW d s _ w [] r s' mo' w' Hp).
Qed.

(** D_brGW's MODEL_W at [rc_g] / [fs_g]: MODEL_W's payload is bytes, where they are [rc_c] / [fs_c]. *)
Lemma model_w_rc_g : model_w_stmt gops hops gfuel (rc_g gc) (fs_g gc) gz_fs_ok.
Proof.
  intros fs0 d HF HD. destruct (MODEL_WG fs0 d HF HD) as (s & G1 & G2 & _ & _ & HM).
  exists s. split; [exact G1|]. split; [exact G2|]. intros mo EF ES.
  destruct (HM mo EF ES) as (U & P & Q). split; [exact U|]. split; [exact P|].
  intros w a s' mo1 w' Hp. unfold rc_g, fs_g. rewrite (DOK_bytesb d HD). exact (Q w a s' mo1 w' Hp).
Qed.

Hypothesis RC : rt_contracts RTA.
Hypothesis FUZZW : fuzz_gzW_stmt gops hops gfuel RTA.

(** The ASan image's canonical row (GzB/EqRowB's [canon_row_of]) at [ctW]'s trace set over the reference call. *)
Theorem asan_canon_row_w : rz_cfg = alloc_forced_cfg ->
  EqRowB.canon_row_of (ctWT gc fds0) AIMG SanitizerBudgets.lim_target.
Proof.
  exact (asan_canon_row gc
           (ref_tot gnstepAW gc fds0 gz_fs_ok DOKb M_inst)
           (ref_keep gnstepAW gc fds0 gz_fs_ok DOKb M_inst)
           (ref_split gnstepAW gc fds0 gz_fs_ok DOKb M_inst)
           (fun d FS w r fds' FS' w' _ H => GC_01 d FS w r fds' FS' w' H)
           RC
           (fuzz_one_gW_of_gzW gops hops gfuel RTA OUT_repA ERR_repA IO_FPA LIB_A (rc_g gc) (fs_g gc) gz_fs_ok
              rta_art_facts FUZZW model_w_rc_g OUT_locA ERR_locA LIB_A_loc IO_imgA (fun _ H => H))).
Qed.

End TopEqWI.
