(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_asan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import RT_iface RT_rep RT_artfacts D_defs I_iodefs X_xdefs L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require ArtXit StartupGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require GzNameOk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzEnvA GzObsA GzZrdA GzZriA GzFkA GzStackA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzADrv Require Import DrvT D_topG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAT Require Import GzHaltsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section HaltsInst.
Context {DS : Type}.
(** The model functions, as GzHaltsA's (those that allocate or free take the ceiling). *)
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt ((IRealS.istate gptr) + Z).
Variable i_inflate : Ceiling -> (IRealS.istate gptr) -> list Z -> Z -> M GSt ((IRealS.istate gptr) * Z * list Z * Z * option (list Z)).   (* [gzat14] GzOps gi_inflate is monadic at the 1.4 model *)
Variable i_reset : (IRealS.istate gptr) -> (IRealS.istate gptr).
Variable i_end : Ceiling -> (IRealS.istate gptr) -> M GSt Z.
Variable gfuel : nat.
Variable emit : list Z -> M GSt unit.
(** The deflate state's projections (GzW/DInstance's [dd_x], [dd_s] .. [dd_b] at the instance) and invariant. *)
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
(** The gz layer's statements, hypotheses here, at each ceiling. *)
Variable SA : Ceiling -> gz_open_A.
(** The reference call's projections ([T_gz]'s). *)
Variable rc_of : list Z -> Fs -> Z.
Variable fs_of : Fs -> Fs.
(** ICPT_SN's callee table and vsnprintf's budget, and the three statements still to be written. *)
Variables (cpc_of cstack_of : gz_callee -> Z) (vsn_stkA : Z).
(** The leaf budgets of GzStackA's table besides the callees' ([cstack_of]): the interceptors'. *)
Variable xs : gz_xcA -> Z.
Variables (icpt_alloca_A zlib_gz_A art_ceiling : Prop).

(** GzHaltsA's row at the instance, with the model-free rows discharged; its arguments are DRV, HWALK, GZA, ICPT_SN,
    ICPT_ALLOCA, ZLIB_A, ACEIL and HRUN. *)
Definition gzio_halts_asan_inst :=
  fun DRV HWALK GZA ICPT_SN ICPT_ALLOCA ZLIB_A ACEIL HRUN =>
  @gzio_halts_asan DS (IRealS.istate gptr) strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end
    gfuel emit gclA gpcA (gstkA cstack_of xs) (zrdA gaddr dx ds dw dp dh db dinv) zriA d_tin d_tout i_tin i_tout
    (dblocksA ds dw dp dh db) IRealS.iblocks genvA gframeA gclientA clA_live clA_frames gnstepA fk_pcr cr_pcr lv_pd
    SA (T_gz rc_of fs_of) (T_gz_no_kill rc_of fs_of) (T_gz_exits rc_of fs_of)
    (fun argv fs _ => T_gz_nil rc_of fs_of argv fs) cpc_of cstack_of vsn_stkA icpt_alloca_A zlib_gz_A art_ceiling
    DRV HWALK GZA ArtXit.rta_sr_flag ICPT_SN ICPT_ALLOCA ZLIB_A
    gA_env_laws gA_wr_frame gA_nstep_obs ltac:(apply gA_law_A_keep; exact rta_art_facts)
    ltac:(apply gA_law_A_client; exact rta_art_facts) gA_law_A_cl gA_owned_align8 gA_heap_below
    (gA_zrd_framed gaddr dx ds dw dp dh db dinv) gA_zri_framed gA_fake_frame_orders gA_live_orders credit_budget_pcr
    ACEIL HRUN GzNameOk.name_ok.

(** The halts row at the instance from DRV and the harness contract at every ceiling (GzHaltsA's composition:
    halting from a realization, start-up certificate, DRV at RCA); GzAT/GzHaltsWalkA's
    [fuzz_walk_inst] gives the contract at each ceiling. *)
Theorem gzio_halts_asan_inst2 :
  (rt_contracts RTA ->
   fuzz_gz_all strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel
     emit genvA gframeA gclientA clA_live clA_frames gnstepA ->
   forall (argv : list (list byte)) (fs : Fs) (c : config), valid_argv argv ->
   gzio_name_ok fs /\ gzio_name_canon fs ->
   START RTA OUT_repA ERR_repA XENVA LIB_A argv fs c -> rz asegs c (T_gz rc_of fs_of argv fs)) ->
  fuzz_gz_all strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel emit
    genvA gframeA gclientA clA_live clA_frames gnstepA ->
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Tgt_gzio_fuzzer_asan.M.loaded_segments Tgt_gzio_fuzzer_asan.M.init_pc Tgt_gzio_fuzzer_asan.M.phdrs).
Proof.
  intros DRV FZ. apply halts_allowed_T_scfg_budgets_of_core.
  apply (halts_core_of_srealizes (T_gz rc_of fs_of) ShippedBudgets.lim_source (T_gz_no_kill rc_of fs_of)
           (T_gz_exits rc_of fs_of)).
  intros en inp Hve Hvi.
  exact (StartupGz.startup_gz_lim (T_gz rc_of fs_of) (fun argv fs _ => T_gz_nil rc_of fs_of argv fs) (DRV RCA FZ)
           ShippedBudgets.lim_source LIMIT_le_source en inp Hve Hvi (GzNameOk.name_ok inp Hvi)).
Qed.

End HaltsInst.
