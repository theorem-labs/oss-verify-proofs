(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode Ceiling Image Stage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import Unforced.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe STree Malloc Stdio Driver Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg GzTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzOblAll GzOblC GzOblC11 GzHaltsRows.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs ImplGzClosed.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWCompTop MWApi MWInst MWInstG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzMW Require Import MWRowsG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzPf80.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBDrv LBStub LBTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MDriver MApiS MHarnessP MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MHarnessMF MDriverMF MTopMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRowsInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MNoExit MSoundW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import GzRef GzEqStmt PDW PDNodes PDPaths PDCanonRow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ITree.Exc.
Open Scope Z_scope.

Local Notation VS := (gvs_of F_fpglue.FPP_gz).
Local Notation PC := Src_zlib_gzio_fuzzer_repro.M.init_pc.
Local Notation PH := Src_zlib_gzio_fuzzer_repro.M.phdrs.
Local Notation popsC CE := (@pops CE ISs i_init2_s i_inflate_s i_reset_s i_end_s VS).
Local Notation rcallR := (ref_call ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel).

(** The harness's stack budget is not negative. *)
Lemma gm_stack_nonneg : 0 <= gzio_gz_stack gm_cs gm_xs.
Proof. pose proof (gzio_STK gm_cs gm_xs FGzopen). lia. Qed.

(** GzTop's obligations at every ceiling and run draw, from the closed open list (GzHaltsRows' route). *)
Lemma obl_inst : forall (CE : Ceiling) (RN : RunRnd), @gm_obligations CE RN VS gz_fuel.
Proof.
  intros CE RN. exact (gm_obligations_of_open VS gz_fuel (gm_open_of_c VS gz_fuel (@gm_open_c_inst CE RN gz_fuel))).
Qed.

(** PDCanonRow's RUN_LS_ALL at the stub: GzLB/LBTop with LBStub's six. *)
Lemma run_ls_all_inst : forall CE : Ceiling, @run_LS_stmt CE (run_g (popsC CE) ghops gz_fuel).
Proof.
  intros CE.
  exact (run_LS_all i_init2_s i_inflate_s i_reset_s i_end_s ibl_s VS gz_fuel I_BND_s (fun CE' => @I_INIT_s CE')
           (fun CE' => @I_END_s CE') (fun _ : Ceiling => I_INFL_s) I_RESET_s CE).
Qed.

(** PDCanonRow's NOEXIT_ALL at the instance. *)
Lemma noexit_all_inst : forall (CE : Ceiling) out d s, noexit (fuzz_one_p (popsC CE) (hzops out) gz_fuel d s).
Proof.
  intros CE out d s.
  exact (@fuzz_one_p_noexit CE GDS GIS gm_strerror VS (@gm_d_init2 CE) gm_d_deflate gm_d_reset gm_d_params
           (@gm_d_end CE) (@gm_i_init2 CE) gm_i_inflate gm_i_reset (@gm_i_end CE) gz_fuel out
           (@NE_gm_d_init2 CE) (@NE_gm_d_end CE) (@NE_gm_i_init2 CE) NE_gm_i_inflate (@NE_gm_i_end CE) d s).
Qed.

Section Inst.
Variable lim : Z.
Hypothesis HLIM : KLIM + SMALLREQ <= lim.
(** SOUND at the instance: PDCanonRow's SIMW_ALL. *)
Hypothesis SIMW_ALL : forall (CE : Ceiling) out d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b < 256) d -> call_pre_g s mo ->
  wpathP PnG (fuzz_one_p (popsC CE) (hzops out) gz_fuel d s) mo w tr (Ok (r, s')) mo' w' ->
  tr = [] /\ ps_so (gs_p s') = ps_so (gs_p s)
  /\ rcallR d (m_fds mo) (m_fs mo) w = Some (r, m_fds mo', m_fs mo', w') /\ call_pre_g s' mo'.

(** H_IMPL: the program refines the plain image, at the run's ceiling. *)
Lemma h_impl : forall en inp, row_pre PC PH en inp ->
  impl psegs (at_node psegs) (tree_of ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel lim en inp)
    (epost (fun (_ : unit) (_ : machine_state) => True)) (ms0 psegs PC PH en inp).
Proof.
  intros en inp (Hve & Hvi & _ & _).
  exact (impl_gz_closed gm_strerror VS (@gm_d_init2 (ceiling_of_sp (bv_unsigned (en_sp en)))) gm_d_deflate
           gm_d_reset gm_d_params (@gm_d_end (ceiling_of_sp (bv_unsigned (en_sp en))))
           (@gm_i_init2 (ceiling_of_sp (bv_unsigned (en_sp en)))) gm_i_inflate gm_i_reset
           (@gm_i_end (ceiling_of_sp (bv_unsigned (en_sp en)))) gz_fuel (gzio_gz_stack gm_cs gm_xs)
           gm_stack_nonneg gm_gzsb en inp (mo0 psegs lim en inp)
           (fun RN => fuzz_one_gz_ok gm_strerror VS (@gm_d_init2 (ceiling_of_sp (bv_unsigned (en_sp en))))
                        gm_d_deflate gm_d_reset gm_d_params (@gm_d_end (ceiling_of_sp (bv_unsigned (en_sp en))))
                        (@gm_i_init2 (ceiling_of_sp (bv_unsigned (en_sp en)))) gm_i_inflate gm_i_reset
                        (@gm_i_end (ceiling_of_sp (bv_unsigned (en_sp en)))) gz_fuel gm_cs gm_xs gm_zrd gm_zri
                        gm_d_tin gm_d_tout gm_i_tin gm_i_tout gm_dblocks gm_iblocks
                        (obl_inst (ceiling_of_sp (bv_unsigned (en_sp en))) RN))
           (gfd_ok_init psegs (segments_reserved psegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) Hve Hvi).
Qed.

(** H_SAFE: the tree's leaves are unreachable and it is safe at [nstep] (GzM/MTopMF at the instance). *)
Lemma h_safe : forall en inp, row_pre PC PH en inp ->
  leaves_unreachable_m nstep (tree_of ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel lim en inp)
    (mo0 psegs lim en inp)
  /\ tsafe nstep nsafe (tree_of ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel lim en inp)
       (mo0 psegs lim en inp).
Proof.
  intros en inp (Hve & Hvi & HN1 & HN2).
  pose proof (valid_input_va_size _ Hvi) as HSv.
  exact (@gz_prog_p_model_ok_mf (ceiling_of_sp (bv_unsigned (en_sp en))) GDS GIS MIsInvInstL.gm_isinv gm_dblocks gm_iblocks
           (hd_dsinv mi_dsinv mi_dlive mi_dbud) (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105)
           gm_strerror VS (@gm_d_init2 (ceiling_of_sp (bv_unsigned (en_sp en)))) gm_d_deflate gm_d_reset gm_d_params
           (@gm_d_end (ceiling_of_sp (bv_unsigned (en_sp en)))) (@gm_i_init2 (ceiling_of_sp (bv_unsigned (en_sp en))))
           gm_i_inflate gm_i_reset (@gm_i_end (ceiling_of_sp (bv_unsigned (en_sp en)))) gz_fuel emit_out pstage
           (@gm_api_rows (ceiling_of_sp (bv_unsigned (en_sp en))) VS gz_fuel gz_fuel_ok) GzPf80.pf80_gvs
           emit_out_ok_mspec 138 (105 * KMAX + 114) gm_ob0 gm_wc ltac:(unfold KMAX; lia) gm_cap
           psegs PC PH lim en inp psegs_ok Hve (valid_input_either_of_valid_input _ Hvi) (conj HN1 HN2)
           (run_ceiling_eq PC PH en inp HSv Hve)).
Qed.

(** E0'S ROW AT THE PLAIN INSTANCE: GzEqStmt's CANON_ROW at the plain image. *)
Theorem canon_row_inst : CANON_ROW ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel psegs PC PH lim.
Proof.
  exact (canon_row_plain ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel PC PH lim h_impl h_safe HLIM
           run_ls_all_inst SIMW_ALL noexit_all_inst).
Qed.

End Inst.
