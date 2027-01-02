(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts RT_iclifts RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzReadContractsB GzLibContractsB RtCalleesB
  IcptGz I_alloca GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB GzDeflCallsB GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB GzCalleesB
  GzCalleeTabB GzFqB GzDeflB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzDEndB GzDRstB GzDInitB GzCCalleesB GzDeflAM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAA Require DAA_ParModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require DAB_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessProP HarnessDefsP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzStkbB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInstP Require HarnessTabB.
(* GzCasesFillB's remaining imports, verbatim, so that its section reads here as there. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Z_trees_iface Z_dresetA L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zlib_iface ZA_kit Z_dimgA Zg_defl_ifaceA Z_fwA Z_deflateA ZA_env
  Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require Import DAB_Zrd DAB_Stmt4 DAB_Q2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDA Require Import Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zg_dinit_ifaceGA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzWA Require Import WA_DInit2m.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import ArtIsn I_rtaGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_xfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import IcptSnB KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import ArtIsnSn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3B Require ISnBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require PGzzeroB PGzsetparamsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAT Require GzDeChkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzStkiA GzDParamsAM.
(* GzCasesInstB's kit imports (the laws case 11 needs, as there). *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessLoopP HarnessVlaInstB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInstP Require Import HarnessLawsB HarnessPotLawsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require HarnessCase11 HarnessCase11S.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require GzCasesInstB GzCasesFillB GzHaltsCloseB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require GzVacateB PGzvacateB PGzprintfB PGzvprintfB PGzprintfOkB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Case11Fill.
Context {CE : Ceiling}.
Context {DS : Type}.
(** GzCasesFillB's variables. *)
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt ((IRealS.istate gptr) + Z).
Variable i_inflate : (IRealS.istate gptr) -> list Z -> Z -> M GSt ((IRealS.istate gptr) * Z * list Z * Z * option (list Z)).
Variable i_reset : (IRealS.istate gptr) -> (IRealS.istate gptr).
Variable i_end : Ceiling -> (IRealS.istate gptr) -> M GSt Z.
Variable gfuel : nat.
Variable emit : list Z -> M GSt unit.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
Variable RC : rt_contracts RTA.

(** GzCasesFillB's numbers. *)
Local Notation dinv := dinvq.
Local Notation cstack_of := cstackA.
Local Notation xs := xsA.
Local Notation crC := 1%Z.
Local Notation crK := 12%Z.
Local Notation crphi := (fun d : DS => Z.max 0 ((3 * WcA (dx d) + 16382) / 16383)).
Local Notation crPHI0 := 0%Z.
Local Notation lv_of := lv_pd.

Local Notation G := (gzst gptr DS (IRealS.istate gptr)).
Local Notation GOPS := (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                          (i_init2 CE) i_inflate i_reset (i_end CE)).
Local Notation GOPSC := GOPS (only parsing).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).
Local Notation HPOT := (@cr_potw gptr DS (IRealS.istate gptr) crC crK crphi).
Local Notation CS cs := (case_stmtA GOPS (hzops emit) gfuel gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
                           IRealS.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr HPOT cs).

(** GzCasesFillB's model rows, verbatim. *)
Variable sdx : DS -> deflate_state -> DS.
Hypothesis DX_SDX : forall d x, dx (sdx d x) = x.
Hypothesis PTR_SDX : forall d x, ds (sdx d x) = ds d /\ dw (sdx d x) = dw d /\ dp (sdx d x) = dp d
                                 /\ dh (sdx d x) = dh d /\ db (sdx d x) = db d.
Hypothesis DTIN : d_tin = d_tinA dx.
Hypothesis DTOUT : d_tout = d_toutA dx.
Hypothesis GRESET : forall d, gd_reset GOPSC d = GzDRstB.gd_reset_ofA dx sdx d.
Hypothesis GDEFL : forall d inb ao flush, gd_deflate GOPSC d inb ao flush = gd_deflate_ofA dx sdx d inb ao flush.
Variable mk : deflate_state -> gptr -> gptr -> gptr -> gptr -> gptr -> DS.
Hypothesis MK : forall x a b c e f, dx (mk x a b c e f) = x /\ ds (mk x a b c e f) = a /\ dw (mk x a b c e f) = b
  /\ dp (mk x a b c e f) = c /\ dh (mk x a b c e f) = e /\ db (mk x a b c e f) = f.
Hypothesis GINIT : forall level strategy, gd_init2 GOPSC level strategy = GzDInitB.gd_init2_ofA mk level strategy.
Hypothesis PHI_INIT : forall G lv st a b c e f, crphi (mk (dinitG2_of G lv st) a b c e f) <= crPHI0.
Hypothesis GEND : forall d, gd_end GOPSC d = GzDEndB.gd_end_ofA dx ds dw dp dh db GOPSC d.
Hypothesis GIEND : forall i, gi_end GOPSC i = IRealS.gi_end_of (gfree GOPSC) i.
Hypothesis GIINIT : gi_init2 GOPSC = IRealS.gi_init2_of (gmalloc GOPSC) g_fresh.
Hypothesis ITIN : i_tin = @IRealS.i_tin gptr.
Hypothesis ITOUT : i_tout = @IRealS.i_tout gptr.
Hypothesis GPARAMS : forall d ao level strategy, gd_params GOPS d ao level strategy = gd_params_ofA dx sdx d ao level strategy.
Hypothesis DP_DINV : forall x level strategy ao, dinv x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  dinv (fst (DAA_ParModel.deflateParams_core
               (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DeflateState.set_strm x
                  (call_strmA (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DeflateState.ds_strm x) [] ao)) level strategy)).
Hypothesis GIRESET : forall i, gi_reset GOPSC i = IRealS.gi_reset_of i.

(** GzCasesFillB's read side at the instance (the row gives them from GzBT/GzApiInstR2). *)
Hypothesis GZREAD : gzread_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZGETS : gzgets_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZFREAD : gzfread_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZUNGETC : gzungetc_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZGETC : gzgetc_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZGETC_ : gzgetc__stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZDIRECT : gzdirect_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis HCLR : close_rd_cspecA GOPS gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of rd_eof.
Hypothesis HCLW : close_wr_cspecA GOPS gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of wr_ok.

(** ** Case 11's own premises *)
Variable vsn_stk : Z.
Hypothesis HVSN_STK : 128 + vsn_stk <= STK FGzvprintf.
Hypothesis HVSN : IcptSnB.vsn_callA gaddr genvA gframeA clA_live clA_frames RTA gnstepA GOPS vsn_stk.
(** [the row: GzC3A/GzPf80A's bounds] the five texts exist and are at most 80 bytes. *)
Hypothesis PFS_A : HarnessCase11S.pf_someA GOPS.

Local Ltac stk :=
  cbn [gstkA];
  match goal with |- _ <= ?h _ _ => unfold h end; unfold frA, lmaxA; cbn [fold_right];
  pose proof (leafA_rt cstack_of xs);
  repeat match goal with
         | |- context [cstack_of ?c] =>
             lazymatch goal with
             | _ : cstack_of c <= leafA cstack_of xs |- _ => fail
             | _ => pose proof (leafA_cs cstack_of xs c)
             end
         | |- context [xs ?x] =>
             lazymatch goal with
             | _ : xs x <= leafA cstack_of xs |- _ => fail
             | _ => pose proof (leafA_xs cstack_of xs x)
             end
         end;
  lia.

Local Ltac ar :=
  lazymatch goal with
  | |- _ /\ _ => split; ar
  | |- _ = _ => reflexivity
  | |- (_ <= _)%nat => first [ (apply Nat.leb_le; vm_compute; reflexivity) | (cbn; lia) ]
  | |- _ <= _ => first [ (apply Z.leb_le; vm_compute; reflexivity) | (cbn; lia) | stk ]
  end.

Local Ltac ar_or t :=
  lazymatch goal with
  | |- (_ <= _)%nat => ar
  | |- _ <= _ => ar
  | |- _ => t
  end.

(** The credit terms' signs (GzCasesInstB's CR_C / CR_K / CR_phi at C = 1, K = 12 and the floored phi). *)
Local Ltac sgn :=
  first [ (intro; apply Z.le_max_l) | lia ].

(** The kit's laws at the instance, as GzCasesInstB's kfill0 fills them for the other cases. *)
Local Ltac kfill11 :=
  first [ exact GzCasesInstB.STKB | exact GzCasesInstB.STKV | exact GzCasesInstB.lv24_inst
        | (eapply GzCasesInstB.hpot0_inst; sgn) | (eapply GzCasesInstB.hpot_back_inst; sgn)
        | exact rta_art_facts | exact gA_nstep_obs | exact (fun _ _ _ _ => eq_refl) | exact (fun _ _ => eq_refl)
        | exact gA_env_laws | exact gA_client_laws | exact gA_cl_push_laws | exact gA_client_sub
        | exact (gA_law_A_keep RTA) | exact (gA_law_fdropA RTA)
        | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact gA_zri_keep | exact gA_wr_env
        | exact rta_asan_memset | exact rta_asan_memcpy | exact rta_alloca_poison | exact rta_allocas_unpoison
        | exact credit_budget_pcr | exact (gA_vla_open_z gnstepA obsF emit) | exact (gA_vla_close_a gnstepA obsF emit)
        (* r2: the trio's and gz_vacate's laws *)
        | exact gA_owned_align | exact gA_owned_align8 | exact gA_wr_frame | exact gA_client_keep
        | exact GzHaltsCloseB.gA_cl_errno | exact rta_stack_malloc_0 | exact (cr_pcr_nonneg _)
        | reflexivity | (intros; reflexivity) | sgn ].

(** gz_error's [Orest] bound on the stream's blocks (A's [blen]). *)
Local Ltac blen :=
  lazymatch goal with
  | |- forall i, (length (IRealS.iblocks i) <= _)%nat =>
      let i := fresh "i" in intros i; unfold IRealS.iblocks; destruct (IRealS.ii_w i); cbn; lia
  | |- forall d, (length (DBL d) <= _)%nat => let d := fresh "d" in intros d; cbn; lia
  end.

(** GzCasesFillB's write callees at this section's instance (its premises are this section's hypotheses). *)
Local Ltac up := first [ eassumption | exact RC | (intros; reflexivity) ].
Local Ltac upfail := match goal with |- ?g => fail 0 "UNFILLED:" g end.

Lemma g_init : gz_init_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of crphi crPHI0.
Proof. eapply (@GzCasesFillB.f_init CE DS); try up. all: upfail. Qed.

Lemma g_comp2 : gz_comp_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Proof. eapply (@GzCasesFillB.f_comp2 CE DS); try up. all: upfail. Qed.

Lemma g_zero2 : gz_zero_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Proof. eapply (@GzCasesFillB.f_zero2 CE DS); try up. all: upfail. Qed.

Lemma g_err : gz_error_stmtA GOPS gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of.
Proof. eapply (@GzCasesFillB.f_err CE DS); try up. all: upfail. Qed.

(** The trio's premises dispatched on the goal's head: no [exact] is tried on a goal of another head (an [exact]
    tried on every goal can spend minutes inside [g_vac]). *)
Local Ltac tfill :=
  lazymatch goal with
  | |- context [gz_comp_stmt2A] => exact g_comp2
  | |- context [gz_zero_stmt2A] => exact g_zero2
  | |- context [gz_init_stmtA] => exact g_init
  | |- context [gz_error_stmtA] => exact g_err
  | |- context [IcptSnB.vsn_callA] => exact HVSN
  | |- env_laws _ _ _ _ _ => exact gA_env_laws
  | |- client_laws _ _ _ => exact gA_client_laws
  | |- law_owned_align _ _ => exact gA_owned_align
  | |- law_wr_frame _ _ => exact gA_wr_frame
  | |- law_client_keep _ _ => exact gA_client_keep
  | |- law_A_keep _ _ _ _ _ _ => exact (gA_law_A_keep RTA)
  | |- zrd_keep_law _ _ _ _ => exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv)
  | |- zri_keep_law _ _ _ _ => exact gA_zri_keep
  | |- art_facts _ => exact rta_art_facts
  | |- stack_malloc_contract _ _ => exact rta_stack_malloc_0
  | |- _ = _ => reflexivity
  | |- _ /\ _ => ar
  | |- (_ <= _)%nat => ar
  | |- _ <= _ => first [ exact HVSN_STK | ar ]
  | |- _ => first [ exact (fun _ _ => eq_refl) | exact (fun _ _ _ _ => eq_refl) | exact gA_nstep_obs
                  | exact gA_owned_align8 | exact GzHaltsCloseB.gA_cl_errno | blen | (intro; apply Z.le_max_l) ]
  end.

(** gz_vacate at the instance: GzBW/PGzvacateB (deliver-vac1), over [g_comp2]. *)
Lemma g_vac : GzVacateB.gz_vacate_stmtA GOPS gfuel STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Proof.
  eapply PGzvacateB.gz_vacate_okA with (client := gclientA) (pc_of := gpcA).
  all: try tfill.
  all: upfail.
Qed.

Lemma g_vprintf : PGzprintfB.gzvprintf_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof.
  eapply PGzvprintfB.gzvprintf_okA with (client := gclientA) (vsn_stkA := vsn_stk).
  all: try lazymatch goal with
           | |- context [GzVacateB.gz_vacate_stmtA] => exact g_vac
           | |- _ => tfill
           end.
  all: upfail.
Qed.

Lemma g_printf : gzprintf_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof.
  eapply PGzprintfOkB.gzprintf_okA with (client := gclientA).
  all: try lazymatch goal with
           | |- context [PGzprintfB.gzvprintf_stmtAr] => exact g_vprintf
           | |- _ => tfill
           end.
  all: upfail.
Qed.

(** Case 11 at the instance (GzBH/HarnessCase11), every table named. *)
Lemma case11_fill : CS 11.
Proof.
  eapply HarnessCase11.case11A with (wr_ok := wr_ok) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr)
    (lv_of := lv_of) (C := crC) (K := crK) (phi := crphi) (PHI0 := crPHI0);
    try ar_or ltac:(lazymatch goal with
                    | |- context [gzprintf_stmtAr] => exact g_printf
                    | |- context [HarnessCase11S.pf_someA] => exact PFS_A
                    | |- context [cr_flusho] => (eapply HarnessTabB.tab_cr_printf; sgn)
                    | |- _ => kfill11
                    end).
  all: try ar.
  all: match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.

(** All 26 cases: GzCasesFillB's [cases_fill] with case 11 filled.  Each premise is this section's own hypothesis
    of the same name, except CASE11. *)
Theorem cases_fill_all : forall cs, 0 <= cs < 26 -> CS cs.
Proof.
  eapply (@GzCasesFillB.cases_fill CE DS) with (RC := RC) (sdx := sdx) (mk := mk);
    try lazymatch goal with
        | |- context [case_stmtA] => exact case11_fill
        | |- _ => eassumption
        end.
  all: match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.

End Case11Fill.
