(* SPDX-License-Identifier: MIT *)
(** * GzAT.GzCase11Fill — the harness loop's case 11 (gzprintf) at the ASan instance, and all 26 cases


    [case11_fill]: GzAH/HarnessCase11's [case11A] at GzAT/GzCasesFill's instance:
    - GZPRINTF: GzAW/PGzprintfOkA's [gzprintf_okA], whose gzvprintf is GzAW/PGzprintfA's [gzvprintf_okA] at the
      fill's gz_error, gz_init, gz_zero and gz_comp ([GzCasesFill.f_err], [f_init], [f_zero2], [f_comp2]) and, at
      zlib 1.4, gz_vacate's contract GzAW/PGzprintfTailA's [gz_vacate_okA] at the
      fill's gz_comp, at the stack bound [80 + max RT_STACK (gz_comp's)] (1.3.1: gzvprintf's tail [vp_tail_okA]);
    - CR_PRINTF_A: GzAInstP/HarnessTabA's [tab_cr_printf];
    - the laws and the table rows as GzCasesFill fills them.
    Two premises depend on the instance's vsnprintf and stay section hypotheses for the tops (the ASan halts top at
    its vsnprintf with the VPRL, projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzADrv/TopEqA.v at E0's): [HVSN], vsnprintf's interceptor contract (IcptSnA's
    [vsn_callA], at a stack bound [vsn_stk]), and [PFS_A], case 11's five texts.
    [cases_fill_all]: GzCasesFill's [cases_fill] with CASE11 := [case11_fill]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Shadow RT_iface RT_rep RT_artfacts RT_iclifts RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzContractsA GzReadContractsA GzLibContractsA RtCalleesA
  IcptGz I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAS Require Import GzCloseContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import GzCreditA GzWriteContractsA GzPotA GzDeflCallsA
  GzWriteCallsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzEnvA GzObsA GzZrdA GzZriA GzFkA GzStackA GzCalleesA
  GzCalleeTabA GzFqA GzDeflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require GzDEndA GzDRstA GzDInitA GzCCalleesA GzDeflAM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDAA Require DAA_ParStmt DAA_ParModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessProP HarnessDefsP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInstP Require Import HarnessLawsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzStkbA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInstP Require HarnessTabA.
(* GzCompPremA's imports, so that its hypotheses read here as there. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Z_trees_iface Z_dresetA L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Zlib_iface ZA_kit ZG_dview ZG_drep Z_dimgA Zg_defl_ifaceA Z_fwA
  Z_deflateA ZA_env Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDAA Require Import DAA_Zrd DAA_Stmt4 DAA_Q2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDA Require Import Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Zg_dinit_ifaceGA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzWA Require Import WA_DInit2m.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import ArtIsn I_rtaGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import RT_xfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import IcptSnA KitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAS Require Import GzLeafA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import ArtIsnSn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzC3A Require ISn ISnBr.
(* GzApiInstR's. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzReadCallsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzIA Require Import IA_Calls IA_CallsReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require PGzzeroA PGzsetparamsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAT Require GzCasesInstA GzApiInstR GzCompPremA GzHaltsCloseA GzHaltsCloseA3
  GzHaltsCloseA4 GzHaltsCloseA5 GzDeChkA GzDeflIoA2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require GzStkiA GzDParamsAM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require HarnessCase11.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessCase11S HarnessLoopP HarnessVlaInstA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInstP Require Import HarnessPotLawsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require IcptGz PGzgetcOkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require PGzprintfA PGzprintfOkA PGzprintfTailA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAT Require GzCasesFill.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Case11Fill.
Context {CE : Ceiling}.
Context {DS : Type}.
(** GzCasesInstA's variables. *)
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt ((IRealS.istate gptr) + Z).
Variable i_inflate : Ceiling -> (IRealS.istate gptr) -> list Z -> Z -> M GSt ((IRealS.istate gptr) * Z * list Z * Z * option (list Z)).   (* [gzat14] GzOps gi_inflate is monadic at the 1.4 model; A2: and it takes the ceiling, as GzInst/GzModels' gm_i_inflate does *)
Variable i_reset : (IRealS.istate gptr) -> (IRealS.istate gptr).
Variable i_end : Ceiling -> (IRealS.istate gptr) -> M GSt Z.
Variable gfuel : nat.
Variable emit : list Z -> M GSt unit.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
(** The runtime's contracts (GzHaltsA.RCA at the halts row, RCA_eq (projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzADrv/RcaEqW.v) at the equivalence row). *)
Variable RC : rt_contracts RTA.

(** GzCompPremA's numbers. *)
Local Notation dinv := dinvq.
Local Notation cstack_of := cstackA.
Local Notation xs := xsA.
Local Notation crC := 1%Z.
Local Notation crK := 12%Z.
Local Notation crphi := (fun d : DS => Z.max 0 ((3 * WcA (dx d) + 16382) / 16383)).
Local Notation crPHI0 := 0%Z.
Local Notation cfk_of := cfkA.
Local Notation psi := (psiA dx crphi).
Local Notation KR := 9%Z.
Local Notation KP := 3%Z.
Local Notation crKP := KP.
Local Notation lv_of := lv_pd.
Local Notation CRD := crd_A.

Local Notation G := (gzst gptr DS (IRealS.istate gptr)).
Local Notation GOPS := (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                          (i_init2 CE) (i_inflate CE) i_reset (i_end CE)).
Local Notation GOPSC := GOPS (only parsing).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).
Local Notation HPOT := (@cr_potw gptr DS (IRealS.istate gptr) crC crK crphi).
Local Notation CS cs := (case_stmtA GOPS (hzops emit) gfuel gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
                           IRealS.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr HPOT cs).

(** The model rows (GzCompPremA's text; GzADrv/D_instGFacts gives them at E0's models). *)
Variable sdx : DS -> deflate_state -> DS.
Hypothesis DX_SDX : forall d x, dx (sdx d x) = x.
Hypothesis PTR_SDX : forall d x, ds (sdx d x) = ds d /\ dw (sdx d x) = dw d /\ dp (sdx d x) = dp d
                                 /\ dh (sdx d x) = dh d /\ db (sdx d x) = db d.
Hypothesis DTIN : d_tin = d_tinA dx.
Hypothesis DTOUT : d_tout = d_toutA dx.
Hypothesis GRESET : forall d, gd_reset GOPSC d = GzDRstA.gd_reset_ofA dx sdx d.
Hypothesis GDEFL : forall d inb ao flush, gd_deflate GOPSC d inb ao flush = gd_deflate_ofA dx sdx d inb ao flush.
Variable mk : deflate_state -> gptr -> gptr -> gptr -> gptr -> gptr -> DS.
Hypothesis MK : forall x a b c e f, dx (mk x a b c e f) = x /\ ds (mk x a b c e f) = a /\ dw (mk x a b c e f) = b
  /\ dp (mk x a b c e f) = c /\ dh (mk x a b c e f) = e /\ db (mk x a b c e f) = f.
Hypothesis GINIT : forall level strategy, gd_init2 GOPSC level strategy = GzDInitA.gd_init2_ofA mk level strategy.
Hypothesis PHI_INIT : forall G lv st a b c e f, crphi (mk (dinitG2_of G lv st) a b c e f) <= crPHI0.
Hypothesis GEND : forall d, gd_end GOPSC d = GzDEndA.gd_end_ofA dx ds dw dp dh db GOPSC d.
Hypothesis GIEND : forall i, gi_end GOPSC i = IRealS.gi_end_of (gfree GOPSC) i.
Hypothesis GIINIT : gi_init2 GOPSC = IRealS.gi_init2_of (gmalloc GOPSC) g_fresh.
Hypothesis ITIN : i_tin = @IRealS.i_tin gptr.
Hypothesis ITOUT : i_tout = @IRealS.i_tout gptr.

(** deflateParams' model (gzsetparams' callee, GzAInst/GzDeflA's [gA_dparams_cspecA]; D_instGFacts' kind) and the
    one path fact that needs the widened DX (GzAInst/GzDParamsDinvAM's [m_dp_dinv], an overlay-asan-h0 file: the
    halts-home and equivalence tops pass it). *)
Hypothesis GPARAMS : forall d ao level strategy, gd_params GOPS d ao level strategy = gd_params_ofA dx sdx d ao level strategy.
Hypothesis DP_DINV : forall x level strategy ao, dinv x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  dinv (fst (DAA_ParModel.deflateParams_core
               (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z.DeflateState.set_strm x
                  (call_strmA (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z.DeflateState.ds_strm x) [] ao)) level strategy)).
(* Z's DeflateState named in full (spec/zmodel/DeflateState also defines set_strm / ds_strm). *)

(** The two vsnprintf facts the tops pass: its interceptor contract at a stack bound, and case 11's five texts. *)
Variable vsn_stk : Z.
Hypothesis HVSN_STK : 128 + vsn_stk <= STK FGzvprintf.
Hypothesis HVSN : IcptSnA.vsn_callA gaddr genvA gframeA clA_live clA_frames RTA gnstepA GOPS vsn_stk.
Hypothesis PFS_A : pf_someA GOPS.
(** GzAT/GzApiInstR's GIRESET (the model premise of inflateReset's contract,
    GzAInst/GzZriAReset), passed to GzCasesFill.cases_fill by fill_up's [eassumption]; the tops close it by
    reflexivity. *)
Hypothesis GIRESET : forall i, gi_reset GOPS i = IRealS.gi_reset_of i.

(** The callee budgets' signs at cstackA, by computation. *)
Lemma cstk0 : forall cf, 0 <= cstack_of cf.
Proof. intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity. Qed.

(** A stack fact: the caller's budget unfolded one level (GzStackA's frA over leafA and its callees' budgets). *)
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

(** The arithmetic facts and the instance's laws.  At the instance's fixed tables (cstackA, xsA, cr_pcr, fk_pcr,
    lv_pd) a closed row is decided by computation first; [stk] is for a row over a variable function name. *)
Local Ltac ar :=
  lazymatch goal with
  | |- _ /\ _ => split; ar
  | |- _ = _ => reflexivity
  | |- (_ <= _)%nat => first [ (apply Nat.leb_le; vm_compute; reflexivity) | (cbn; lia) ]
  | |- _ <= _ => first [ (apply Z.leb_le; vm_compute; reflexivity) | (cbn; lia) | stk ]
  end.

(** The fillers, each tried only on its own premise's shape (an [exact] tried on every goal can spend minutes
    unfolding an unrelated statement). *)
Local Ltac fill_new :=
  match goal with
  | |- context [GzDeflA.dlayI] =>
      first [ exact (GzDeflIoA2.gA_io ds dw dp dh db cstack_of) | exact (GzDeflIoA2.gA_iop ds dw dp dh db cstack_of) ]
  | |- context [DAA_ParStmt.deflateParams_cpsA] => exact (GzCompPremA.DPARAMS_CPS RC)
  | |- context [DAA_ParStmt.dparams_pathA4] => exact GzDParamsAM.m_dp_patha
  | |- context [cs_next_in] => exact GzDParamsAM.m_dp_strm
  | |- context [FINISH_STATE] => exact GzDParamsAM.m_dp_live
  | |- context [L_libA.LIB_A] => exact gA_lib
  | |- context [XAInflateInit2_] => exact GzStkiA.gA_stki
  | |- forall _ : DS, 0 <= Z.max 0 _ => intro; apply Z.le_max_l
  | |- forall d : DS, _ -> Z.max 0 _ = _ => exact (GzCompPremA.PHI dx)
  end.

(** An arithmetic row goes to [ar] alone: at the fixed tables the generic [exact] / [apply] alternatives would make
    the unifier compute the concrete stack and credit tables (minutes per goal). *)
Local Ltac ar_or t :=
  lazymatch goal with
  | |- (_ <= _)%nat => ar
  | |- _ <= _ => ar
  | |- _ => t
  end.

Local Ltac cf0 :=
  ar_or ltac:(
      first [ eassumption | exact RC | exact cstk0 | exact GzDeChkA.gA_de_chk
            | exact rta_art_facts | exact gA_nstep_obs | exact gA_env_laws | exact gA_client_laws | exact gA_wr_frame
            | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact gA_zri_keep
            | exact (gA_zrd_framed gaddr dx ds dw dp dh db dinv) | exact gA_zri_framed
            | exact (GzHaltsCloseA.gA_zrd_weak dx ds dw dp dh db dinv)
            | fill_new
            | exact gA_heap_below | exact gA_owned_align | exact gA_owned_align8 | exact gA_rd_frame
            | exact gA_client_keep | exact GzHaltsCloseA.gA_cl_errno
            | (eapply gA_law_A_keep; exact rta_art_facts) | apply gA_law_A_client
            | (intros; reflexivity) | ar ]).



(** GzCasesFill's callee statements at this section's instance. *)
Local Ltac fill_up :=
  lazymatch goal with
  | |- PGzgetcOkA.stack_malloc_contract_fc _ _ => exact (PGzgetcOkA.stack_malloc_contract_fc_of RTA 0 rta_stack_malloc_0)
  | |- (_ <= _) /\ _ => ar
  | |- _ => first [ eassumption | exact RC | (intros; reflexivity) | cf0 ]
  end.

Lemma g_init : gz_init_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of crphi crPHI0.
Proof. eapply GzCasesFill.f_init; fill_up. Qed.

Lemma g_comp2 : gz_comp_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Proof. eapply GzCasesFill.f_comp2; fill_up. Qed.

Lemma g_zero2 : gz_zero_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Proof. eapply GzCasesFill.f_zero2; fill_up. Qed.

Lemma g_err : gz_error_stmtA GOPS gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of.
Proof. eapply GzCasesFill.f_err; fill_up. Qed.

(** zlib 1.4: gz_vacate (PGzprintfTailA) at the instance, at the stack bound [VSTK]: its own 80-byte frame over
    the runtime's and gz_comp's budgets (gz_vacate is not a [gz_fn], so it has no row in GzStackA; gzvprintf's row
    covers [128 + VSTK] through gz_zero's, which sits 144 above gz_comp's). *)
Local Notation VSTK := (80 + Z.max RT_STACK (STK FGz_comp)).

Lemma g_vac : PGzprintfTailA.gz_vacate_stmtA gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA gframeA
  clA_live clA_frames RTA GOPS gfuel VSTK wr_ok gnstepA fk_pcr crC crK crphi.
Proof.
  eapply PGzprintfTailA.gz_vacate_okA with (client := gclientA) (pc_of := gpcA) (stack_of := STK);
    try ar_or ltac:(lazymatch goal with
                    | |- context [gz_comp_stmt2A] => exact g_comp2
                    | |- context [law_owned_align] => exact gA_owned_align
                    | |- _ => fill_up
                    end).
  all: try ar.
Qed.

(** zlib 1.4 (A2): a credit sign `0 <= cr_pcr fn` is GzFkA's [cr_pcr_nonneg], taken by the goal's shape only: [ar]'s
    computation does not decide it (the table holds cri_A), and an [exact] tried on every `<=` row makes the unifier
    compute the stack table (the 900 s cut of build c55). *)
Local Ltac ar14 :=
  lazymatch goal with
  | |- _ /\ _ => split; ar14
  | |- 0 <= cr_pcr _ => exact (cr_pcr_nonneg _)
  | |- _ => ar
  end.

(** gz_error's [Orest] bound on the stream's blocks (the write texts' [Hdblen] / [Hiblen]; GzAT/GzApiInstW's
    lines). *)
Local Ltac blen :=
  lazymatch goal with
  | |- forall i, (length (IRealS.iblocks i) <= _)%nat =>
      let i := fresh "i" in intros i; unfold IRealS.iblocks; destruct (IRealS.ii_w i); cbn; lia
  | |- forall d, (length (DBL d) <= _)%nat => let d := fresh "d" in intros d; cbn; lia
  end.

(** gzvprintf (PGzprintfA) at the instance. *)
Lemma g_vprintf : PGzprintfA.gzvprintf_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof.
  eapply PGzprintfA.gzvprintf_okA with (client := gclientA) (vsn_stkA := vsn_stk) (vac_stk := VSTK);
    try (lazymatch goal with
         | |- 128 + vsn_stk <= _ => exact HVSN_STK
         | |- 0 <= cr_pcr _ => exact (cr_pcr_nonneg _)
         | |- forall _, (length _ <= _)%nat => blen
         | |- _ =>
             ar_or ltac:(lazymatch goal with
                         | |- context [gz_init_stmtA] => exact g_init
                         | |- context [gz_zero_stmt2A] => exact g_zero2
                         | |- context [gz_comp_stmt2A] => exact g_comp2
                         | |- context [gz_error_stmtA] => exact g_err
                         | |- context [PGzprintfTailA.gz_vacate_stmtA] => exact g_vac
                         | |- context [IcptSnA.vsn_callA] => exact HVSN
                         | |- _ => fill_up
                         end)
         end).
  all: try ar14.
Qed.

(** gzprintf (PGzprintfOkA) at the instance. *)
Lemma g_printf : gzprintf_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof.
  eapply PGzprintfOkA.gzprintf_okA with (client := gclientA);
    try (lazymatch goal with
         | |- 0 <= cr_pcr _ => exact (cr_pcr_nonneg _)
         | |- _ /\ _ => ar14
         | |- _ =>
             ar_or ltac:(lazymatch goal with
                         | |- context [PGzprintfA.gzvprintf_stmtAr] => exact g_vprintf
                         | |- _ => fill_up
                         end)
         end).
  all: try ar14.
Qed.

(** The harness kit's laws at the instance, as GzCasesInstA's kfill0 fills them for the other cases. *)
Local Ltac kfill11 :=
  first [ exact gA_cl_push_laws | exact gA_client_sub | exact credit_budget_pcr | exact GzCasesInstA.lv24_inst
        | exact GzCasesInstA.STKB | exact GzCasesInstA.STKV
        | (eapply GzCasesInstA.hpot0_inst; fill_up) | (eapply GzCasesInstA.hpot_back_inst; fill_up)
        | (eapply gA_law_fdropA; exact rta_art_facts) | exact gA_wr_env
        | exact rta_alloca_poison | exact rta_allocas_unpoison | exact rta_asan_memset | exact rta_asan_memcpy
        | exact (gA_vla_open_z gnstepA obsF emit) | exact (gA_vla_close_a gnstepA obsF emit) ].

(** Case 11 at the instance (HarnessCase11). *)
Lemma case11_fill : CS 11.
Proof.
  eapply HarnessCase11.case11A;
    try ar_or ltac:(lazymatch goal with
                    | |- context [gzprintf_stmtAr] => exact g_printf
                    | |- context [pf_someA] => exact PFS_A
                    | |- context [cr_flusho] => eapply HarnessTabA.tab_cr_printf
                    | |- _ => fill_up
                    end).
  all: try kfill11.
  all: try ar.
Qed.

(** All 26 cases. *)
Theorem cases_fill_all : forall cs, 0 <= cs < 26 -> CS cs.
Proof. eapply GzCasesFill.cases_fill; first [ exact case11_fill | fill_up ]. Qed.

End Case11Fill.
