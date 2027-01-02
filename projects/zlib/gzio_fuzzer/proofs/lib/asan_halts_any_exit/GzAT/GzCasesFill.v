(* SPDX-License-Identifier: MIT *)
(** * GzAT.GzCasesFill — the harness loop's 26 cases at the ASan instance with their API premises filled from the
    instance files

    [cases_fill]: GzAT/GzCasesInstA's [gA_cases_inst] at GzAT/GzCompPremA's numbers (C = 1, K = 12, KP = 3, KR = 9,
    PHI0 = 0, phi the floored deflate credit, cstackA, cfkA, dinvq, crd_A, lv_pd), its API statements filled:
    - the read side from GzAT/GzApiInstR;
    - gz_init from GzCompPremA, gz_comp from GzAT/GzHaltsCloseA3, its second form and gz_zero from
      GzHaltsCloseA4, gz_zero's second form from GzAW/PGzzeroA, gzsetparams from GzAW/PGzsetparamsA (deflateParams
      from GzAInst/GzDeflA), gzclose from GzHaltsCloseA5.
    The credit-table rows are GzAInstP/HarnessTabA's at C = 1, K = 12 (CR_PUTS_A .. CR_CLOSE_A); the stack bounds and
    the kept-frame law are GzCasesInstA's own (at cstackA / xsA); IO / IOP are GzAT/GzDeflIoA2's; STKI is
    GzAInst/GzStkiA's; gz_error's and gz_init's rows are GzCompPremA's cp_hcre / cp_hlve / cp_hresi; deflateParams'
    leaves are GzAInst/GzDParamsAM's; the other table rows hold by computation at the head's tables.
    It is generic in the zlib models (GzCasesInstA's variables) and stated at gnstepA: the halts row's assembly passes
    GzAT/GzHaltsA.RCA as [RC], the equivalence row RCA_eq (projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzADrv/RcaEqW.v) and moves the cases to gnstepAW with
    cases_W (projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzADrv/EqCasesW.v).  What stays open is a named section hypothesis: the model rows (GzADrv/D_instGFacts at
    E0's models, GPARAMS included), DP_DINV (GzAInst/GzDParamsDinvAM's m_dp_dinv needs the widened DX) and case 11. *)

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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CasesFill.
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
Variable i_inflate : Ceiling -> (IRealS.istate gptr) -> list Z -> Z -> M GSt ((IRealS.istate gptr) * Z * list Z * Z * option (list Z)).   (* [gzat14] GzOps gi_inflate is monadic at the 1.4 model *)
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
(* Z's DeflateState named in full (spec/zmodel/DeflateState also defines set_strm / ds_strm, and
   the bare name resolved there and Rocq reported "x has type deflate_state while it is expected DeflateState.deflate_state"). *)

(** GzCasesInstA's premise that stays open: case 11 (slot 2). *)
Hypothesis CASE11 : CS 11.

(** GzAT/GzApiInstR's GIRESET, the model premise of inflateReset's contract
    (GzAInst/GzZriAReset): the instance's inflate reset is IRealS's; the tops close it by reflexivity. *)
Hypothesis GIRESET : forall i, gi_reset GOPSC i = IRealS.gi_reset_of i.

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


(** gz_comp's callees at the instance (GzCompPremA). *)
Lemma f_wra : write_ok_specA GOPS gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of wr_ok.
Proof. eapply GzCompPremA.cp_wra; try cf0. Qed.

Lemma f_defla : deflate_cspecA GOPS gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstack_of cfk_of crC psi.
Proof. eapply GzCompPremA.cp_defla with (sdx := sdx); try cf0. Qed.

Lemma f_dresa : dreset_cspecA GOPS gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstack_of cfk_of crC crphi KR.
Proof. eapply GzCompPremA.cp_dresa with (sdx := sdx); try cf0. Qed.

Lemma f_init : gz_init_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of crphi crPHI0.
Proof.
  eapply GzCompPremA.cp_inita with (mk := mk) (CRD := CRD) (HCRE := GzCompPremA.cp_hcre)
    (HLVE := GzCompPremA.cp_hlve) (HRESI := GzCompPremA.cp_hresi); try cf0.
Qed.

Lemma f_err : gz_error_stmtA GOPS gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of.
Proof.
  eapply GzCompPremA.ERRA with (CRD := CRD) (HCRE := GzCompPremA.cp_hcre) (HLVE := GzCompPremA.cp_hlve)
    (HRESI := GzCompPremA.cp_hresi); try cf0.
Qed.

Local Ltac cf1 :=
  lazymatch goal with
  | |- forall _, gi_reset _ _ = _ => exact GIRESET
  | |- _ =>
  ar_or ltac:(first [ exact f_wra | exact f_defla | exact f_dresa | exact f_init | exact f_err
                    | exact (GzCompPremA.cp_psi_lo dx) | exact (GzCompPremA.cp_psi_hi dx) | cf0 ])
  end.

(** gz_comp, its second form, gz_zero and its second form (GzHaltsCloseA3 / A4, PGzzeroA). *)
Lemma f_comp : gz_comp_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof. eapply GzHaltsCloseA3.gA_comp_inst with (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP); try cf1.
  Qed.

Lemma f_comp2 : gz_comp_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Proof. eapply GzHaltsCloseA4.gA_comp2_inst with (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP) (lv_of := lv_of);
  try cf1.
  Qed.

Lemma f_zero : gz_zero_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof. eapply GzHaltsCloseA4.gA_zero_inst with (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP); try cf1.
  Qed.

Lemma f_memset : memset_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. eapply GzHaltsCloseA4.gA_memset_inst; try cf1. Qed.

Lemma f_zero2 : gz_zero_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Proof.
  eapply PGzzeroA.gz_zero_ok2A with (cpc_of := cpcA) (cstack_of := cstack_of) (client := gclientA) (lv_of := lv_of);
    try ar_or ltac:(first [ exact f_comp2 | exact f_memset | cf1 ]).
  (* a row whose credit evar a later goal fixed *)
  all: try ar.
Qed.

(** gzclose (GzHaltsCloseA5). *)
Lemma f_close : gzclose_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof. eapply GzHaltsCloseA5.gzclose_inst5 with (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP); try cf1.
  Qed.

(** deflateParams at the instance: GzAInst/GzDeflA's [gA_dparams_cspecA], deflate's model facts from
    GzAInst/GzDeflAM, its CPS proof from GzCompPremA's [DEFL_CPS]. *)
Lemma f_dparams : dparams_cspecA GOPS gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstack_of cfk_of crC crphi KP.
Proof.
  rewrite DTIN, DTOUT.
  eapply GzDeflA.gA_dparams_cspecA with (sdx := sdx);
    try ar_or ltac:(
      first [ exact GzDeflAM.m_dpath | exact GzDeflAM.m_dzok | exact GzDeflAM.m_dfld | exact GzDeflAM.m_dcore
            | exact GzDeflAM.m_dlsf | exact GzDeflAM.m_dlive | exact GzDeflAM.m_dfin | exact GzDeflAM.m_drc
            | exact GzDeflAM.m_dall | exact GzDeflAM.m_dbuf | exact (GzCompPremA.DEFL_CPS RC)
            | exact GzCompPremA.ENV_MI | cf1 ]).
Qed.

(** gzsetparams (PGzsetparamsA; deflateParams from GzAInst/GzDeflA). *)
Lemma f_setp : gzsetparams_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0 crKP.
Proof.
  eapply PGzsetparamsA.gzsetparams_okA with (cpc_of := cpcA) (cstack_of := cstack_of) (cfk_of := cfk_of);
    try ar_or ltac:(first [ exact f_zero | exact f_comp2 | exact f_dparams | cf1 ]).
  all: try ar.
  (* gz_error's block bounds in PGzsetparamsA (Hdblen / Hiblen, as GzApiInstW's
     gA_dblocks_len6 / gA_iblocks_len6): dblocksA has 5 blocks, IRealS.iblocks at most 2. *)
  all: first [ (intros d; unfold dblocksA; cbn [length]; lia)
             | (intros i; unfold IRealS.iblocks; destruct (IRealS.ii_w i); cbn [length]; lia) ].
Qed.

(** The 26 cases.  Each API statement goes to its own filler by the statement's name: an [exact] of another API's
    statement makes the unifier unfold both (over 15 s for gzclearerr's and gzgetc_'s). *)
Local Ltac cfr :=
  ar_or ltac:(
  lazymatch goal with
  | |- context [gz_init_stmtA] => exact f_init
  | |- context [gz_comp_stmtA] => exact f_comp
  | |- context [gz_comp_stmt2A] => exact f_comp2
  | |- context [gz_zero_stmtA] => exact f_zero
  | |- context [gz_zero_stmt2A] => exact f_zero2
  | |- context [gzclose_stmtAr] => exact f_close
  | |- context [gzsetparams_stmtAr] => exact f_setp
  | |- context [gzread_stmtA] => eapply GzApiInstR.gA_gzread_inst
  | |- context [gzfread_stmtA] => eapply GzApiInstR.gA_gzfread_inst
  | |- context [gzgets_stmtA] => eapply GzApiInstR.gA_gzgets_inst
  | |- context [gzgetc_stmtA] => eapply GzApiInstR.gA_gzgetc_inst
  | |- context [gzgetc__stmtA] => eapply GzApiInstR.gA_gzgetc__inst
  | |- context [gzungetc_stmtA] => eapply GzApiInstR.gA_gzungetc_inst
  | |- context [gzseek_stmtA] => eapply GzApiInstR.gA_gzseek_inst
  | |- context [gzrewind_stmtA] => eapply GzApiInstR.gA_gzrewind_inst
  | |- context [gztell_stmtA] => eapply GzApiInstR.gA_gztell_inst
  | |- context [gzoffset_stmtA] => eapply GzApiInstR.gA_gzoffset_inst
  | |- context [gzeof_stmtA] => eapply GzApiInstR.gA_gzeof_inst
  | |- context [gzdirect_stmtA] => eapply GzApiInstR.gA_gzdirect_inst
  | |- context [gzbuffer_stmtA] => eapply GzApiInstR.gA_gzbuffer_inst
  | |- context [gzerror_stmtA] => eapply GzApiInstR.gA_gzerror_inst
  | |- context [gzclearerr_stmtA] => eapply GzApiInstR.gA_gzclearerr_inst
  | |- context [cr_byteso] =>
      first [ eapply HarnessTabA.tab_cr_puts | eapply HarnessTabA.tab_cr_fwrite ]
  | |- context [cr_close] => eapply HarnessTabA.tab_cr_close
  | |- context [cr_flusho] =>
      first [ eapply HarnessTabA.tab_cr_setp | eapply HarnessTabA.tab_cr_flush | eapply HarnessTabA.tab_cr_putc ]
  | |- _ => cf1
  end).

Theorem cases_fill : forall cs, 0 <= cs < 26 -> CS cs.
Proof.
  eapply GzCasesInstA.gA_cases_inst with (crKP := crKP);
    try (cfr; try cf1).
  all: try cf1.
Qed.

End CasesFill.
