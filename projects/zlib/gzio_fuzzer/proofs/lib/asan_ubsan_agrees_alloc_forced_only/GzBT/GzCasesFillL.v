(* SPDX-License-Identifier: MIT *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import A.Shadow B.RT_iface B.RT_rep B.RT_artfacts B.RT_iclifts B.RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.GzContractsB GzB.GzReadContractsB GzB.GzLibContractsB GzB.RtCalleesB GzB.IcptGz GzB.I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBS.GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzAW.GzCreditA GzBW.GzWriteContractsB GzAW.GzPotA GzBW.GzDeflCallsB GzBW.GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzEnvB GzBInst.GzObsB GzBInst.GzZrdB GzBInst.GzZriBL GzBInst.GzFkA GzBInst.GzStackB GzBInst.GzCalleesB GzBInst.GzCalleeTabB GzBInst.GzFqB GzBInst.GzDeflB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBInst.GzDEndB GzBInst.GzDRstB GzBInst.GzDInitB GzBInst.GzCCalleesB GzBInst.GzDeflAM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzDAB.DAB_ParStmt GzDAA.DAA_ParModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.HarnessB GzBH.HarnessProP GzBH.HarnessDefsP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInstP.HarnessLawsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzStkbB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBInstP.HarnessTabB.
(* GzCompPremBL's imports, so that its hypotheses read here as there. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require B.Z_trees_iface B.Z_dresetA B.L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Zlib_iface B.ZA_kit A.ZG_dview A.ZG_drep B.Z_dimgA B.Zg_defl_ifaceA B.Z_fwA B.Z_deflateA B.ZA_env B.Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzDAB.DAB_Zrd GzDAB.DAB_Stmt4 GzDAB.DAB_Q2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Zg_dinit_ifaceGA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzWA Require Import WA_DInit2m.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.ArtIsn GzB.I_rtaGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.RT_xfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.IcptSnB GzB.KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBS.GzLeafB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.ArtIsnSn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzC3B.ISn GzC3B.ISnBr.
(* GzApiInstRL's. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.GzReadCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzIB.IA_Calls GzIB.IA_CallsReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBW.PGzzeroB GzBW.PGzsetparamsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBT.GzCasesInstBL GzBT.GzApiInstRL GzBT.GzCompPremBL GzBT.GzHaltsCloseBL GzBT.GzHaltsCloseA3L GzBT.GzHaltsCloseA4L GzBT.GzHaltsCloseA5L GzAT.GzDeChkA GzBT.GzDeflIoB2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBInst.GzStkiA GzBInst.GzDParamsAM.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CasesFillL.
Context {CE : Ceiling}.
Context {DS : Type}.
(** GzCasesInstBL's variables. *)
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt (gptr + Z).
Variable i_inflate : gptr -> list Z -> Z -> M GSt (gptr * Z * list Z * Z * option (list Z)).   (* [gzat14] GzOps gi_inflate is monadic at the 1.4 model *)
Variable i_reset : gptr -> gptr.
Variable i_end : Ceiling -> gptr -> M GSt Z.
Variable gfuel : nat.
Variable emit : list Z -> M GSt unit.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : gptr -> Z).
(** The runtime's contracts (RCA (projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v) at the halts row, RcaEqW.RCA_eq at the equivalence row). *)
Variable RC : rt_contracts RTA.

(** GzCompPremBL's numbers. *)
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

Local Notation G := (gzst gptr DS gptr).
Local Notation GOPS := (@gzops CE DS gptr strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                          (i_init2 CE) i_inflate i_reset (i_end CE)).
Local Notation GOPSC := GOPS (only parsing).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).
Local Notation HPOT := (@cr_potw gptr DS gptr crC crK crphi).
Local Notation CS cs := (case_stmtA GOPS (hzops emit) gfuel gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
                           IInstance.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr HPOT cs).

(** The model rows (GzCompPremBL's text; GzADrv/D_instGFacts gives them at E0's models). *)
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
Hypothesis GIEND : forall i, gi_end GOPSC i = IInstance.gi_end_of (gfree GOPSC) i.
Hypothesis GIINIT : gi_init2 GOPSC = IInstance.gi_init2_of (gmalloc GOPSC).
Hypothesis ITIN : i_tin = @IInstance.i_tin gptr.
Hypothesis ITOUT : i_tout = @IInstance.i_tout gptr.

(** deflateParams' model (gzsetparams' callee, GzBInst/GzDeflB's [gA_dparams_cspecA]; D_instGFacts' kind) and the
    one path fact that needs the widened DX (GzBInst/GzDParamsDinvAM's [m_dp_dinv], an overlay-asan-h0 file: the
    halts-home and equivalence tops pass it). *)
Hypothesis GPARAMS : forall d ao level strategy, gd_params GOPS d ao level strategy = gd_params_ofA dx sdx d ao level strategy.
Hypothesis DP_DINV : forall x level strategy ao, dinv x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  dinv (fst (DAA_ParModel.deflateParams_core
               (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z.DeflateState.set_strm x
                  (call_strmA (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z.DeflateState.ds_strm x) [] ao)) level strategy)).

(** GzCasesInstBL's premise that stays open: case 11 (slot 2). *)
Hypothesis CASE11 : CS 11.

Hypothesis GIRESET : forall i, gi_reset GOPSC i = i.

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

(** The proved fillers, each tried only on its own premise's shape (an [exact] tried on every goal can spend minutes
    unfolding an unrelated statement). *)
Local Ltac fill_new :=
  match goal with
  | |- context [GzDeflB.dlayI] =>
      first [ exact (GzDeflIoB2.gA_io ds dw dp dh db cstack_of) | exact (GzDeflIoB2.gA_iop ds dw dp dh db cstack_of) ]
  | |- context [DAB_ParStmt.deflateParams_cpsA] => exact (GzCompPremBL.DPARAMS_CPS RC)
  | |- context [DAB_ParStmt.dparams_pathA4] => exact GzDParamsAM.m_dp_patha
  | |- context [cs_next_in] => exact GzDParamsAM.m_dp_strm
  | |- context [FINISH_STATE] => exact GzDParamsAM.m_dp_live
  | |- context [L_libA.LIB_A] => exact gA_lib
  | |- context [XAInflateInit2_] => exact GzStkiA.gA_stki
  | |- forall _ : DS, 0 <= Z.max 0 _ => intro; apply Z.le_max_l
  | |- forall d : DS, _ -> Z.max 0 _ = _ => exact (GzCompPremBL.PHI dx)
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
            | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact gA_zriL_keep
            | exact (gA_zrd_framed gaddr dx ds dw dp dh db dinv) | exact gA_zriL_framed
            | exact (GzHaltsCloseBL.gA_zrd_weak dx ds dw dp dh db dinv)
            | fill_new
            | exact gA_heap_below | exact gA_owned_align | exact gA_owned_align8 | exact gA_rd_frame
            | exact gA_client_keep | exact GzHaltsCloseBL.gA_cl_errno
            | (eapply gA_law_A_keep; exact rta_art_facts) | apply gA_law_A_client
            | (intros; reflexivity) | ar ]).


(** gz_comp's callees at the instance (GzCompPremBL). *)
Lemma f_wra : write_ok_specA GOPS gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of wr_ok.
Proof. eapply GzCompPremBL.cp_wra; try cf0. Qed.

Lemma f_defla : deflate_cspecA GOPS gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstack_of cfk_of crC psi.
Proof. eapply GzCompPremBL.cp_defla with (sdx := sdx); try cf0. Qed.

Lemma f_dresa : dreset_cspecA GOPS gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstack_of cfk_of crC crphi KR.
Proof. eapply GzCompPremBL.cp_dresa with (sdx := sdx); try cf0. Qed.

Lemma f_init : gz_init_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of crphi crPHI0.
Proof.
  eapply GzCompPremBL.cp_inita with (mk := mk) (CRD := CRD) (HCRE := GzCompPremBL.cp_hcre)
    (HLVE := GzCompPremBL.cp_hlve) (HRESI := GzCompPremBL.cp_hresi); try cf0.
Qed.

Lemma f_err : gz_error_stmtA GOPS gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of.
Proof.
  eapply GzCompPremBL.ERRA with (CRD := CRD) (HCRE := GzCompPremBL.cp_hcre) (HLVE := GzCompPremBL.cp_hlve)
    (HRESI := GzCompPremBL.cp_hresi); try cf0.
Qed.

Local Ltac cf1 :=
  lazymatch goal with
  | |- forall _, gi_reset _ _ = _ => exact GIRESET
  | |- _ =>
  ar_or ltac:(first [ exact f_wra | exact f_defla | exact f_dresa | exact f_init | exact f_err
                    | exact (GzCompPremBL.cp_psi_lo dx) | exact (GzCompPremBL.cp_psi_hi dx) | cf0 ])
  end.

(** gz_comp, its second form, gz_zero and its second form (GzHaltsCloseA3L / A4, PGzzeroB). *)
Lemma f_comp : gz_comp_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof. eapply GzHaltsCloseA3L.gA_comp_inst with (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP); try cf1.
  Qed.

Lemma f_comp2 : gz_comp_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Proof. eapply GzHaltsCloseA4L.gA_comp2_inst with (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP) (lv_of := lv_of);
  try cf1.
  Qed.

Lemma f_zero : gz_zero_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof. eapply GzHaltsCloseA4L.gA_zero_inst with (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP); try cf1.
  Qed.

Lemma f_memset : memset_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. eapply GzHaltsCloseA4L.gA_memset_inst; try cf1. Qed.

Lemma f_zero2 : gz_zero_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Proof.
  eapply PGzzeroB.gz_zero_ok2A with (cpc_of := cpcA) (cstack_of := cstack_of) (client := gclientA) (lv_of := lv_of);
    try ar_or ltac:(first [ exact f_comp2 | exact f_memset | cf1 ]).
  (* a row whose credit evar a later goal fixed *)
  all: try ar.
Qed.

(** gzclose (GzHaltsCloseA5L). *)
Lemma f_close : gzclose_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof. eapply GzHaltsCloseA5L.gzclose_inst5 with (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP); try cf1.
  Qed.

(** deflateParams at the instance: GzBInst/GzDeflB's [gA_dparams_cspecA], deflate's model facts from
    GzBInst/GzDeflAM, its CPS proof from GzCompPremBL's [DEFL_CPS]. *)
Lemma f_dparams : dparams_cspecA GOPS gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstack_of cfk_of crC crphi KP.
Proof.
  rewrite DTIN, DTOUT.
  eapply GzDeflB.gA_dparams_cspecA with (sdx := sdx);
    try ar_or ltac:(
      first [ exact GzDeflAM.m_dpath | exact GzDeflAM.m_dzok | exact GzDeflAM.m_dfld | exact GzDeflAM.m_dcore
            | exact GzDeflAM.m_dlsf | exact GzDeflAM.m_dlive | exact GzDeflAM.m_dfin | exact GzDeflAM.m_drc
            | exact GzDeflAM.m_dall | exact GzDeflAM.m_dbuf | exact (GzCompPremBL.DEFL_CPS RC)
            | exact GzCompPremBL.ENV_MI | cf1 ]).
Qed.

(** gzsetparams (PGzsetparamsB; deflateParams from GzBInst/GzDeflB). *)
Lemma f_setp : gzsetparams_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0 crKP.
Proof.
  eapply PGzsetparamsB.gzsetparams_okA with (cpc_of := cpcA) (cstack_of := cstack_of) (cfk_of := cfk_of);
    try ar_or ltac:(first [ exact f_zero | exact f_comp2 | exact f_dparams | cf1 ]).
  all: try ar.
  all: first [ (intros d; unfold dblocksA; cbn [length]; lia)
             | (intros i; unfold IInstance.iblocks; cbn [length]; lia) ].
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
  | |- context [gzread_stmtA] => eapply GzApiInstRL.gA_gzread_inst
  | |- context [gzfread_stmtA] => eapply GzApiInstRL.gA_gzfread_inst
  | |- context [gzgets_stmtA] => eapply GzApiInstRL.gA_gzgets_inst
  | |- context [gzgetc_stmtA] => eapply GzApiInstRL.gA_gzgetc_inst
  | |- context [gzgetc__stmtA] => eapply GzApiInstRL.gA_gzgetc__inst
  | |- context [gzungetc_stmtA] => eapply GzApiInstRL.gA_gzungetc_inst
  | |- context [gzseek_stmtA] => eapply GzApiInstRL.gA_gzseek_inst
  | |- context [gzrewind_stmtA] => eapply GzApiInstRL.gA_gzrewind_inst
  | |- context [gztell_stmtA] => eapply GzApiInstRL.gA_gztell_inst
  | |- context [gzoffset_stmtA] => eapply GzApiInstRL.gA_gzoffset_inst
  | |- context [gzeof_stmtA] => eapply GzApiInstRL.gA_gzeof_inst
  | |- context [gzdirect_stmtA] => eapply GzApiInstRL.gA_gzdirect_inst
  | |- context [gzbuffer_stmtA] => eapply GzApiInstRL.gA_gzbuffer_inst
  | |- context [gzerror_stmtA] => eapply GzApiInstRL.gA_gzerror_inst
  | |- context [gzclearerr_stmtA] => eapply GzApiInstRL.gA_gzclearerr_inst
  | |- context [cr_byteso] =>
      first [ eapply HarnessTabB.tab_cr_puts | eapply HarnessTabB.tab_cr_fwrite ]
  | |- context [cr_close] => eapply HarnessTabB.tab_cr_close
  | |- context [cr_flusho] =>
      first [ eapply HarnessTabB.tab_cr_setp | eapply HarnessTabB.tab_cr_flush | eapply HarnessTabB.tab_cr_putc ]
  | |- _ => cf1
  end).

Theorem cases_fill : forall cs, 0 <= cs < 26 -> CS cs.
Proof.
  eapply GzCasesInstBL.gA_cases_inst with (crKP := crKP);
    try (cfr; try cf1).
  all: try cf1.
Qed.

End CasesFillL.
