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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require GzCasesInstB GzApiInstR1 GzCompPremB GzHaltsCloseB GzHaltsCloseB3
  GzHaltsCloseB4 GzHaltsCloseB5 GzDeflIoB2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzStkiA GzDParamsAM.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma snp3_fill : IcptSnB.snprintf3_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA.
Proof.
  eapply ISnBr.snprintf3_okA;
    try first [ exact rta_art_facts | exact RT_iclifts.rta_shw | exact ArtIsn.rta_live_shadow
              | exact ArtIsnSn.rta_sn_consts | exact gA_env_laws | exact gA_owned_nodup | exact gA_owned_align8
              | reflexivity | (cbv; congruence) | (cbn; lia) | (vm_compute; lia) ];
    match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.

Section CasesFill.
Context {CE : Ceiling}.
Context {DS : Type}.
(** GzCasesInstB's variables. *)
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
(** The runtime's contracts (R1's closed RcaR.RCA at the halts row). *)
Variable RC : rt_contracts RTA.

(** GzCompPremB's numbers. *)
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
                          (i_init2 CE) i_inflate i_reset (i_end CE)).
Local Notation GOPSC := GOPS (only parsing).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).
Local Notation HPOT := (@cr_potw gptr DS (IRealS.istate gptr) crC crK crphi).
Local Notation CS cs := (case_stmtA GOPS (hzops emit) gfuel gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
                           IRealS.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr HPOT cs).

(** The model rows (GzCompPremB's text; GzBDrv/D_instGFacts gives them at the models). *)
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

(** Named hypotheses. *)
(* R1 r3 proves errno's two laws itself. *)
(** the read side's seven API statements at the instance. *)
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
Hypothesis CASE11 : CS 11.

(** The callee budgets' signs at cstackA, by computation. *)
Lemma cstk0 : forall cf, 0 <= cstack_of cf.
Proof. intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity. Qed.

(** A stack fact: the caller's budget unfolded one level (GzStackB's frA over leafA and its callees' budgets). *)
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

Local Ltac fill_new :=
  match goal with
  | |- context [GzDeflB.dlayI] =>
      first [ exact (GzDeflIoB2.gA_io ds dw dp dh db cstack_of) | exact (GzDeflIoB2.gA_iop ds dw dp dh db cstack_of) ]
  | |- context [DAB_ParStmt.deflateParams_cpsA] => exact (GzCompPremB.DPARAMS_CPS RC)
  | |- context [DAB_ParStmt.dparams_pathA4] => exact GzDParamsAM.m_dp_patha
  | |- context [cs_next_in] => exact GzDParamsAM.m_dp_strm
  | |- context [FINISH_STATE] => exact GzDParamsAM.m_dp_live
  | |- context [L_libA.LIB_A] => exact gA_lib
  | |- context [XAInflateInit2_] => exact GzStkiA.gA_stki
  | |- forall _ : DS, 0 <= Z.max 0 _ => intro; apply Z.le_max_l
  | |- forall d : DS, _ -> Z.max 0 _ = _ => exact (GzCompPremB.PHI dx)
  end.

Local Ltac ar_or t :=
  lazymatch goal with
  | |- (_ <= _)%nat => ar
  | |- _ <= _ => ar
  | |- _ => t
  end.

Local Ltac cf0 :=
  ar_or ltac:(
      first [ eassumption | exact RC | exact cstk0 | exact GzDeChkA.gA_de_chk | exact snp3_fill
            | exact rta_art_facts | exact gA_nstep_obs | exact gA_env_laws | exact gA_client_laws | exact gA_wr_frame
            | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact gA_zri_keep
            | exact (gA_zrd_framed gaddr dx ds dw dp dh db dinv) | exact gA_zri_framed
            | exact (GzHaltsCloseB.gA_zrd_weak dx ds dw dp dh db dinv)
            | fill_new
            | exact gA_heap_below | exact gA_owned_align | exact gA_owned_align8 | exact gA_rd_frame
            | exact gA_client_keep | exact GzHaltsCloseB.gA_cl_errno
            | exact (gA_law_A_keep RTA) | exact (gA_law_A_client RTA)
            | (intros; reflexivity) | ar ]).

(** gz_comp's callees at the instance (GzCompPremB). *)
Lemma f_wra : write_ok_specA GOPS gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of wr_ok.
Proof. eapply GzCompPremB.cp_wra; try cf0. Qed.

Lemma f_defla : deflate_cspecA GOPS gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstack_of cfk_of crC psi.
Proof. eapply GzCompPremB.cp_defla with (sdx := sdx); try cf0. Qed.

Lemma f_dresa : dreset_cspecA GOPS gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstack_of cfk_of crC crphi KR.
Proof. eapply GzCompPremB.cp_dresa with (sdx := sdx); try cf0. Qed.

Lemma f_init : gz_init_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of crphi crPHI0.
Proof.
  eapply GzCompPremB.cp_inita with (mk := mk) (CRD := CRD) (HCRE := GzCompPremB.cp_hcre)
    (HLVE := GzCompPremB.cp_hlve) (HRESI := GzCompPremB.cp_hresi); try cf0.
Qed.

Lemma f_err : gz_error_stmtA GOPS gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of.
Proof.
  eapply GzCompPremB.ERRA with (CRD := CRD) (HCRE := GzCompPremB.cp_hcre) (HLVE := GzCompPremB.cp_hlve)
    (HRESI := GzCompPremB.cp_hresi); try cf0.
Qed.

Local Ltac cf1 :=
  lazymatch goal with
  | |- forall _, gi_reset _ _ = _ => exact GIRESET
  | |- _ =>
  ar_or ltac:(first [ exact f_wra | exact f_defla | exact f_dresa | exact f_init | exact f_err
                    | exact (GzCompPremB.cp_psi_lo dx) | exact (GzCompPremB.cp_psi_hi dx) | cf0 ])
  end.

(** gz_comp, its second form, gz_zero and its second form (GzHaltsCloseB3 / B4, PGzzeroB). *)
Lemma f_comp : gz_comp_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof. eapply GzHaltsCloseB3.gA_comp_inst with (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP); try cf1.
  Qed.

Lemma f_comp2 : gz_comp_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Proof. eapply GzHaltsCloseB4.gA_comp2_inst with (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP) (lv_of := lv_of);
  try cf1.
  Qed.

Lemma f_zero : gz_zero_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof. eapply GzHaltsCloseB4.gA_zero_inst with (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP); try cf1.
  Qed.

Lemma f_memset : memset_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. eapply GzHaltsCloseB4.gA_memset_inst; try cf1. Qed.

Lemma f_zero2 : gz_zero_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Proof.
  eapply PGzzeroB.gz_zero_ok2A with (cpc_of := cpcA) (cstack_of := cstack_of) (client := gclientA) (lv_of := lv_of);
    try ar_or ltac:(first [ exact f_comp2 | exact f_memset | cf1 ]).
  all: try ar.
Qed.

Hypothesis HCLR : close_rd_cspecA GOPS gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of rd_eof.
Hypothesis HCLW : close_wr_cspecA GOPS gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of wr_ok.
Lemma f_close : gzclose_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof. eapply GzHaltsCloseB5.gzclose_inst5 with (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP) (RC := RC);
  try first [ exact HCLR | exact HCLW | cf1 ].
  Qed.

(** deflateParams at the instance: GzBInst/GzDeflB's [gA_dparams_cspecA], deflate's model facts from
    GzBInst/GzDeflAM, its CPS proof from GzCompPremB's [DEFL_CPS]. *)
Lemma f_dparams : dparams_cspecA GOPS gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstack_of cfk_of crC crphi KP.
Proof.
  rewrite DTIN, DTOUT.
  eapply GzDeflB.gA_dparams_cspecA with (sdx := sdx);
    try ar_or ltac:(
      first [ exact GzDeflAM.m_dpath | exact GzDeflAM.m_dzok | exact GzDeflAM.m_dfld | exact GzDeflAM.m_dcore
            | exact GzDeflAM.m_dlsf | exact GzDeflAM.m_dlive | exact GzDeflAM.m_dfin | exact GzDeflAM.m_drc
            | exact GzDeflAM.m_dall | exact GzDeflAM.m_dbuf | exact (GzCompPremB.DEFL_CPS RC)
            | exact GzCompPremB.ENV_MI | cf1 ]).
Qed.

Lemma f_setp : gzsetparams_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0 crKP.
Proof.
  eapply PGzsetparamsB.gzsetparams_okA with (cpc_of := cpcA) (cstack_of := cstack_of) (cfk_of := cfk_of);
    try ar_or ltac:(first [ exact f_zero | exact f_comp2 | exact f_dparams | cf1 ]).
  all: try ar.
  all: first [ (intros d; unfold dblocksA; cbn [length]; lia)
             | (intros i; unfold IRealS.iblocks; destruct (IRealS.ii_w i); cbn [length]; lia) ].
Qed.

(** R1's          API instances at the instance (its premises: the errno laws, SNP3, the table's signs). *)
Local Ltac r1fill :=
  first [ exact snp3_fill | exact cstk0 | cf1 ].

(** The 26 cases.  Each API statement goes to its own filler by the statement's name (A's rule: an [exact] of
    another API's statement makes the unifier unfold both). *)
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
  | |- context [gzread_stmtA] => exact GZREAD
  | |- context [gzfread_stmtA] => exact GZFREAD
  | |- context [gzgets_stmtA] => exact GZGETS
  | |- context [gzgetc_stmtA] => exact GZGETC
  | |- context [gzgetc__stmtA] => exact GZGETC_
  | |- context [gzungetc_stmtA] => exact GZUNGETC
  | |- context [gzdirect_stmtA] => exact GZDIRECT
  | |- context [gzseek_stmtA] => eapply GzApiInstR1.gA_gzseek_inst; r1fill
  | |- context [gzrewind_stmtA] => eapply GzApiInstR1.gA_gzrewind_inst; r1fill
  | |- context [gztell_stmtA] => eapply GzApiInstR1.gA_gztell_inst; r1fill
  | |- context [gzoffset_stmtA] => eapply GzApiInstR1.gA_gzoffset_inst; r1fill
  | |- context [gzeof_stmtA] => eapply GzApiInstR1.gA_gzeof_inst; r1fill
  | |- context [gzbuffer_stmtA] => eapply GzApiInstR1.gA_gzbuffer_inst; r1fill
  | |- context [gzerror_stmtA] => eapply GzApiInstR1.gA_gzerror_inst; r1fill
  | |- context [gzclearerr_stmtA] => eapply GzApiInstR1.gA_gzclearerr_inst; r1fill
  | |- context [cr_byteso] =>
      first [ eapply HarnessTabB.tab_cr_puts | eapply HarnessTabB.tab_cr_fwrite ]
  | |- context [cr_close] => eapply HarnessTabB.tab_cr_close
  | |- context [cr_flusho] =>
      first [ eapply HarnessTabB.tab_cr_setp | eapply HarnessTabB.tab_cr_flush | eapply HarnessTabB.tab_cr_putc ]
  | |- _ => cf1
  end).

Theorem cases_fill : forall cs, 0 <= cs < 26 -> CS cs.
Proof.
  eapply GzCasesInstB.gA_cases_inst with (crKP := crKP);
    try (cfr; try cf1).
  all: try cf1.
  all: match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.

End CasesFill.
