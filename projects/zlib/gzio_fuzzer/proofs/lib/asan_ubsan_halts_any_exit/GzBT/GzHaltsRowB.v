(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_both.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarness MUniqH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts RT_iclifts I_iodefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzReadContractsB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require ArtXit I_rtaGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require PGz_openB1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDA Require Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3A Require PiecesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB GzCalleeTabB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzDeflB GzDParamsDinvAM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzStkbB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessDefsP HarnessPreP HarnessEpiP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInstP Require HarnessMkB HarnessMkFO HarnessCloseB HarnessRemoveB GzCloseCB
  GzEpiTailB GzOpenCB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require IcptVpB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require D_instGFacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require GzApiInstR1 GzApiInstR2 GzCase11FillB GzHaltsFinB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require HarnessCase11S.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3A Require GzPf80A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3B Require IVsn IVsnBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require IcptSnB ArtIsn ArtIsnSn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require RT_iclifts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzIB Require IA_CallsReset.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Module GM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst.GzModels.

Local Notation VSN := (PiecesA.gvs_of PiecesA.FPP_gz).
Local Notation DS := (DInstance.dstate gptr).
Local Notation dx := (@DInstance.dd_x gptr).
Local Notation ds := (@DInstance.dd_s gptr).
Local Notation dw := (@DInstance.dd_w gptr).
Local Notation dp := (@DInstance.dd_p gptr).
Local Notation dh := (@DInstance.dd_h gptr).
Local Notation db := (@DInstance.dd_b gptr).
Local Notation dinv := Br_qzd.dinvq.
Local Notation crphi := (fun d : DS => Z.max 0 ((3 * GzDeflB.WcA (dx d) + 16382) / 16383)).
Local Notation GOPS CE := (@gzops CE DS (IRealS.istate gptr) GM.gm_strerror VSN (@GM.gm_d_init2 CE) GM.gm_d_deflate GM.gm_d_reset
                             GM.gm_d_params (@GM.gm_d_end CE) (@GM.gm_i_init2 CE) (@GM.gm_i_inflate (ceiling_of_sp 0))
                             GM.gm_i_reset (@GM.gm_i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstackA xsA).
Local Notation dtin := GM.gm_d_tin.
Local Notation dtout := GM.gm_d_tout.
Local Notation itin := IRealS.i_tin.
Local Notation itout := IRealS.i_tout.

(** The glue's runtime premises (A's [ifact] at B); r6 (f7i): also the glue's table rows (an entry address by
    reflexivity, a stack bound by computation: GzBInstP/GzCloseCB's Hcpcc / Hcstc at cpcA / cstackA; t32v's red). *)
Local Ltac ifact :=
  first [ exact rta_art_facts | exact gA_nstep_obs | exact rta_strlen | exact rta_memcpy | exact RT_iclifts.rta_memset
        | exact (I_rtaGz.rta_strrchr ArtXit.rta_sr_flag) | exact I_rtaGz.rta_with_fs
        | reflexivity | (apply Z.leb_le; vm_compute; reflexivity) ].

(** PFS_A: the harness's five gzprintf texts exist at VSN and are at most 80 bytes (GzC3A/GzPf80A's bounds; A's
    [fin_pfs] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsFinA.v, word for word). *)
Lemma pfs_row : forall CE, HarnessCase11S.pf_someA (GOPS CE).
Proof.
  intros CE. unfold HarnessCase11S.pf_someA.
  (* each text's bound (at most 62) is below SN_TEXT_MAX = 80, by computation *)
  split; [intros v _; destruct (GzPf80A.gvs_d v) as (o & E & L); exists o;
          split; [exact E | eapply Z.le_trans; [exact L | apply Z.leb_le; reflexivity]]|].
  split; [intros b Hb; destruct (GzPf80A.gvs_f b Hb) as (o & E & L); exists o;
          split; [exact E | eapply Z.le_trans; [exact L | apply Z.leb_le; reflexivity]]|].
  split; [intros c _; destruct (GzPf80A.gvs_c c) as (o & E & L); exists o;
          split; [exact E | eapply Z.le_trans; [exact L | apply Z.leb_le; reflexivity]]|].
  split; [intros s Hs _; destruct (GzPf80A.gvs_s s Hs) as (o & E & L); exists o;
          split; [exact E | eapply Z.le_trans; [exact L | apply Z.leb_le; reflexivity]]|].
  intros s Hs _; destruct (GzPf80A.gvs_text s Hs) as (o & E & L); exists o;
    split; [exact E | eapply Z.le_trans; [exact L | apply Z.leb_le; reflexivity]].
Qed.

Definition vsn_stk_row : Z := IVsn.IVSN_DEPTH + 64.

Lemma hvsn_row : forall CE,
  IcptSnB.vsn_callA gaddr genvA gframeA clA_live clA_frames RTA gnstepA (GOPS CE) vsn_stk_row.
Proof.
  intros CE. eapply IVsnBr.vsn_callA_okA;
    first [ exact rta_art_facts | exact RT_iclifts.rta_shw | exact I_rtaGz.rta_shw_g | exact ArtIsn.rta_live_shadow
          | exact ArtIsnSn.rta_sn_consts | exact gA_env_laws | (unfold vsn_stk_row; lia) | (intros; reflexivity) ].
Qed.

Section Row.
Variable emit : list Z -> M GSt unit.
Local Notation CS CE cs := (case_stmtA (GOPS CE) (hzops emit) GzHaltsFinB.gz_fuel_fin gaddr ZRD zriA dtin dtout itin itout
                             DBL IRealS.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr
                             (GzPotA.cr_potw 1 12 crphi) cs).

Lemma vprl_row : vprintf_line_icontract RTA OUT_repA ERR_repA IO_FPA.
Proof. exact IcptVpB.rta_vprintf_line. Qed.
Lemma hopen_row : forall CE, PGz_openB1.open_cspecA (GOPS CE) gaddr genvA gframeA gclientA clA_live clA_frames RTA
  gnstepA cpcA cstackA.
Proof.
  intros CE. eapply GzOpenCB.gA_open_cspecA;
    try first [ ifact | reflexivity | (cbv; reflexivity) ];
    match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.

(** The read side at the models: GzBT/GzApiInstR2, its premises by computation at the
    tables, the model rows by reflexivity / D_instGFacts. *)
Local Ltac r2c CE :=
  first [ exact D_instGFacts.gm_giinit | reflexivity | (intros; reflexivity) | lia
        | (apply Z.leb_le; vm_compute; reflexivity)
        | (split; apply Z.leb_le; vm_compute; reflexivity)
        | (intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity) ].
Lemma GZREAD : forall CE, gzread_stmtA (GOPS CE) GzHaltsFinB.gz_fuel_fin gpcA STK gaddr ZRD zriA dtin dtout itin itout
  DBL IRealS.iblocks genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  intros CE. eapply GzApiInstR2.gA_gzread_inst;
    try r2c CE; match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.
Lemma GZGETS : forall CE, gzgets_stmtA (GOPS CE) GzHaltsFinB.gz_fuel_fin gpcA STK gaddr ZRD zriA dtin dtout itin itout
  DBL IRealS.iblocks genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  intros CE. eapply GzApiInstR2.gA_gzgets_inst;
    try r2c CE; match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.
Lemma GZFREAD : forall CE, gzfread_stmtA (GOPS CE) GzHaltsFinB.gz_fuel_fin gpcA STK gaddr ZRD zriA dtin dtout itin
  itout DBL IRealS.iblocks genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  intros CE. eapply GzApiInstR2.gA_gzfread_inst;
    try r2c CE; match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.
Lemma GZUNGETC : forall CE, gzungetc_stmtA (GOPS CE) GzHaltsFinB.gz_fuel_fin gpcA STK gaddr ZRD zriA dtin dtout itin
  itout DBL IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  intros CE. eapply GzApiInstR2.gA_gzungetc_inst;
    try r2c CE; match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.
Lemma GZGETC : forall CE, gzgetc_stmtA (GOPS CE) GzHaltsFinB.gz_fuel_fin gpcA STK gaddr ZRD zriA dtin dtout itin itout
  DBL IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  intros CE. eapply GzApiInstR2.gA_gzgetc_inst;
    try r2c CE; match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.
Lemma GZGETC_ : forall CE, gzgetc__stmtA (GOPS CE) GzHaltsFinB.gz_fuel_fin gpcA STK gaddr ZRD zriA dtin dtout itin
  itout DBL IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  intros CE. eapply GzApiInstR2.gA_gzgetc__inst;
    try r2c CE; match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.
Lemma GZDIRECT : forall CE, gzdirect_stmtA (GOPS CE) GzHaltsFinB.gz_fuel_fin gpcA STK gaddr ZRD zriA dtin dtout itin
  itout DBL IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  intros CE. eapply GzApiInstR2.gA_gzdirect_inst;
    try r2c CE; match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.

(** A premise of GzCasesFillB's section at the models, dispatched on the goal's head where it has one (A's cfill). *)
Local Ltac cfill :=
  lazymatch goal with
  | |- rt_contracts _ => exact GzApiInstR1.RcaR.RCA
  | |- _ = _ => reflexivity
  | |- _ <= _ => apply Z.leb_le; vm_compute; reflexivity
  | |- close_rd_cspecA _ _ _ _ _ _ _ _ _ _ _ => eapply GzCloseCB.gA_close_rd_cspecA; ifact
  | |- GzWriteCallsB.close_wr_cspecA _ _ _ _ _ _ _ _ _ _ _ => eapply GzCloseCB.gA_close_wr_cspecA; ifact
  | |- _ =>
    first [ eassumption
          | exact D_instGFacts.gm_dx_sdx | exact D_instGFacts.gm_ptr_sdx | exact D_instGFacts.gm_mk
          | exact GzDParamsDinvAM.m_dp_dinv | eapply D_instGFacts.gm_gparams
          | (intros; cbv beta; apply Z.max_lub; [lia | apply D_instGFacts.gm_phi_init])
          | (intros; reflexivity) ]
  end.

Lemma row_cases : forall CE cs, 0 <= cs < 26 -> CS CE cs.
Proof.
  intros CE.
  eapply (@GzCase11FillB.cases_fill_all CE DS) with (RC := GzApiInstR1.RcaR.RCA) (vsn_stk := vsn_stk_row);
    try first [ exact (GZREAD CE) | exact (GZGETS CE) | exact (GZFREAD CE) | exact (GZUNGETC CE) | exact (GZGETC CE)
              | exact (GZGETC_ CE) | exact (GZDIRECT CE) | exact (hvsn_row CE) | exact (pfs_row CE) | cfill ];
    match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.

(** The halts row. *)
Theorem gzio_halts_both_row :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs).
Proof.
  eapply (GzHaltsFinB.gzio_halts_both_fin emit vprl_row row_cases) with (mk_stk := HarnessMkB.MK_STK);
    try first [ exact hopen_row
              | (intros CE; eapply GzCloseCB.gA_close_rd_cspecA; ifact)
              | (intros CE; eapply GzCloseCB.gA_close_wr_cspecA; ifact)
              | (unfold HarnessMkB.MK_STK, RT_STACK; lia)
              | (intros CE; eapply HarnessMkFO.gA_mkstemp_stmtA_fo; ifact)
              | (intros CE; eapply HarnessCloseB.gA_close_stmtA; ifact)
              | (intros CE; eapply HarnessRemoveB.gA_remove_stmtA; ifact)
              | (intros CE; exact (GzEpiTailB.gA_epi_tailA_u_halts (GOPS CE) (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl)
                                     emit)) ];
    match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.

End Row.

(** r5: the halts row closed, [gzio_halts_both_row] at the trivial emit (the statement does not mention emit), as A's
    [gzio_halts_asan] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsFinA.v. *)
Theorem gzio_halts_both :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs).
Proof. exact (gzio_halts_both_row (fun _ => mret tt)). Qed.
