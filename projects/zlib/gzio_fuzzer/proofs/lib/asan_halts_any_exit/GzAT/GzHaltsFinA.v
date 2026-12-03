(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_asan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import I_iodefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MHarness MUniqH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Shadow RT_iface RT_rep RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzContractsA GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require IcptVpA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import GzDeflCallsA GzWriteContractsA GzWriteCallsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAS Require Import GzCloseContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDA Require Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzC3A Require PiecesA GzPf80A.
(* the models are GzADrv/D_instGFacts' (GzW/DInstance and
   GzInst/GzModels, whose facts the fills below take by [exact]). *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzEnvA GzObsA GzZrdA GzZriA GzFkA GzStackA GzCalleeTabA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require GzDeflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzStkbA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessDefsP HarnessEpiP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzADrv Require Import DrvDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzADrv Require D_instGFacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAT Require GzHaltsA GzHaltsCloseA GzDeflIoA2 GzCompPremA GzCase11Fill
  GzHaltsTopA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require GzDParamsDinvAM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require IcptSnA I_rtaGz ArtIsn ArtIsnSn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzC3A Require IVsn IVsnBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require HarnessCase11S.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Module GM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst.GzModels.

(** The gz layer's loop fuel at the top, and GFUEL at it. *)
Definition gz_fuel_fin : nat := Z.to_nat (2 ^ 62 + 4).

Lemma gfuel_fin : 2 ^ 62 + 4 <= Z.of_nat gz_fuel_fin.
Proof. unfold gz_fuel_fin. rewrite Z2Nat.id by lia. lia. Qed.

(** VPRL at the instance: IcptVpA's contract is DrvDefs' (the same text since port). *)
Lemma vprl_fin : vprintf_line_icontract RTA OUT_repA ERR_repA IO_FPA.
Proof. exact IcptVpA.rta_vprintf_line. Qed.

Local Notation VSN := (PiecesA.gvs_of PiecesA.FPP_gz).
Local Notation DS := (DInstance.dstate gptr).
Local Notation dx := (@DInstance.dd_x gptr).
Local Notation ds := (@DInstance.dd_s gptr).
Local Notation dw := (@DInstance.dd_w gptr).
Local Notation dp := (@DInstance.dd_p gptr).
Local Notation dh := (@DInstance.dd_h gptr).
Local Notation db := (@DInstance.dd_b gptr).
Local Notation dinv := Br_qzd.dinvq.
Local Notation crphi := (fun d : DS => Z.max 0 ((3 * GzDeflA.WcA (dx d) + 16382) / 16383)).
Local Notation psi := (GzDeflA.psiA dx crphi).
Local Notation GOPS CE := (@gzops CE DS (IRealS.istate gptr) GM.gm_strerror VSN (@GM.gm_d_init2 CE) GM.gm_d_deflate GM.gm_d_reset
                             GM.gm_d_params (@GM.gm_d_end CE) (@GM.gm_i_init2 CE) (@GM.gm_i_inflate CE) GM.gm_i_reset
                             (@GM.gm_i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstackA xsA).
Local Notation dtin := GM.gm_d_tin.
Local Notation dtout := GM.gm_d_tout.
Local Notation itin := IRealS.i_tin.
Local Notation itout := IRealS.i_tout.

(** ** gz_comp's seven rows at E0's models (GzAT/GzCompPremA's section, filled) *)
(** Each premise of GzCompPremA's section: the table rows, the runtime's contracts, the model rows (most by
    reflexivity: the ASan files restate the plain model's text), zrdA's weak law, IO, the cost numbers. *)
Local Ltac fill :=
  first [ exact GzHaltsA.RCA
        | exact GzCompPremA.cp_hcre | exact GzCompPremA.cp_hlve | exact GzCompPremA.cp_hresi
        | exact D_instGFacts.gm_dx_sdx | exact D_instGFacts.gm_ptr_sdx | exact D_instGFacts.gm_mk
        | exact D_instGFacts.gm_dtin | exact D_instGFacts.gm_dtout
        | apply GzHaltsCloseA.gA_zrd_weak
        | exact (GzDeflIoA2.gA_io _ _ _ _ _ _)
        | (intros; cbv beta; apply Z.max_lub; [lia | apply D_instGFacts.gm_phi_init])
        | (intros; reflexivity)
        | (vm_compute; first [ lia | discriminate | (intro; discriminate) | constructor ]) ].

Lemma fin_herr : forall CE, gz_error_stmtA (GOPS CE) gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA
  fk_pcr cr_pcr lv_pd.
Proof. intros CE. eapply GzCompPremA.ERRA; fill. Qed.

Lemma fin_psi_lo : forall d n f, 1 * crphi d <= psi d n f.
Proof. intros d n f. eapply GzCompPremA.cp_psi_lo. Qed.

Lemma fin_psi_hi : forall d n f, psi d n f <= 1 * crphi d + 3.
Proof. intros d n f. eapply GzCompPremA.cp_psi_hi. Qed.

Lemma fin_wra : forall CE, write_ok_specA (GOPS CE) gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA
  wr_ok.
Proof. intros CE. eapply GzCompPremA.cp_wra. Qed.

Lemma fin_defla : forall CE, deflate_cspecA (GOPS CE) gaddr ZRD dtin dtout DBL genvA gframeA clA_live clA_frames RTA
  gnstepA cpcA cstackA cfkA 1 psi.
Proof. intros CE. eapply GzCompPremA.cp_defla; fill. Qed.

Lemma fin_dresa : forall CE, dreset_cspecA (GOPS CE) gaddr ZRD dtin dtout DBL genvA gframeA clA_live clA_frames RTA
  gnstepA cpcA cstackA cfkA 1 crphi 9.
Proof. intros CE. eapply GzCompPremA.cp_dresa; fill. Qed.

Lemma fin_inita : forall CE, gz_init_stmtA (GOPS CE) gpcA STK gaddr ZRD zriA dtin dtout itin itout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crphi 0.
Proof.
  intros CE. eapply GzCompPremA.cp_inita.
  (* HRESI first: it fixes CRD := crd_A, which CRD_GE (an earlier goal) reads *)
  all: try exact GzCompPremA.cp_hresi.
  all: fill.
Qed.

(** ** Case 11's two premises at VSN (GzAT/GzCase11Fill's HVSN and PFS_A) *)
(** The vsnprintf interceptor's stack budget, at its floor ([IVSN_DEPTH + 64 <= vsn_stk]). *)
Definition vsn_stk_fin : Z := IVsn.IVSN_DEPTH + 64.

(** HVSN: vsnprintf's interceptor call at the instance, from IVsnBr's section. *)
Lemma fin_hvsn : forall CE,
  IcptSnA.vsn_callA gaddr genvA gframeA clA_live clA_frames RTA gnstepA (GOPS CE) vsn_stk_fin.
Proof.
  intros CE. eapply IVsnBr.vsn_callA_okA;
    first [ exact rta_art_facts | exact I_rtaGz.rta_shw_g | exact ArtIsn.rta_live_shadow
          | exact ArtIsnSn.rta_sn_consts | exact gA_env_laws | (unfold vsn_stk_fin; lia) | (intros; reflexivity) ].
Qed.

(** PFS_A: the harness's five gzprintf texts exist at VSN and are at most 80 bytes (GzC3A/GzPf80A's bounds). *)
Lemma fin_pfs : forall CE, HarnessCase11S.pf_someA (GOPS CE).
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

Section Fin.
Variable emit : list Z -> M GSt unit.

(** ** The 26 cases (GzAT/GzCase11Fill at E0's models) *)
(** A premise of GzCase11Fill's section, dispatched on the goal's head where it has one. *)
Local Ltac cfill :=
  lazymatch goal with
  | |- rt_contracts _ => exact GzHaltsA.RCA
  | |- _ = _ => reflexivity
  | |- IcptSnA.vsn_callA _ _ _ _ _ _ _ _ _ => exact (fin_hvsn _)
  | |- HarnessCase11S.pf_someA _ => exact (fin_pfs _)
  | |- _ <= _ => apply Z.leb_le; vm_compute; reflexivity
  | |- _ =>
    first [ exact D_instGFacts.gm_dx_sdx | exact D_instGFacts.gm_ptr_sdx | exact D_instGFacts.gm_mk
          | exact GzDParamsDinvAM.m_dp_dinv | eapply D_instGFacts.gm_gparams
          | (intros; cbv beta; apply Z.max_lub; [lia | apply D_instGFacts.gm_phi_init])
          | (intros; reflexivity) ]
  end.

Lemma fin_cases : forall CE cs, 0 <= cs < 26 ->
  case_stmtA (GOPS CE) (hzops emit) gz_fuel_fin gaddr ZRD zriA dtin dtout itin itout DBL IRealS.iblocks genvA gframeA
    gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr (GzPotA.cr_potw 1 12 crphi) cs.
Proof. intros CE. eapply GzCase11Fill.cases_fill_all with (vsn_stk := vsn_stk_fin); cfill. Qed.

Theorem gzio_halts_fin :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Tgt_gzio_fuzzer_asan.M.loaded_segments Tgt_gzio_fuzzer_asan.M.init_pc Tgt_gzio_fuzzer_asan.M.phdrs).
Proof.
  exact (GzHaltsTopA.gzio_halts_asm VSN gz_fuel_fin gfuel_fin emit vprl_fin GzPf80A.pf80_gvsA fin_herr fin_psi_lo
           fin_psi_hi fin_wra fin_defla fin_dresa fin_inita fin_cases).
Qed.

End Fin.

(** The halts row closed: [gzio_halts_fin] at the trivial emit (the statement does not mention emit). *)
Theorem gzio_halts_asan :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Tgt_gzio_fuzzer_asan.M.loaded_segments Tgt_gzio_fuzzer_asan.M.init_pc Tgt_gzio_fuzzer_asan.M.phdrs).
Proof. exact (gzio_halts_fin (fun _ => mret tt)). Qed.
