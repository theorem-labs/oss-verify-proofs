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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts I_iodefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require RT_iclifts D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require IcptSnB ArtIsn ArtIsnSn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzDeflCallsB GzWriteContractsB GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require PGz_openB1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDA Require Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3A Require PiecesA GzPf80A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB GzCalleeTabB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzDeflB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzStkbB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessDefsP HarnessPreP HarnessEpiP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3B Require ISnBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require D_instGFacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require GzApiInstR1 GzHaltsCloseB GzDeflIoB2 GzCompPremB GzHaltsTopB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Module GM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst.GzModels.

(** The gz layer's loop fuel at the top, and GFUEL at it. *)
Definition gz_fuel_fin : nat := Z.to_nat (2 ^ 62 + 4).

Lemma gfuel_fin : 2 ^ 62 + 4 <= Z.of_nat gz_fuel_fin.
Proof. unfold gz_fuel_fin. rewrite Z2Nat.id by lia. lia. Qed.

Lemma snp3_inst : IcptSnB.snprintf3_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA.
Proof.
  eapply ISnBr.snprintf3_okA;
    try first [ exact rta_art_facts | exact RT_iclifts.rta_shw | exact ArtIsn.rta_live_shadow
              | exact ArtIsnSn.rta_sn_consts | exact gA_env_laws | exact gA_owned_nodup | exact gA_owned_align8
              | reflexivity | (cbv; congruence) | (cbn; lia) | (vm_compute; lia) ];
    match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.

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
Local Notation psi := (GzDeflB.psiA dx crphi).
Local Notation GOPS CE := (@gzops CE DS (IRealS.istate gptr) GM.gm_strerror VSN (@GM.gm_d_init2 CE) GM.gm_d_deflate GM.gm_d_reset
                             GM.gm_d_params (@GM.gm_d_end CE) (@GM.gm_i_init2 CE) (@GM.gm_i_inflate (ceiling_of_sp 0)) GM.gm_i_reset
                             (@GM.gm_i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstackA xsA).
Local Notation dtin := GM.gm_d_tin.
Local Notation dtout := GM.gm_d_tout.
Local Notation itin := IRealS.i_tin.
Local Notation itout := IRealS.i_tout.

(** ** gz_comp's seven rows at the models (GzBT/GzCompPremB's section, filled) *)
Local Ltac fill :=
  first [ exact GzApiInstR1.RcaR.RCA | exact snp3_inst
        | exact GzCompPremB.cp_hcre | exact GzCompPremB.cp_hlve | exact GzCompPremB.cp_hresi
        | exact D_instGFacts.gm_dx_sdx | exact D_instGFacts.gm_ptr_sdx | exact D_instGFacts.gm_mk
        | exact D_instGFacts.gm_dtin | exact D_instGFacts.gm_dtout
        | apply GzHaltsCloseB.gA_zrd_weak
        | exact (GzDeflIoB2.gA_io _ _ _ _ _ _)
        | (intros; cbv beta; apply Z.max_lub; [lia | apply D_instGFacts.gm_phi_init])
        | (intros; reflexivity)
        | (vm_compute; first [ lia | discriminate | (intro; discriminate) | constructor ]) ].

Local Ltac fill_all := try fill; match goal with |- ?g => fail 0 "UNFILLED:" g end.

Lemma fin_herr : forall CE, gz_error_stmtA (GOPS CE) gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA
  fk_pcr cr_pcr lv_pd.
Proof. intros CE. eapply GzCompPremB.ERRA; fill_all. Qed.

Lemma fin_psi_lo : forall d n f, 1 * crphi d <= psi d n f.
Proof. intros d n f. eapply GzCompPremB.cp_psi_lo. Qed.

Lemma fin_psi_hi : forall d n f, psi d n f <= 1 * crphi d + 3.
Proof. intros d n f. eapply GzCompPremB.cp_psi_hi. Qed.

Lemma fin_wra : forall CE, write_ok_specA (GOPS CE) gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA
  wr_ok.
Proof. intros CE. eapply GzCompPremB.cp_wra; fill_all. Qed.

Lemma fin_defla : forall CE, deflate_cspecA (GOPS CE) gaddr ZRD dtin dtout DBL genvA gframeA clA_live clA_frames RTA
  gnstepA cpcA cstackA cfkA 1 psi.
Proof. intros CE. eapply GzCompPremB.cp_defla; fill_all. Qed.

Lemma fin_dresa : forall CE, dreset_cspecA (GOPS CE) gaddr ZRD dtin dtout DBL genvA gframeA clA_live clA_frames RTA
  gnstepA cpcA cstackA cfkA 1 crphi 9.
Proof. intros CE. eapply GzCompPremB.cp_dresa; fill_all. Qed.

Lemma fin_inita : forall CE, gz_init_stmtA (GOPS CE) gpcA STK gaddr ZRD zriA dtin dtout itin itout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crphi 0.
Proof.
  intros CE. eapply GzCompPremB.cp_inita.
  (* HRESI first: it fixes CRD, which CRD_GE (an earlier goal) reads (as A) *)
  all: try exact GzCompPremB.cp_hresi.
  all: fill_all.
Qed.

Section Fin.
Variable emit : list Z -> M GSt unit.

(** ** Named hypotheses *)
Hypothesis VPRL : vprintf_line_icontract RTA OUT_repA ERR_repA IO_FPA.
(** [GzBT/GzCasesInstB (with its own open cases and API statements) at the models] *)
Hypothesis CASES : forall CE cs, 0 <= cs < 26 ->
  case_stmtA (GOPS CE) (hzops emit) gz_fuel_fin gaddr ZRD zriA dtin dtout itin itout DBL IRealS.iblocks genvA gframeA
    gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr (GzPotA.cr_potw 1 12 crphi) cs.

Definition gzio_halts_both_fin :=
  GzHaltsTopB.gzio_halts_both_asm VSN gz_fuel_fin gfuel_fin emit VPRL GzPf80A.pf80_gvsA fin_herr fin_psi_lo
    fin_psi_hi fin_wra fin_defla fin_dresa fin_inita CASES.

End Fin.
