(* SPDX-License-Identifier: MIT *)
(** * GzHaltsTopBOkr — GzBT/GzHaltsTopB's row with the exit set narrowed to [Exits.ok_or_refused]

    [gzio_halts_both_asm_okr] is GzBT/GzHaltsTopB's [gzio_halts_both_asm] with [AnyExit.codes] replaced by
    [Exits.ok_or_refused]: the same section (variables, hypotheses, notations), the same proof, except that it
    applies [GzHaltsGMBOkr.gzio_halts_both_gm_okr] where the original applies [gzio_halts_both_gm], and it uses
    GzHaltsTopB's own [snp1_inst]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_both.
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB GzCalleeTabB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzDeflB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzStkbB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessDefsP HarnessPreP HarnessEpiP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInstP Require HarnessLawsB HarnessTabB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3B Require ISnBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarness MUniqH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require D_instGFacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require Import GzHaltsB GzHaltsGMB GzHaltsAsmB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module GM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst.GzModels.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require GzHaltsTopB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts Require Import GzHaltsGMBOkr.

Section TopOkr.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Variable emit : list Z -> M GSt unit.
Hypothesis VPRL : vprintf_line_icontract RTA OUT_repA ERR_repA IO_FPA.
Hypothesis PF80 : pf80 vsnprintf.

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
Local Notation GOPS CE := (@gzops CE DS (IRealS.istate gptr) GM.gm_strerror vsnprintf (@GM.gm_d_init2 CE) GM.gm_d_deflate GM.gm_d_reset
                             GM.gm_d_params (@GM.gm_d_end CE) (@GM.gm_i_init2 CE) (@GM.gm_i_inflate (ceiling_of_sp 0)) GM.gm_i_reset
                             (@GM.gm_i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstackA xsA).
Local Notation dtin := GM.gm_d_tin.
Local Notation dtout := GM.gm_d_tout.
Local Notation itin := IRealS.i_tin.
Local Notation itout := IRealS.i_tout.

(** ** Named hypotheses *)
(** The premises of projects/zlib/gzio_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/GzBT/GzCompPremB.v, at the instance's models *)
Hypothesis HERR : forall CE, gz_error_stmtA (GOPS CE) gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA
  fk_pcr cr_pcr lv_pd.
Hypothesis PSI_LO : forall d n f, 1 * crphi d <= psi d n f.
Hypothesis PSI_HI : forall d n f, psi d n f <= 1 * crphi d + 3.
Hypothesis WRA : forall CE, write_ok_specA (GOPS CE) gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA
  wr_ok.
Hypothesis DEFLA : forall CE, deflate_cspecA (GOPS CE) gaddr ZRD dtin dtout DBL genvA gframeA clA_live clA_frames RTA
  gnstepA cpcA cstackA cfkA 1 psi.
Hypothesis DRESA : forall CE, dreset_cspecA (GOPS CE) gaddr ZRD dtin dtout DBL genvA gframeA clA_live clA_frames RTA
  gnstepA cpcA cstackA cfkA 1 crphi 9.
Hypothesis INITA : forall CE, gz_init_stmtA (GOPS CE) gpcA STK gaddr ZRD zriA dtin dtout itin itout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crphi 0.
(** The cases of projects/zlib/gzio_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/GzBT/GzCasesInstB.v, with its own open cases *)
Hypothesis CASES : forall CE cs, 0 <= cs < 26 ->
  case_stmtA (GOPS CE) (hzops emit) gfuel gaddr ZRD zriA dtin dtout itin itout DBL IRealS.iblocks genvA gframeA
    gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr (GzPotA.cr_potw 1 12 crphi) cs.
Hypothesis HCLR : forall CE, close_rd_cspecA (GOPS CE) gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA
  rd_eof.
Hypothesis HCLW : forall CE, close_wr_cspecA (GOPS CE) gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA
  wr_ok.
(* f6v: no HOPENW *)
Hypothesis HOPEN : forall CE, PGz_openB1.open_cspecA (GOPS CE) gaddr genvA gframeA gclientA clA_live clA_frames RTA
  gnstepA cpcA cstackA.
Variable mk_stk : Z.
Hypothesis MKSTK : 0 <= mk_stk <= 0x3f0dc.
Hypothesis MKSTEMP : forall CE, mkstemp_stmtA (GOPS CE) gaddr genvA gframeA gclientA clA_live clA_frames RTA gnstepA
  mk_stk.
Hypothesis CLOSE : forall CE, close_stmtA (GOPS CE) gaddr genvA gframeA clA_live clA_frames RTA gnstepA.
Hypothesis REMOVE : forall CE (O : list (gptr * Z)) (P : Z),
  call_contract_A gaddr genvA gframeA clA_live clA_frames RTA gnstepA HW_REMOVE 32 0 0 0 O
    (remove_path (GOPS CE) (hzops emit) GZIO_NAME)
    ERRNO_IV [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = Z_to_bv 64 P /\ bytes_at bsegs m P (gz_bytes (GZIO_NAME ++ [0]))
                                     /\ exists v, rw_cells bsegs m D_defs.ERRNO_A [C4 v])
    (fun _ _ _ _ => [])
    (fun _ _ m' _ => exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]).
Hypothesis TAIL : forall CE, epi_tailA (GOPS CE) (hzops emit) gaddr genvA gframeA clA_live clA_frames RTA gnstepA
  cl_pushA.

(** The floored credit term's sign. *)
Lemma HPHI_top : forall d : DS, 0 <= crphi d.
Proof. intros d. apply Z.le_max_l. Qed.

Theorem gzio_halts_both_asm_okr :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs).
Proof.
  apply (gzio_halts_both_gm_okr vsnprintf gfuel GFUEL emit VPRL PF80).
  intros CE.
  eapply fuzz_walk_asm with (dx := dx) (ds := ds) (dw := dw) (dp := dp) (dh := dh) (db := db) (d_tin := dtin)
    (d_tout := dtout) (i_tin := itin) (i_tout := itout) (xs := xsA) (MK_STK := mk_stk);
    try first [ exact (D_instGFacts.gm_gend vsnprintf) | exact (D_instGFacts.gm_giend vsnprintf)
              | exact (HERR CE) | exact PSI_LO | exact PSI_HI | exact (WRA CE) | exact (DEFLA CE) | exact (DRESA CE)
              | exact (INITA CE) | exact (CASES CE) | exact gA_stkb_table
              | exact (HCLR CE) | exact (HCLW CE) | exact GzHaltsTopB.snp1_inst | exact (HOPEN CE)
              | exact HarnessLawsB.gA_cl_push_laws | exact (HarnessLawsB.gA_law_fdropA RTA)
              | exact MKSTK | exact (MKSTEMP CE) | exact (CLOSE CE)
              | exact (HarnessTabB.tab_cr_close _) | exact (HarnessTabB.tab_cr_close _ HPHI_top)
              | exact (REMOVE CE) | exact (TAIL CE) ];
    match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.

End TopOkr.
