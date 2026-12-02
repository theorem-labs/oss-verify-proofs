(* SPDX-License-Identifier: MIT *)
(** * GzHaltsTopAOkr — GzAT/GzHaltsTopA's row with the exit set narrowed to [Exits.ok_or_refused]

    [gzio_halts_asm_okr] is GzAT/GzHaltsTopA's [gzio_halts_asm] with [AnyExit.codes] replaced by
    [Exits.ok_or_refused]: the same section (variables, hypotheses, notations), the same proof, except that it
    applies [GzHaltsGMOkr.gzio_halts_asan_gm_okr] where the original applies [gzio_halts_asan_gm]. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import GzDeflCallsA GzWriteContractsA GzWriteCallsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAS Require Import GzCloseContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDA Require Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzEnvA GzObsA GzZrdA GzZriA GzFkA GzStackA GzCalleeTabA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require GzDeflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzStkbA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessDefsP HarnessEpiP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzADrv Require Import DrvDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzADrv Require D_instGFacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAT Require Import GzHaltsA GzHaltsGM GzHaltsAsmA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts Require Import GzHaltsGMOkr.

Module GM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst.GzModels.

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
Local Notation crphi := (fun d : DS => Z.max 0 ((3 * GzDeflA.WcA (dx d) + 16382) / 16383)).
Local Notation psi := (GzDeflA.psiA dx crphi).
Local Notation GOPS CE := (@gzops CE DS (IRealS.istate gptr) GM.gm_strerror vsnprintf (@GM.gm_d_init2 CE) GM.gm_d_deflate GM.gm_d_reset
                             GM.gm_d_params (@GM.gm_d_end CE) (@GM.gm_i_init2 CE) (@GM.gm_i_inflate CE) GM.gm_i_reset
                             (@GM.gm_i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
(** The stack table at the interceptors' budgets of the slot 2 (GzStkbA's xsA). *)
Local Notation STK := (gstkA cstackA xsA).
Local Notation dtin := GM.gm_d_tin.
Local Notation dtout := GM.gm_d_tout.
Local Notation itin := IRealS.i_tin.
Local Notation itout := IRealS.i_tout.

(** ** Named hypotheses *)
(** The premises of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzCompPremA.v, at the instance's models *)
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
(** The cases of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzCasesInstA.v *)
Hypothesis CASES : forall CE cs, 0 <= cs < 26 ->
  case_stmtA (GOPS CE) (hzops emit) gfuel gaddr ZRD zriA dtin dtout itin itout DBL IRealS.iblocks genvA gframeA
    gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr (GzPotA.cr_potw 1 12 crphi) cs.

Theorem gzio_halts_asm_okr :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Tgt_gzio_fuzzer_asan.M.loaded_segments Tgt_gzio_fuzzer_asan.M.init_pc Tgt_gzio_fuzzer_asan.M.phdrs).
Proof.
  apply (gzio_halts_asan_gm_okr vsnprintf gfuel GFUEL emit VPRL PF80).
  intros CE.
  eapply fuzz_walk_asm with (dx := dx) (ds := ds) (dw := dw) (dp := dp) (dh := dh) (db := db) (d_tin := dtin)
    (d_tout := dtout) (i_tin := itin) (i_tout := itout) (xs := xsA);
    first [ exact (D_instGFacts.gm_gend vsnprintf) | exact (D_instGFacts.gm_giend vsnprintf)
          | exact (HERR CE) | exact PSI_LO | exact PSI_HI | exact (WRA CE) | exact (DEFLA CE) | exact (DRESA CE)
          | exact (INITA CE) | exact (CASES CE) | exact GzStkbA.gA_stkb_table ].
Qed.

End TopOkr.
