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
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require GzHaltsRowB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts Require GzHaltsTopBOkr.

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

Section RowOkr.
Variable emit : list Z -> M GSt unit.

Theorem gzio_halts_both_row_okr :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs).
Proof.
  eapply (GzHaltsTopBOkr.gzio_halts_both_asm_okr VSN GzHaltsFinB.gz_fuel_fin GzHaltsFinB.gfuel_fin emit
            GzHaltsRowB.vprl_row GzPf80A.pf80_gvsA GzHaltsFinB.fin_herr GzHaltsFinB.fin_psi_lo GzHaltsFinB.fin_psi_hi
            GzHaltsFinB.fin_wra GzHaltsFinB.fin_defla GzHaltsFinB.fin_dresa GzHaltsFinB.fin_inita
            (GzHaltsRowB.row_cases emit)) with (mk_stk := HarnessMkB.MK_STK);
    try first [ exact GzHaltsRowB.hopen_row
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

End RowOkr.

(** The row closed at the trivial emit (the statement does not mention emit), as GzHaltsRowB's [gzio_halts_both]. *)
Theorem gzio_halts_both_okr :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs).
Proof. exact (gzio_halts_both_row_okr (fun _ => mret tt)). Qed.
