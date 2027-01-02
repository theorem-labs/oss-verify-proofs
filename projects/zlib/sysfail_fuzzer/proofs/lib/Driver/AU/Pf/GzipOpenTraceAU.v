(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Step Cells Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame SAUSpInv ArmStmtSAU LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCallerFrameA ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenUnwindAU.
Import ListNotations.
Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Trace.
Context {rc:runConstT}.
Lemma driver F fb lo mid sv m mx :
  ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.al_top (ac_L F)<=2^47 ->
  DriverCallerFrameA.at_arm F sv m -> dframeA F fb lo mid sv mx ->
  (forall a, ac_sp F<=a<2^47 -> RtCellsHeapA.rd_keep psegsAUS m mx a) ->
  GzOpenSAU.gz_open_unwA (ac_L F) mx (wz (ac_s1 F)) (wz (ac_sp F)).
Proof.
  intros stack upper (parent & tail & K & SPE & slots & run & -> & ctx & priv & unw) frame keep.
  pose proof ctx as (ok & _ & _ & base & alg & limit & _).
  pose proof ok as (s32 & floor & room & cap & top & _). pose proof (@ATOP_lo rc).
  assert (large:448<=SPE) by (pose proof (spctx_tr_stackSAU _ _ _ ctx);unfold TR_STACK_SAU,SAU_TR_FRAME,ARM_STACK_A in *;lia).
  assert (distance:ac_sp F+448<=SPE).
  { destruct (sau_tr_s1_cases SPE large alg) as [[off|off] _];rewrite <-base in off;lia. }
  pose proof (ASpKitFSAU.al_top_speSAU _ _ _ ctx) as spe_top.
  destruct unw as (ra_user & ra_other & _ & stop & _ & row).
  assert (rows:open_trace_rows (ac_L F)).
  { unfold actx_okA,atraces_okA in ok;tauto. }
  pose proof priv as (_ & _ & _ & _ & _ & saved & _).
  set (cs:=[C8 (sv27 run);C8 (sv26 run);C8 (sv25 run);C8 (sv24 run);C8 (sv23 run);C8 (sv22 run);C8 (sv21 run);
            C8 (sv20 run);C8 (sv19 run);C8 (sv18 run);C8 (sv9 run)]).
  change (rw_cells psegsAUS m (SPE-104) (cs++[C8 (sv8 run);C8 (sv1 run)])) in saved.
  apply Startup_kit.rw_cells_app in saved as [_ saved]. change (Z.of_nat (cells_size cs)) with 88 in saved.
  replace (SPE-104+88) with (SPE-16) in saved by ring.
  assert (caller:rw_cells psegsAUS mx (SPE-16) [C8 (sv8 run);C8 (sv1 run)]).
  { eapply RtCellsHeapA.rw_cells_keep;[exact saved|]. intros a bound;apply keep. change (SPE-16<=a<SPE-16+16) in bound;lia. }
  assert (here:rw_cells psegsAUS mx (ac_sp F-16) [C8 (wz SPE);C8 (wz SAU_DRET)]).
  { do 11 (destruct sv as [|? sv];[discriminate tail|]). change (sv=[wz SPE;wz SAU_DRET]) in tail;subst sv.
    unfold dframeA in frame;cbn [map] in frame.
    lazymatch type of frame with rw_cells _ _ _ ?cells =>
      change cells with ((firstn (length cells-2) cells)++[C8 (wz SPE);C8 (wz SAU_DRET)]) in frame end.
    apply Startup_kit.rw_cells_app in frame as [_ frame].
    lazymatch type of frame with rw_cells _ _ (_+?k) _=>change k with 208 in frame end.
    unfold SAU_DS_FRAME in stack;replace (ac_s1 F+208) with (ac_sp F-16) in frame by lia;exact frame. }
  eapply (GzipOpenUnwindAU.pathname (ac_L F) mx (wz (ac_s1 F)) (wz (ac_sp F)) (wz SPE) (sv8 run) (sv1 run));
    first [eassumption|idtac].
  all: rewrite ?unsigned_lit by (unfold SAU_DS_FRAME,ARM_STACK_A,ATOP_MIN in *;lia).
  all: first [exact caller|exact here|unfold SAU_DS_FRAME in stack;Z.div_mod_to_equations;lia].
Qed.
End Trace.
