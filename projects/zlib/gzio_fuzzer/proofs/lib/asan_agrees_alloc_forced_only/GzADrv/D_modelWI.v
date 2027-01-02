(* SPDX-License-Identifier: MIT *)
(** * GzADrv.D_modelWI — MODEL_W at gzio's concrete instance

    [model_w_inst]: GzADrv/D_modelW's [model_w_g] at E0's GzInst/GzModels (under PlainE0 in the equivalence stage),
    with [obound] / [wcost] at (23, 105) / (5, 105) and the handle invariant's deflate fact, as
    GzADrv/D_instG instantiates the forced-only DRV.  Its premises are the instance's:
    - the rows: PlainE0/GzM/MRowsInst.gm_api_rows, with MWRowsG's numbers ([gm_ob0], [gm_wc], [gm_cap]: OB = 69,
      WMAX = 105 * KMAX + 45);
    - the warm heap: PlainE0/GzM/MUniqIW.u_iinit_w_inst / ib_len_inst, PlainE0/GzMW/MWRowsGUW.gm_db_len, its write rows [guw_putc] ..
      [guw_printf] and gzclose's [guc_close_w], at [gnstepA] (inside [nstep]: [gnstepA_nstep]);
    - the zlib models' init / end issue no open / unlinkat: GzADrv/NoOUD.
    What is left is MODEL_W's own open premises: [PF80] and [GFUEL] here, then (as binders of [model_w_inst]) the
    reference call and SIM_W at it. Patch 05 removed HNE (E1) and HMK_W (the refused-mkstemp branch now returns 0).
    The rows' predicates (MApiS's [api_rows], MUniqA's [u_iinit_w] / [uw_*], MUniqHW's [uc_close_w]) are shared
    between the root and PlainE0 once Lib/Image is (the stage's Lib/Image unify); the instance's own modules stay
    under PlainE0. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzH.GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzM.MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzAInst.GzObsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzADrv Require Import D_modelW NoOUD.
(* zlib 1.4: MODEL_W at the equivalence stage's instance, E0's LIGHT PlainE0/GzInst/GzModelsL (the
   ROOT GzW/DInstance deflate, IInstance's light init / end, an inflate that never runs), the one E0's row and
   GzEq/PDInst's inflate stub are stated on; since the K1 switch PlainE0/GzInst/GzModels is the FULL instance.  Its
   rows are E0's light editions (PlainE0/GzM/MRowsInst, MUniqIW, MIsInvInstL; PlainE0/GzMW/MWRowsG, MWRowsGUW) over
   the root GzMW model layer, at 1.4's numbers (OB = 138, WMAX = 105 * KMAX + 114, wcost takes HB0 = 23), with the
   light [gm_isinv], inflateReset's block law [i_reset_blk_inst] and inflate's noOUM (NoOUD's [noOUM_gm_i_inflate]). *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzM Require MRowsInst MUniqIW MIsInvInstL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzMW.MWApi GzMW.MWCompTop GzMW.MWInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzMW Require MWRowsG MWRowsGUW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Module GM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst.GzModelsL.
Module RI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzM.MRowsInst.
Module UI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzM.MUniqIW.
Module II := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzM.MIsInvInstL.
Module MH := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM.MHandle.
Module WA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzMW.MWApi.
Module WC := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzMW.MWCompTop.
Module WI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzMW.MWInst.
Module WG := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzMW.MWRowsG.
Module WU := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzMW.MWRowsGUW.

(** The instance's node relation lies inside the root one. *)
Lemma gnstepA_nstep_w : forall n mo rsp mo' evs, gnstepA n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs H. exact (GzH.GzioNodesFO.nstep_fo_sub _ _ _ _ _ (gnstepA_fo _ _ _ _ _ H)). Qed.

Section InstW.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Variable out : list Z -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.M GSt unit.
Hypothesis PF80 : pf80 vsnprintf.

(** MODEL_W at the instance; its binders are the reference call and SIM_W at it (D_modelW's order). *)
Definition model_w_inst :=
  @model_w_g CE__ GM.GDS GM.GIS II.gm_isinv GM.gm_dblocks GM.gm_iblocks
    (WA.hd_dsinv WI.mi_dsinv WI.mi_dlive WI.mi_dbud)
    (WC.obound WI.mi_dbud 23 105) (WC.wcost 5 23 105) GM.gm_strerror vsnprintf GM.gm_d_init2 GM.gm_d_deflate
    GM.gm_d_reset GM.gm_d_params GM.gm_d_end GM.gm_i_init2 GM.gm_i_inflate GM.gm_i_reset GM.gm_i_end gfuel out
    WU.gm_dvalid (RI.gm_api_rows vsnprintf gfuel GFUEL) PF80 138 (105 * KMAX + 114) WG.gm_ob0 WG.gm_wc
    ltac:(unfold KMAX; lia) WG.gm_cap (UI.u_iinit_w_inst gnstepA) WU.gm_db_len UI.ib_len_inst
    (fun is => f_equal (map MH.ablk) (II.i_reset_blk_inst is))
    (WU.guw_putc vsnprintf gfuel GFUEL gnstepA gnstepA_nstep_w)
    (WU.guw_puts vsnprintf gfuel GFUEL gnstepA gnstepA_nstep_w)
    (WU.guw_fwrite vsnprintf gfuel GFUEL gnstepA gnstepA_nstep_w)
    (WU.guw_flush vsnprintf gfuel GFUEL gnstepA gnstepA_nstep_w)
    (WU.guw_setparams vsnprintf gfuel GFUEL gnstepA gnstepA_nstep_w)
    (WU.guw_printf vsnprintf gfuel GFUEL gnstepA gnstepA_nstep_w)
    (WU.guc_close_w vsnprintf gfuel GFUEL gnstepA gnstepA_nstep_w 138 (105 * KMAX + 114)
       (WG.gm_wc 5 ltac:(unfold KMAX; lia)) WG.gm_cap)
    noOUM_gm_d_init2 noOUM_gm_d_end noOUM_gm_i_init2 noOUM_gm_i_end noOUM_gm_i_inflate.

End InstW.
