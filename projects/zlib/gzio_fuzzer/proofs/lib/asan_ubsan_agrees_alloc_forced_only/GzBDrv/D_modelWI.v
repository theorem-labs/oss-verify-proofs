(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzH.GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzM.MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBDrv.D_modelW GzADrv.NoOUD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require MRowsInst MUniqIW MIsInvInstL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzMW.MWApi GzMW.MWCompTop GzMW.MWInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzMW Require MWRowsG MWRowsGUW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Module GM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst.GzModelsL.
Module RI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM.MRowsInst.
Module UI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM.MUniqIW.
Module II := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM.MIsInvInstL.
Module MH := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM.MHandle.
Module WA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW.MWApi.
Module WC := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW.MWCompTop.
Module WI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW.MWInst.
Module WG := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzMW.MWRowsG.
Module WU := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzMW.MWRowsGUW.

(** The instance's node relation lies inside the root one. *)
Lemma gnstepA_nstep_w : forall n mo rsp mo' evs, gnstepA n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs H. exact (GzH.GzioNodesFO.nstep_fo_sub _ _ _ _ _ (gnstepA_fo _ _ _ _ _ H)). Qed.

Section InstW.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Variable out : list Z -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Monad.M GSt unit.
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
