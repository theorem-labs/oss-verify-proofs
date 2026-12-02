(* SPDX-License-Identifier: MIT *)
(* GzM/MRowsInst.v at the LIGHT inflate instance
   (PlainE0/GzInst/GzModelsL, PlainE0/GzM/MIsInvInstL). Only Require lines differ from the shared text. *)
(** * GzM.MRowsInst — the gz API's rows at gzio's instance, and HRUN there

    [gm_api_rows]: MApiS's [api_rows] at GzInst/GzModels' functions, with [obound] / [wcost] and the
    handle invariant's deflate fact (GzMW/MWRowsG), from every row of D: the write half (MWRowsG),
    the read half and gzseek (MRead, with MIsInvInstL's inflateInit2 / inflateEnd facts and
    [gm_ob_seek2]), and the lib rows (MLib's gzrewind and gzclose, MOpen's gzopen), at a fuel above
    2^62 + 4 ([GFUEL]); no other premise.
    [gm_hrun]: GzInst/GzHalts' [HRUN] at GzModels' functions, from [gm_api_rows], MHarness.pf80 at the model's
    vsnprintf (in c3) and the cap facts ([gm_ob0], [gm_wc], [gm_cap]). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzD Require Import EmitM1 DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MDriver MSafeFO MApiS MHarness MHarnessInst MLib MOpen MRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MIsInvInstL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzMW Require Import MWCompTop MWApi MWInst MWInstG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzMW Require Import MWRowsG.
Local Open Scope Z_scope.


Section Rows.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.

Local Notation DSINV := (hd_dsinv mi_dsinv mi_dlive mi_dbud).
Local Notation OBOUND := (MWCompTop.obound mi_dbud 23 105).
Local Notation WCOST := (MWCompTop.wcost 5 23 105).   (* zlib 1.4: wcost takes HB0 (the Z_FINISH reserve) *)

Local Ltac inst_hyp :=
  first [ exact GFUEL | exact gm_ob_seek2 | exact i_init2_k_rs | exact i_end_k_rs | exact i_reset_blk_inst
        | exact i_reset_inv_inst | eapply gm_ob_laws; exact GFUEL ].

Theorem gm_api_rows : api_rows gm_dblocks gm_iblocks DSINV OBOUND WCOST gm_strerror vsnprintf gm_d_init2 gm_d_deflate
  gm_d_reset gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof.
  constructor.
  - (* gzputc *) eapply gm_gzputc; exact GFUEL.
  - (* gzputs *) eapply gm_gzputs; exact GFUEL.
  - (* gzfwrite *) eapply gm_gzfwrite; exact GFUEL.
  - (* gzread *) eapply gzread_row; inst_hyp.
  - (* gzfread *) eapply gzfread_row; inst_hyp.
  - (* gzgetc *) eapply gzgetc_m; inst_hyp.
  - (* gzungetc *) eapply gzungetc_m; inst_hyp.
  - (* gzgets *) eapply gzgets_row; inst_hyp.
  - (* gzseek *) eapply gzseek_m with (gfuel := gfuel); inst_hyp.
  - (* gzsetparams *) eapply gm_gzsetparams; exact GFUEL.
  - (* gzflush *) eapply gm_gzflush; exact GFUEL.
  - (* gzprintf *) eapply gm_gzprintf; exact GFUEL.
  - (* gzoffset *) first [eapply gzoffset_m with (gfuel := gfuel) | eapply gzoffset_m]; inst_hyp.
  - (* gzrewind *) eapply gzrewind_m; inst_hyp.
  - (* gzdirect *) eapply gzdirect_m; inst_hyp.
  - (* gzbuffer *) first [eapply gzbuffer_m with (gfuel := gfuel) | eapply gzbuffer_m]; inst_hyp.
  - (* gzclearerr *) first [eapply gzclearerr_m with (gfuel := gfuel) | eapply gzclearerr_m]; inst_hyp.
  - (* gzopen *) apply gzopen_m.
  - (* gzclose *)
    apply gzclose_m;
      [first [eapply gzclose_r_m with (gfuel := gfuel) | eapply gzclose_r_m]; inst_hyp| eapply gm_gzclose_w; exact GFUEL].
Qed.

(** GzHalts' HRUN at GzModels' functions, at this ceiling. *)
Theorem gm_hrun : pf80 vsnprintf ->
  forall X cfg payload FS, gzio_name_ok FS /\ gzio_name_canon FS -> Forall (fun b => 0 <= b < 256) payload ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s)
    (run_g (ggops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2 gm_i_inflate
              gm_i_reset gm_i_end) ghops gfuel cfg payload)
    (fun _ => lownA own_w X).
Proof.
  intros PF.
  exact (gz_hrun_inst gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2
           gm_i_inflate gm_i_reset gm_i_end gfuel gm_dblocks gm_iblocks DSINV OBOUND WCOST 138 (105 * KMAX + 114) CE__
           gm_api_rows PF gm_ob0 gm_wc ltac:(unfold KMAX; lia) gm_cap).
Qed.

End Rows.
