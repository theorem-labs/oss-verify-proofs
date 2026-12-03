(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzEAKeep GzEAKeepLoad StrError GzErrorS GzStateS GzReadM GzRdSFuel DriverGzipSlots.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import EaKeepD GzEaGzOpsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD GzEaOpsD ZArmsModelSA.
Open Scope Z_scope.

Section Eof.
  Context {rc : runConstT} (resv : list (Z * Z)) (sc : Z).
  Local Notation dm := (amallocD resv).
  Local Notation F := GzReadM.GZ_RD_FUEL.
  Local Notation strerr := StrError.strerror_m.

  Theorem arm k : (k<59)%N -> KEA (DriverGzipSlots.arm resv sc k).
  Proof.
    intros K. destruct (N.le_gt_cases k 34) as [low|high].
    - exact (DriverGzipSlots.low resv sc eaR k low).
    - destruct k as [|p]; [lia|]. do 6 (try (destruct p as [p|p|]); try (exfalso; lia)).
      all: lazymatch goal with
      | |- KEA (DriverGzipSlots.arm _ _ 35%N) => exact (KEA_op35 dm afreeD psa_so set_so_psa GzEAKeep.gzopen_m_EA)
      | |- KEA (DriverGzipSlots.arm _ _ 36%N) => exact (KEA_op36 dm afreeD psa_so set_so_psa GzEAKeep.gzdopen_m_EA)
      | |- KEA (DriverGzipSlots.arm _ _ 37%N) => exact (KEA_op37 psa_so set_so_psa GzEAKeep.gzbuffer_m_EA_R)
      | |- KEA (DriverGzipSlots.arm _ _ 38%N) => exact (KEA_op38 dm afreeD psa_so set_so_psa strerr (@GzErrorS.gz_error_h) GzEAKeep.gzsetparams_m_eakeep)
      | |- KEA (DriverGzipSlots.arm _ _ 39%N) => exact (KEA_op39 dm afreeD psa_so set_so_psa (fun len g => GzEAKeepLoad.gzread_keepR strerr F F (GzRdSFuel.GZ_RD_SFUEL g) F len g))
      | |- KEA (DriverGzipSlots.arm _ _ 40%N) => exact (KEA_op40 dm afreeD psa_so set_so_psa
           (fun size nitems g => GzEAKeepLoad.gzfread_keepR strerr F F (GzRdSFuel.GZ_RD_SFUEL g) F size nitems g))
      | |- KEA (DriverGzipSlots.arm _ _ 41%N) => exact (KEA_op41 dm afreeD psa_so set_so_psa (fun g => GzEAKeepLoad.gzgetc_keepR strerr F F (GzRdSFuel.GZ_RD_SFUEL g) F g)
           (fun g => GzEAKeepLoad.gzgetc_macro_keepR strerr F F (GzRdSFuel.GZ_RD_SFUEL g) F g))
      | |- KEA (DriverGzipSlots.arm _ _ 42%N) => exact (KEA_op42 dm afreeD psa_so set_so_psa (fun c g => GzEAKeepLoad.gzungetc_keepR strerr F (GzRdSFuel.GZ_RD_SFUEL g) F c g))
      | |- KEA (DriverGzipSlots.arm _ _ 43%N) => exact (KEA_op43 dm afreeD psa_so set_so_psa (fun len g => GzEAKeepLoad.gzgets_keepR strerr F (GzRdSFuel.GZ_RD_SFUEL g) F len g))
      | |- KEA (DriverGzipSlots.arm _ _ 44%N) => exact (KEA_op44 dm afreeD psa_so set_so_psa (@ZArmsD.stageD PStateA aptr) sc
                      (@GzEaOpsD.KHS_stage PStateA aptr) GzEAKeep.gzwrite_m_eakeep)
      | |- KEA (DriverGzipSlots.arm _ _ 45%N) => exact (KEA_op45 dm afreeD psa_so set_so_psa (@ZArmsD.stageD PStateA aptr) sc
                      (@GzEaOpsD.KHS_stage PStateA aptr) GzEAKeep.gzfwrite_m_eakeep)
      | |- KEA (DriverGzipSlots.arm _ _ 46%N) => exact (KEA_op46 dm afreeD psa_so set_so_psa GzEAKeep.gzputc_m_eakeep)
      | |- KEA (DriverGzipSlots.arm _ _ 47%N) => exact (KEA_op47 dm afreeD psa_so set_so_psa GzEAKeep.gzputs_m_eakeep)
      | |- KEA (DriverGzipSlots.arm _ _ 48%N) => exact (KEA_op48 dm afreeD psa_so set_so_psa GzEAKeep.gzprintf_x_eakeep)
      | |- KEA (DriverGzipSlots.arm _ _ 49%N) => exact (KEA_op49 dm afreeD psa_so set_so_psa GzEAKeep.gzflush_m_eakeep)
      | |- KEA (DriverGzipSlots.arm _ _ 50%N) => exact (KEA_op50 dm afreeD psa_so set_so_psa GzEAKeep.gzseek_m_eakeep)
      | |- KEA (DriverGzipSlots.arm _ _ 51%N) => exact (KEA_op51 dm afreeD psa_so set_so_psa GzEAKeep.gzrewind_m_eakeep)
      | |- KEA (DriverGzipSlots.arm _ _ 52%N) => exact (KEA_op52 psa_so set_so_psa)
      | |- KEA (DriverGzipSlots.arm _ _ 53%N) => exact (KEA_op53 dm afreeD psa_so set_so_psa)
      | |- KEA (DriverGzipSlots.arm _ _ 54%N) => exact (KEA_op54 psa_so set_so_psa)
      | |- KEA (DriverGzipSlots.arm _ _ 55%N) => exact (KEA_op55 dm afreeD psa_so set_so_psa GzEAKeep.gzdirect_hm_eakeep)
      | |- KEA (DriverGzipSlots.arm _ _ 56%N) => exact (KEA_op56 dm afreeD psa_so set_so_psa GzEAKeep.gzclearerr_hm_eakeep)
      | |- KEA (DriverGzipSlots.arm _ _ 57%N) => exact (KEA_op57 psa_so set_so_psa)
      | |- KEA (DriverGzipSlots.arm _ _ 58%N) => exact (KEA_op58 dm afreeD psa_so set_so_psa)
      end.
  Qed.
End Eof.
