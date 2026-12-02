(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require BuildModeModel DescriptorModel GzipPathModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A36_note.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).

Section Decode.
  Context {rc:runConstT} (resv:list (Z*Z)).

  Definition fd_tail src fd mode rw (r:option GzStateS.gzst) (d:DS) :=
    bindD (znote psa_so set_so_psa (SU_A36_note.gd36_line src fd mode (match r with Some _=>1 | None=>0 end)))
      (fun _=>GzipPathModel.action resv r rw) d.

  Theorem descriptor src fd (d:DS) q mode final :
    Forall (fun b=>0<=b<256) (d_prog d) -> 0<=q<=d_fe d ->
    build_mode_siteSU.build_mode_funU (d_fe d) (to_bytes (d_prog d)) q=(mode,ZArmsD.gz_rw mode,final) ->
    DescriptorModel.after_fd resv src (Some fd) (sd_pc d q) =
      bindD (GzOpenSA.gzdopen_zA resv fd mode) (fd_tail src fd mode (ZArmsD.gz_rw mode)) (sd_pc d final).
  Proof.
    intros bytes cursor decoded. unfold DescriptorModel.after_fd,bindD at 1.
    rewrite BuildModeModel.run by assumption.
    change (d_fe (sd_pc d q)) with (d_fe d). change (d_prog (sd_pc d q)) with (d_prog d).
    change (d_pc (sd_pc d q)) with q. rewrite decoded.
    apply functional_extensionality;intro st. rewrite mbind_mret. cbn [fst snd].
    replace (sd_pc (sd_pc d q) final) with (sd_pc d final) by (destruct d;reflexivity).
    cbv beta iota zeta delta [bindD]. f_equal. f_equal.
    apply functional_extensionality;intros [r dx]. destruct r;reflexivity.
  Qed.

  Theorem pathname raw (d:DS) q mode final :
    Forall (fun b=>0<=b<256) (d_prog d) -> 0<=q<=d_fe d ->
    build_mode_siteSU.build_mode_funU (d_fe d) (to_bytes (d_prog d)) q=(mode,ZArmsD.gz_rw mode,final) ->
    GzipPathModel.after_path resv (Some raw) (sd_pc d q) =
      bindD (GzOpenSA.gz_open_zA resv (GzipPathModel.path raw) (-1) mode)
        (GzipPathModel.path_tail resv (GzipPathModel.path raw) mode (ZArmsD.gz_rw mode)) (sd_pc d final).
  Proof.
    intros bytes cursor decoded.
    rewrite (GzipPathModel.step resv raw (sd_pc d q) mode (ZArmsD.gz_rw mode) final bytes cursor decoded).
    destruct d;reflexivity.
  Qed.
End Decode.
