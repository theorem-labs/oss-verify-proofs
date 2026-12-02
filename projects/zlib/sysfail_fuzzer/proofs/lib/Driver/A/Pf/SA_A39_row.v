(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS ZHooksS GzErrorS StrError GzqS
     GzReadM GzReadFuel GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section Row39.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
  #[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
  #[local] Abbreviation dmallocA := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD rc RESV).
  #[local] Abbreviation dfreeA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.
  #[local] Abbreviation get_soA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so.
  #[local] Abbreviation set_soA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa.
  #[local] Abbreviation ZMD := (MD PStateA aptrA zt zobj).
  #[local] Abbreviation note := (znote (ptr:=aptrA) get_soA set_soA).
  #[local] Abbreviation report := (zreport (ptr:=aptrA) get_soA set_soA).
  #[local] Abbreviation lift := (ZHooksS.zliftS dmallocA dfreeA ZHooksD.G0).
  #[local] Abbreviation keep := (ZArmsD.keepD dmallocA dfreeA).
  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.

   
  Definition rd39_rowA : ZMD Z := @GzReadArmS.op_gz_read PStateA aptrA dmallocA dfreeA get_soA set_soA.

   
  Definition rd39_tail (w : option (N * handle zobj)) (b : N) (keepit : bool) : ZMD Z :=
    match w with
    | Some (slot, e) =>
        match h_p e with
        | Some (ZO_gz g) =>
            let len := Z.of_N b in
            res <- lift (fun hk => GzReadM.gzread_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                                     (@GzReadFuel.rd_decomp strerr fuelS) hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g) ;;
            let '(r, bytes, g') := res in
            ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e) ;;;
            note (s"gz_read len=" ++ udecZ len ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (GzqS.gz_errnum g')
                  ++ s" eof=" ++ sdecZ (GzqS.gzeof_m g') ++ [10]) ;;;
            (if 0 <? r then report (s"  data") 0 bytes ;;; (if keepit then keep K_RAW bytes else ret tt)
             else ret tt) ;;;
            ret (if r <? 0 then DSL_LIBERR else DSL_OK)
        | _ => ret DSL_SKIP
        end
    | None => ret DSL_SKIP
    end.

  Lemma rd39_row : rd39_rowA = (w <- dsl_hget Lz K_GZ ;; b <- dsl_bounded Lz SC_IO ;; keepit <- dsl_flag ;; rd39_tail w b keepit).
  Proof. reflexivity. Qed.

  Lemma rd39_tail_none : forall b k, rd39_tail None b k = ret DSL_SKIP.
  Proof. intros b k. reflexivity. Qed.

  Lemma rd39_tail_nop : forall slot e b k, h_p e = None -> rd39_tail (Some (slot, e)) b k = ret DSL_SKIP.
  Proof. intros slot e b k H. unfold rd39_tail. rewrite H. reflexivity. Qed.
End Row39.
