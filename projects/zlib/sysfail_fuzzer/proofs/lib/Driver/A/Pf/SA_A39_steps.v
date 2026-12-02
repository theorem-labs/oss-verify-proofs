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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A39_row.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section Steps39.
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

   
  Definition rd39_mRD (len : Z) (g : GzStateS.gzst) : ZMD (Z * list Z * GzStateS.gzst) :=
    lift (fun hk => GzReadM.gzread_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                      (@GzReadFuel.rd_decomp strerr fuelS) hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g).
   
  Definition rd39_mNT (len r : Z) (g' : GzStateS.gzst) : ZMD unit :=
    note (s"gz_read len=" ++ udecZ len ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (GzqS.gz_errnum g')
          ++ s" eof=" ++ sdecZ (GzqS.gzeof_m g') ++ [10]).
   
  Definition rd39_mRP (bytes : list Z) : ZMD unit := report (s"  data") 0 bytes.
  Definition rd39_mKP (bytes : list Z) : ZMD unit := keep K_RAW bytes.

   
  Definition rd39_gz_tail (slot : N) (n : Z) (len : Z) (keepit : bool) (g : GzStateS.gzst) : ZMD Z :=
    res <- rd39_mRD len g ;;
    let '(r, bytes, g') := res in
    ZArmsGen.hstore slot K_GZ (ZO_gz g') n ;;;
    rd39_mNT len r g' ;;;
    (if 0 <? r then rd39_mRP bytes ;;; (if keepit then rd39_mKP bytes else ret tt)
     else ret tt) ;;;
    ret (if r <? 0 then DSL_LIBERR else DSL_OK).

  Lemma rd39_tail_gz : forall slot e b k g, h_p e = Some (ZO_gz g) ->
    rd39_tail RESV (Some (slot, e)) b k = rd39_gz_tail slot (h_n e) (Z.of_N b) k g.
  Proof. intros slot e b k g H. unfold rd39_tail. rewrite H. reflexivity. Qed.
End Steps39.
