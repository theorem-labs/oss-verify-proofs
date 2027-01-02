(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS ZHooksS GzOpenM.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section OpenArm.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation lift := (ZHooksS.zliftS dmalloc dfree ZHooksD.G0).
  #[local] Abbreviation KILL := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).

   
  Definition op_gz_open : ZMD Z :=
    pc <- dsl_cstr dmalloc Lz 255 ;;
    match pc with
    | None => ret DSL_SKIP
    | Some l =>
        let path := firstn (DeflateApi2.zstrlen l) l in
        mr <- gz_modeD (St:=St) (ptr:=ptr) ;;
        let '(mode, rw) := mr in
        r <- lift (fun hk => GzOpenM.gzopen_m hk path mode) ;;
        t <- tget ;;
        note (s"gz_open mode=" ++ mode ++ s" plen=" ++ udecZ (Z.of_nat (List.length path))
              ++ s" ok=" ++ sdecZ (match r with Some _ => 1 | None => 0 end)
              ++ s" fds=" ++ sdecZ (SysState.sysm_nfds (zt_sys t)) ++ [10]) ;;;
        match r with
        | None => ret DSL_LIBERR
        | Some g => _ <- dsl_hput Lz KILL K_GZ (Some (ZO_gz g)) (if rw =? 0 then GZ_R else rw) ;; ret DSL_OK
        end
    end.
End OpenArm.
