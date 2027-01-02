(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS ZHooksS GzCloseM.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section GzCloseArm.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation lift := (ZHooksS.zliftS dmalloc dfree ZHooksD.G0).

   
  Definition gzc_call (v : N) (g : GzStateS.gzst) : ZMD Z :=
    if (v =? 0)%N then lift (fun hk => GzCloseM.gzclose_m hk g)
    else if (v =? 1)%N then
      (if GzStateS.gz_mode g =? GzStateS.GZ_READ then lift (fun hk => GzCloseM.gzclose_r_m hk g) else ret (-2))
    else
      (if GzStateS.gz_mode g =? GzStateS.GZ_WRITE then lift (fun hk => GzCloseM.gzclose_w_m hk g) else ret (-2)).

   
  Definition gzc_closes (v : N) (hn : Z) : bool :=
    ((v =? 0)%N || ((v =? 1)%N && (hn =? GZ_R)) || ((v =? 2)%N && (hn =? GZ_W)))%bool.

   
  Definition op_gz_close : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    v <- dsl_choice 3 ;;
    match w with
    | Some (slot, e) =>
        match h_p e with
        | Some (ZO_gz g) =>
            let cl := gzc_closes v (h_n e) in
            r <- gzc_call v g ;;
            (if cl then modify (fun d => sd_h d (DslZlibS.forget_slot slot (d_h d))) else ret tt) ;;;
            t <- tget ;;
            note (s"gz_close v=" ++ udecN v ++ s" rc=" ++ sdecZ r ++ s" closed=" ++ sdecZ (if cl then 1 else 0)
                  ++ s" fds=" ++ sdecZ (SysState.sysm_nfds (zt_sys t)) ++ nl) ;;;
            ret (if r =? 0 then DSL_OK else DSL_LIBERR)
        | _ => ret DSL_SKIP
        end
    | None => ret DSL_SKIP
    end.
End GzCloseArm.
