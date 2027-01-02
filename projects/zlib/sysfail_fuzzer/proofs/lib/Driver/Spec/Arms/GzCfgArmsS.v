(* Machine-generated data computed from the task's compiled program image. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS ZHooksS GzBufferS GzDopenM GzSetparamsM.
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

 
Definition GZ_BUFFER_SIZES : list Z :=
  [0; 1; 7; 8; 9; 15; 16; 17; 100; 255; 256; 1000; 4096; 8191; 8192; 8193; 16384; 32768; 65535; 65536; 2147483648].

Section CfgArms.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation lift := (ZHooksS.zliftS dmalloc dfree ZHooksD.G0).
  #[local] Abbreviation KILLD := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).
   
  Variable strerror_m : Z -> list Z.
  Variable gz_error_h :
    forall {G : Type}, ZHooksS.gzhooks G -> GzStateS.gzst -> Z -> option (list Z) -> ZIface.SM G GzStateS.gzst.

  

  Definition op_gz_dopen : ZMD Z :=
    src <- dsl_choice 4 ;;
    fdo <- (if (src =? 0)%N then
              w <- dsl_hget Lz K_FD ;;
              ret (match w with
                   | Some (_, e) => match h_p e with Some _ => Some (h_n e) | None => None end
                   | None => None
                   end)
            else if (src =? 1)%N then
              c <- dsl_choice 16 ;;
              let fd := Z.of_N c in
              ret (Some (if fd <? SysState.FD_BASE then fd + SysState.FD_BASE + SysState.NFD else fd))
            else if (src =? 2)%N then ret (Some (-1))
            else (c <- dsl_choice (Z.to_N SysState.NFD) ;; ret (Some (SysState.FD_BASE + Z.of_N c)))) ;;
    match fdo with
    | None => ret DSL_SKIP
    | Some fd =>
        mr <- gz_modeD (St:=St) (ptr:=ptr) ;;
        let '(mode, rw) := mr in
        r <- lift (fun hk => GzDopenM.gzdopen_m hk fd mode) ;;
        note (s"gz_dopen src=" ++ udecN src ++ s" fd=" ++ sdecZ fd ++ s" mode=" ++ mode
              ++ s" ok=" ++ sdecZ (match r with Some _ => 1 | None => 0 end) ++ [10]) ;;;
        match r with
        | None => ret DSL_LIBERR
        | Some g => _ <- dsl_hput Lz KILLD K_GZ (Some (ZO_gz g)) (if rw =? 0 then GZ_R else rw) ;; ret DSL_OK
        end
    end.

  

  Definition op_gz_buffer : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    sel <- dsl_choice 21 ;;
    match w with
    | Some (slot, e) =>
        match h_p e with
        | Some (ZO_gz g) =>
            let sz := nthN sel GZ_BUFFER_SIZES 0 in
            let '(r, g') := GzBufferS.gzbuffer_m g sz in
            modify (fun d : dstate ptr zt zobj =>
                      sd_h d (set_nthN slot (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) ;;;
            note (s"gz_buffer size=" ++ udecZ sz ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (GzStateS.gz_err g')
                  ++ [10]) ;;;
            ret (if r =? 0 then DSL_OK else DSL_LIBERR)
        | _ => ret DSL_SKIP
        end
    | None => ret DSL_SKIP
    end.

  

  Definition op_gz_setparams : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    lv <- dsl_choice 14 ;;
    sv <- dsl_choice 9 ;;
    let level := Z.of_N lv - 2 in
    let strategy := Z.of_N sv - 2 in
    match w with
    | Some (slot, e) =>
        match h_p e with
        | Some (ZO_gz g) =>
            res <- lift (fun hk => GzSetparamsM.gzsetparams_m hk (gz_error_h hk) strerror_m g level strategy) ;;
            let '(r, g') := res in
            modify (fun d : dstate ptr zt zobj =>
                      sd_h d (set_nthN slot (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) ;;;
            note (s"gz_setparams lvl=" ++ sdecZ level ++ s" st=" ++ sdecZ strategy ++ s" rc=" ++ sdecZ r
                  ++ s" err=" ++ sdecZ (GzStateS.gz_err g') ++ [10]) ;;;
            ret (if r =? ZIface.Z_OK then DSL_OK else DSL_LIBERR)
        | _ => ret DSL_SKIP
        end
    | None => ret DSL_SKIP
    end.
End CfgArms.
