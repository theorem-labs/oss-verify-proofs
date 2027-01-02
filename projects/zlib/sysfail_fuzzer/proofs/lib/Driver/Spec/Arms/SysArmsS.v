(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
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

 
Definition fd_open_flags (acc fb : Z) : Z :=
  Z.lor acc
    (Z.lor (if Z.testbit fb 0 then SysState.O_CREAT else 0)
    (Z.lor (if Z.testbit fb 1 then SysState.O_EXCL else 0)
    (Z.lor (if Z.testbit fb 2 then SysState.O_TRUNC else 0)
    (Z.lor (if Z.testbit fb 3 then SysState.O_APPEND else 0)
    (Z.lor (if Z.testbit fb 4 then SysState.O_NONBLOCK else 0)
           (if Z.testbit fb 5 then SysState.O_CLOEXEC else 0)))))).

Section SysArms.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation report := (zreport (ptr:=ptr) get_so set_so).
  #[local] Abbreviation KILLD := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).

   
  Definition op_sys_plan : ZMD Z :=
    k <- dsl_choice 7 ;;
    e <- dsl_take Lz (Z.to_N SysState.PLAN_MAX) ;;
    t <- tget ;;
    tput (zt_set_sys t (SysState.sysm_plan (zt_sys t) (Z.of_N k) e (Z.of_nat (List.length e)) false)) ;;;
    report (s"sys_plan") (Z.of_N k) e ;;;
    ret DSL_OK.

   
  Definition op_file_set : ZMD Z :=
    src <- dsl_choice 4 ;;
    po <- (if (src =? 0)%N then (e <- dsl_take Lz SC_FILE ;; ret (Some e))
           else if (src =? 1)%N then
             (n <- dsl_bounded Lz SC_FILE ;;
              if (n =? 0)%N then ret (Some []) else (bs <- dsl_fill n ;; ret (Some bs)))
           else
             (w <- dsl_hget Lz (if (src =? 2)%N then K_RAW else K_ZBUF) ;;
              ret (match w with
                   | Some (_, e) => match h_p e with Some o => Some (ltakeN (Z.to_N (h_n e)) (zobj_bytes o)) | None => None end
                   | None => None
                   end))) ;;
    match po with
    | None => ret DSL_SKIP
    | Some p =>
        t <- tget ;;
        let '(r, s') := SysState.sysm_file_set (zt_sys t) p (Z.of_nat (List.length p)) false in
        tput (zt_set_sys t s') ;;;
        if negb (r =? 0) then ret DSL_SKIP
        else (note (s"file_set src=" ++ udecN src ++ s" size=" ++ udecZ (Z.of_nat (List.length p))
                    ++ s" h=" ++ hex16 (SysState.sysm_file_digest s') ++ [10]) ;;;
              ret DSL_OK)
    end.

   
  Definition op_file_get : ZMD Z :=
    c <- dsl_choice 2 ;;
    let kind := if (c =? 0)%N then K_RAW else K_ZBUF in
    t <- tget ;;
    let sy := zt_sys t in
    let '(_, bs) := SysState.sysm_file_get sy (Z.of_N FILE_GET_MAX) false in
    note (s"file_get present=" ++ sdecZ (SysState.sysm_file_present sy) ++ s" size=" ++ udecZ (SysState.sysm_file_size sy)
          ++ [10]) ;;;
    report (s"  bytes") 0 bs ;;;
    keep_capD dmalloc dfree kind FILE_GET_MAX bs ;;;
    ret DSL_OK.

   
  Definition op_file_unlink : ZMD Z :=
    t <- tget ;;
    let '(r, s') := SysState.sysm_unlink (zt_sys t) in
    tput (zt_set_sys t s') ;;;
    note (s"file_unlink rc=" ++ sdecZ r ++ s" fds=" ++ sdecZ (SysState.sysm_nfds s') ++ [10]) ;;;
    ret (if r =? 0 then DSL_OK else DSL_SKIP).

   
  Definition op_sys_stat : ZMD Z :=
    t <- tget ;;
    let sy := zt_sys t in
    note (s"sys_stat present=" ++ sdecZ (SysState.sysm_file_present sy) ++ s" size=" ++ udecZ (SysState.sysm_file_size sy)
          ++ s" h=" ++ hex16 (SysState.sysm_file_digest sy) ++ s" fds=" ++ sdecZ (SysState.sysm_nfds sy)
          ++ s" calls=r" ++ udecZ (SysState.sysm_calls sy 0) ++ s"/w" ++ udecZ (SysState.sysm_calls sy 1)
          ++ s"/s" ++ udecZ (SysState.sysm_calls sy 2) ++ s"/o" ++ udecZ (SysState.sysm_calls sy 3)
          ++ s"/c" ++ udecZ (SysState.sysm_calls sy 4) ++ s"/f" ++ udecZ (SysState.sysm_calls sy 5) ++ [10]) ;;;
    ret DSL_OK.

   
  Definition op_fd_open : ZMD Z :=
    acc <- dsl_choice 3 ;;
    b <- dsl_u8 ;;
    let fb := Z.land b 63 in
    let flags := fd_open_flags (Z.of_N acc) fb in
    t <- tget ;;
    let '(r, e', s') := SysState.sysm_open (zt_sys t) 0 flags in
    tput (zt_set_errno (zt_set_sys t s') e') ;;;
    let err := if r <? 0 then e' else 0 in
    note (s"fd_open acc=" ++ udecN acc ++ s" flags=" ++ hex_aux 2 fb [] ++ s" fd=" ++ sdecZ r ++ s" err=" ++ sdecZ err
          ++ [10]) ;;;
    if r <? 0 then ret DSL_LIBERR
    else (_ <- dsl_hput Lz KILLD K_FD (Some (ZO_fd r)) r ;; ret DSL_OK).

   
  Definition op_fd_close : ZMD Z :=
    w <- dsl_hget Lz K_FD ;;
    match w with
    | Some (_, e) =>
        match h_p e with
        | Some o =>
            let fd := h_n e in
            let pfd := match o with ZO_fd x => x | _ => fd end in
            t <- tget ;;
            let '(r, e', s') := SysState.sysm_close (zt_sys t) 0 fd in
            tput (zt_set_errno (zt_set_sys t s') e') ;;;
            let err := if r =? 0 then 0 else e' in
            modify (fun d : dstate ptr zt zobj => sd_h d (forget_fd pfd (d_h d))) ;;;
            note (s"fd_close fd=" ++ sdecZ fd ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ err ++ [10]) ;;;
            ret (if r =? 0 then DSL_OK else DSL_LIBERR)
        | None => ret DSL_SKIP
        end
    | None => ret DSL_SKIP
    end.
End SysArms.
