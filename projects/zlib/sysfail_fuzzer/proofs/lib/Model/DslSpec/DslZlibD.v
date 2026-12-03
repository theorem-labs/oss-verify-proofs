(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Driver.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Export DslRunD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.



Definition DSL_REFUSE : Z := 252.


Definition dslp_win13 (ds : deflate_state) : bool := ds_high_water ds <? ds_strstart ds + ds_lookahead ds.

Section ZlibD.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation dsl_zalloc := (DslPrimD.dsl_zalloc dmalloc).
  #[local] Abbreviation dsl_dup := (DslPrimD.dsl_dup dmalloc).
  #[local] Abbreviation dsl_note := (DslPrimD.dsl_note get_so set_so).
  #[local] Abbreviation dsl_report := (DslPrimD.dsl_report get_so set_so).
  Variable zstepD : N -> ZMD Z.
  Variable zkill_def : zstrm -> deflate_state -> ZMD unit.
  Variable zkill_inf : zstrm -> inflate_state -> ZMD unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.

  

  Definition refuseD {A : Type} : ZMD A :=
    e <- liftP (Driver.exit_model (Driver.io_S get_so set_so) DSL_REFUSE) ;; match e with end.

  

  Definition z_killD (kind : Z) (p : option zobj) (n : Z) : ZMD unit :=
    match p with
    | Some (ZO_def z ds) => zkill_def z ds
    | Some (ZO_inf z st) => zkill_inf z st
    | _ => ret tt
    end.

  

  Definition z_serD (kind : Z) (p : option zobj) (n : Z) : ZMD (option (list Z)) :=
    match p with
    | Some (ZO_raw bs) | Some (ZO_zbuf bs) => ret (Some bs)
    | Some (ZO_def z ds) => if dslp_win13 ds then refuseD else (t <- tget ;; ret (Some (zser_def t n z ds)))
    | Some (ZO_inf z st) => t <- tget ;; ret (Some (zser_inf t n z st))
    | None => ret None
    end.

  

  Definition z_beginD : ZMD unit :=
    a <- dsl_zalloc Lz SC_IN ;;
    b <- dsl_zalloc Lz SC_OUT ;;
    c <- dsl_zalloc Lz SC_DICT ;;
    w <- dsl_zalloc Lz SC_WIN ;;
    tput {| zt_in_ok := a; zt_out_ok := b; zt_dict_ok := c; zt_win_ok := w;
            zt_win := arr_make (Z.of_N SC_WIN) 0; zt_ihdr := 0; zt_next_hid := 1; zt_heads := []; zt_ibufs := [] |}.

   
  Definition z_endD : ZMD unit := tput zt_init.

  

  Definition znote (l : list Z) : ZMD unit := dsl_note Lz l.
  Definition zreport (what : list Z) (rc : Z) (p : list Z) : ZMD unit := dsl_report Lz what rc p.

  Definition op_mutateD : ZMD Z :=
    kf <- dsl_flag ;;
    mode <- dsl_choice 3 ;;
    let kind := if kf then K_ZBUF else K_RAW in
    g <- dsl_hget Lz kind ;;
    match (match g with Some (_, e) => match h_p e with Some o => Some (zobj_bytes o, h_n e) | None => None end
                 | None => None end) with
    | None => ret DSL_SKIP
    | Some (src, sn) =>
        if sn =? 0 then ret DSL_SKIP
        else
          o16 <- dsl_u16 ;; l16 <- dsl_u16 ;; mk <- dsl_choice 255 ;;
          let off := o16 mod sn in
          let len := 1 + l16 mod sn in
          let mask := 1 + Z.of_N mk in
          let newn := if (mode =? 1)%N then (if off =? 0 then 1 else off) else sn in
          c <- dsl_dup Lz (zfirstn newn src) 0 ;;
          match c with
          | None => ret DSL_SKIP
          | Some copy =>
              r <- (if (mode =? 0)%N then
                      ret (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask), 0)
                    else if (mode =? 2)%N then
                      (let len' := if newn - off <? len then newn - off else len in
                       fb <- dsl_fill (Z.to_N len') ;;
                       ret (firstn (Z.to_nat off) copy ++ fb ++ skipn (Z.to_nat (off + len')) copy, len'))
                    else ret (copy, len)) ;;
              let '(copy', lenr) := r in
              znote (s"mutate kind=" ++ (if kf then s"zbuf" else s"raw") ++ s" mode=" ++ udecN mode
                     ++ s" src=" ++ udecZ sn ++ s" off=" ++ udecZ off ++ s" len=" ++ udecZ (if (mode =? 2)%N then lenr else 0)
                     ++ s" mask=" ++ hex2 mask ++ nl) ;;;
              zreport (s"  out") 0 copy' ;;;
              _ <- dsl_hput Lz z_killD kind (Some (obj_of_kind kind copy')) newn ;;
              ret DSL_OK
          end
    end.

   
  Definition z_stepD (op : N) : ZMD Z := if (op =? 27)%N then op_mutateD else zstepD op.

  Definition zlib_targetD : DslTargetD St ptr zt zobj :=
    {| dtD_limits := Lz; dtD_name := s"zlib"; dtD_ops := 28%N; dtD_init := zt_init;
       dtD_begin := z_beginD; dtD_end := z_endD; dtD_step := z_stepD; dtD_kill := z_killD; dtD_serialize := z_serD |}.

   
  Definition runD_zlib (bitmap : Z) (config payload : list Z) : Monad.M St (Z * Z) :=
    target_runD dfree get_so set_so zlib_targetD bitmap config payload.
End ZlibD.

 
Definition runD_zlibP := @runD_zlib PState bptr raw_malloc raw_free ps_so set_so_ps.
Definition zlib_targetDP := @zlib_targetD PState bptr raw_malloc ps_so set_so_ps.
