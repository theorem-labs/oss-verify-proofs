(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS.
Import -(notations) DslZlibS.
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

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslZlibD.
Notation DSL_REFUSE := DslZlibD.DSL_REFUSE (only parsing).
Notation dslp_win13 := DslZlibD.dslp_win13 (only parsing).

 
Definition op_names : list (list Z) :=
  [ s"info"; s"compress"; s"uncompress"; s"def_new"; s"def_params"; s"def_tune"; s"def_setdict"; s"def_getdict";
    s"def_header"; s"def_prime"; s"def_push"; s"def_query"; s"def_copy"; s"def_reset"; s"inf_new"; s"inf_reset";
    s"inf_setdict"; s"inf_getdict"; s"inf_header"; s"inf_prime"; s"inf_push"; s"inf_query"; s"inf_sync"; s"inf_copy";
    s"inf_back"; s"end"; s"checksum"; s"mutate"; s"sys_plan"; s"file_set"; s"file_get"; s"file_unlink"; s"sys_stat";
    s"fd_open"; s"fd_close"; s"gz_open"; s"gz_dopen"; s"gz_buffer"; s"gz_setparams"; s"gz_read"; s"gz_fread";
    s"gz_getc"; s"gz_ungetc"; s"gz_gets"; s"gz_write"; s"gz_fwrite"; s"gz_putc"; s"gz_puts"; s"gz_printf";
    s"gz_flush"; s"gz_seek"; s"gz_rewind"; s"gz_tell"; s"gz_offset"; s"gz_eof"; s"gz_direct"; s"gz_clearerr";
    s"gz_error"; s"gz_close" ].
Definition op_nameS (op : N) : list Z := nth (N.to_nat op) op_names [63].    

Section ZlibS.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation dsl_zalloc := (DslPrimD.dsl_zalloc dmalloc).
  #[local] Abbreviation dsl_dup := (DslPrimD.dsl_dup dmalloc).
  #[local] Abbreviation dsl_note := (DslPrimD.dsl_note get_so set_so).
  #[local] Abbreviation dsl_report := (DslPrimD.dsl_report get_so set_so).
  Variable zstepS : N -> ZMD Z.
  Variable zkill_def : zstrm -> deflate_state -> ZMD unit.
  Variable zkill_inf : zstrm -> inflate_state -> ZMD unit.
  Variable zkill_gz : GzStateS.gzst -> ZMD unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.

   
  Definition refuseD {A : Type} : ZMD A :=
    e <- liftP (Driver.exit_model (Driver.io_S get_so set_so) DSL_REFUSE) ;; match e with end.

  

  Definition z_killS (kind : Z) (p : option zobj) (n : Z) : ZMD unit :=
    match p with
    | Some (ZO_def z ds) => zkill_def z ds
    | Some (ZO_inf z st) => zkill_inf z st
    | Some (ZO_gz g) => zkill_gz g
    | _ => ret tt
    end.

  

  

  #[using="get_so set_so"]
  Definition z_serS (kind : Z) (p : option zobj) (n : Z) : ZMD (option (list Z)) :=
    match p with
    | Some (ZO_raw bs) | Some (ZO_zbuf bs) => ret (Some bs)
    | Some (ZO_def z ds) => t <- tget ;; ret (Some (zser_def t n z ds))    
    | Some (ZO_inf z st) => t <- tget ;; ret (Some (zser_inf t n z st))
    | Some (ZO_gz g) => t <- tget ;; ret (Some (zser_gz t n g))
    | Some (ZO_fd _) => t <- tget ;; ret (Some (zser_fd t n))
    | None => ret None
    end.

   
  Definition z_beginS : ZMD unit :=
    a <- dsl_zalloc Lz SC_IN ;;
    b <- dsl_zalloc Lz SC_OUT ;;
    c <- dsl_zalloc Lz SC_DICT ;;
    w <- dsl_zalloc Lz SC_WIN ;;
    t <- tget ;;
    tput {| zt_in_ok := a; zt_out_ok := b; zt_dict_ok := c; zt_win_ok := w;
            zt_win := arr_make (Z.of_N SC_WIN) 0; zt_ihdr := 0; zt_next_hid := 1; zt_heads := []; zt_ibufs := [];
            zt_sys := SysState.sysm_reset (zt_sys t); zt_errno := zt_errno t |}.

   
  Definition z_endS : ZMD unit := t <- tget ;; tput (zt_end t).

  Definition znote (l : list Z) : ZMD unit := dsl_note Lz l.
  Definition zreport (what : list Z) (rc : Z) (p : list Z) : ZMD unit := dsl_report Lz what rc p.

  

  Definition op_mutateS : ZMD Z :=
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
              _ <- dsl_hput Lz z_killS kind (Some (obj_of_kind kind copy')) newn ;;
              ret DSL_OK
          end
    end.

  

  Definition z_stepS (op : N) : ZMD Z :=
    if (op =? 27)%N then op_mutateS
    else if (28 <=? op)%N then
      (t <- tget ;;
       let sz := SysState.sysm_file_size (zt_sys t) in
       if SysState.FILE_MAX <? sz
       then znote (s"file_cap size=" ++ udecZ sz ++ s": " ++ op_nameS op ++ s" skipped (past the "
                   ++ udecZ SysState.FILE_MAX ++ s" bytes the in-memory file stores)" ++ nl) ;;; ret DSL_SKIP
       else zstepS op)
    else zstepS op.

   
  Definition zlib_targetS_e (e0 : Z) : DslTargetD St ptr zt zobj :=
    {| dtD_limits := Lz; dtD_name := s"zlib-sysfail"; dtD_ops := 59%N; dtD_init := zt_init_e e0;
       dtD_begin := z_beginS; dtD_end := z_endS; dtD_step := z_stepS; dtD_kill := z_killS; dtD_serialize := z_serS |}.
   
  Definition zlib_targetS : DslTargetD St ptr zt zobj := zlib_targetS_e 0.

   
  Definition runD_zlibS_e (e0 bitmap : Z) (config payload : list Z) : Monad.M St (Z * Z) :=
    target_runD dfree get_so set_so (zlib_targetS_e e0) bitmap config payload.
   
  Definition runD_zlibS (bitmap : Z) (config payload : list Z) : Monad.M St (Z * Z) := runD_zlibS_e 0 bitmap config payload.
End ZlibS.

 
Definition runD_zlibSP_e := @runD_zlibS_e PState bptr raw_malloc raw_free ps_so set_so_ps.
Definition runD_zlibSP := @runD_zlibS PState bptr raw_malloc raw_free ps_so set_so_ps.
Definition zlib_targetSP := @zlib_targetS PState bptr raw_malloc ps_so set_so_ps.
