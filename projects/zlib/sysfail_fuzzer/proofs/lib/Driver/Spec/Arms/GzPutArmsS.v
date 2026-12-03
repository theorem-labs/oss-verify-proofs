(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS ZHooksS GzPut_m.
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

 
Definition GZ_ADDR_ANY : Z := 0.

 
Fixpoint cstr_before_nul (s : list Z) : list Z :=
  match s with
  | [] => []
  | b :: t => if b =? 0 then [] else b :: cstr_before_nul t
  end.

Section PutArms.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation lift := (ZHooksS.zliftS dmalloc dfree ZHooksD.G0).
   
  Variable stageD : N -> Z -> ZMD (list Z).
   
  Variable sc_io_addr : Z.

   
  Definition gz_hstore (slot : N) (kind : Z) (p : zobj) (n : Z) : ZMD unit :=
    modify (fun d : dstate ptr zt zobj => sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some p; h_n := n |})).
  Definition gz_errS (g : GzStateS.gzst) : Z := GzStateS.gz_err g.
  Definition gz_of (w : option (N * handle zobj)) : option (N * Z * GzStateS.gzst) :=
    match w with Some (slot, e) => match h_p e with Some (ZO_gz g) => Some (slot, h_n e, g) | _ => None end
            | None => None end.

  

  Definition op_gz_fwrite : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    bs <- stageD SC_IO K_RAW ;;
    size0 <- dsl_choice 17 ;;
    ov <- dsl_flag ;;
    let n := Z.of_nat (List.length bs) in
    let size := Z.of_N size0 in
    let nitems := if size =? 0 then n else n / size in
    match gz_of w with
    | None => ret DSL_SKIP
    | Some (slot, hn, g) =>
        res <- lift (fun hk => GzPut_m.gzfwrite_m hk g sc_io_addr bs
                                 (if ov then 4294967297 else size) (if ov then 4294967296 else nitems)) ;;
        let '(r, g') := res in
        gz_hstore slot K_GZ (ZO_gz g') hn ;;;
        note (s"gz_fwrite size=" ++ udecZ size ++ s" n=" ++ udecZ nitems ++ s" ov=" ++ sdecZ (if ov then 1 else 0)
              ++ s" rc=" ++ udecZ r ++ s" err=" ++ sdecZ (gz_errS g') ++ [10]) ;;;
        ret (if (r =? 0) && (ov || (negb (size =? 0) && negb (nitems =? 0))) then DSL_LIBERR else DSL_OK)
    end.

   
  Definition op_gz_putc : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    c <- dsl_u16 ;;
    match gz_of w with
    | None => ret DSL_SKIP
    | Some (slot, hn, g) =>
        res <- lift (fun hk => GzPut_m.gzputc_m hk g GZ_ADDR_ANY c) ;;
        let '(r, g') := res in
        gz_hstore slot K_GZ (ZO_gz g') hn ;;;
        note (s"gz_putc c=" ++ sdecZ c ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (gz_errS g') ++ [10]) ;;;
        ret (if r <? 0 then DSL_LIBERR else DSL_OK)
    end.

  

  Definition op_gz_puts : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    so <- dsl_cstr dmalloc Lz 4096 ;;
    match gz_of w, so with
    | Some (slot, hn, g), Some cs =>
        let str := cstr_before_nul cs in
        res <- lift (fun hk => GzPut_m.gzputs_m hk g GZ_ADDR_ANY str) ;;
        let '(r, g') := res in
        gz_hstore slot K_GZ (ZO_gz g') hn ;;;
        note (s"gz_puts n=" ++ udecZ (Z.of_nat (List.length str)) ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (gz_errS g')
              ++ [10]) ;;;
        ret (if r <? 0 then DSL_LIBERR else DSL_OK)
    | _, _ => ret DSL_SKIP
    end.
End PutArms.



Definition gzputs_addr_stmt : Prop :=
  forall (G : Type) (hk : ZHooksS.gzhooks G) (g : GzStateS.gzst) (a a' : Z) (str : list Z),
    GzPut_m.gzputs_m hk g a str = GzPut_m.gzputs_m hk g a' str.
