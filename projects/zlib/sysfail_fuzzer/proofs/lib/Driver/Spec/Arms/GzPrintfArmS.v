(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS ZHooksS GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

 
Definition ASTR_MAX : Z := 40000.

 
Definition sx32 (a : Z) : Z := if 2147483648 <=? a then a - 4294967296 else a.

 
Definition pf_fmt (fmt : N) : list Z :=
  match fmt with
  | 0%N => s"%d" | 1%N => s"%u" | 2%N => s"%x" | 3%N => s"%s" | 4%N => s"%c" | 5%N => s"%ld|%5d|%-5d"
  | 6%N => s"%.*s" | 7%N => s"%s%s" | _ => s"%08x:%o"
  end ++ [0].

Definition pf_args (fmt : N) (a : Z) (str : list Z) (w : Z) : list Printf_model.parg :=
  match fmt with
  | 0%N => [Printf_model.PA_i (sx32 a)]
  | 1%N => [Printf_model.PA_u a]
  | 2%N => [Printf_model.PA_u a]
  | 3%N => [Printf_model.PA_s str]
  | 4%N => [Printf_model.PA_i (Z.land a 255)]
  | 5%N => [Printf_model.PA_li (sx32 a); Printf_model.PA_i (Z.land (Z.shiftr a 8) 255);
            Printf_model.PA_i (Z.land (Z.shiftr a 16) 65535)]
  | 6%N => [Printf_model.PA_i w; Printf_model.PA_s (repeat 65 (Z.to_nat ASTR_MAX))]
  | 7%N => [Printf_model.PA_s str; Printf_model.PA_s str]
  | _ => [Printf_model.PA_u a; Printf_model.PA_u a]
  end.

Section PrintfArm.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation lift := (ZHooksS.zliftS dmalloc dfree ZHooksD.G0).

   
  Definition gz_hstore (slot : N) (kind : Z) (p : zobj) (n : Z) : ZMD unit :=
    modify (fun d : dstate ptr zt zobj => sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some p; h_n := n |})).
  Definition gz_errS (g : GzStateS.gzst) : Z := GzStateS.gz_err g.
  Definition gz_of (w : option (N * handle zobj)) : option (N * Z * GzStateS.gzst) :=
    match w with Some (slot, e) => match h_p e with Some (ZO_gz g) => Some (slot, h_n e, g) | _ => None end
            | None => None end.

   
  Definition op_gz_printf : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    fmt <- dsl_choice 9 ;;
    a <- dsl_u32 ;;
    so <- dsl_cstr dmalloc Lz 255 ;;
    wv <- dsl_u16 ;;
    match gz_of w, so with
    | Some (slot, hn, g), Some cs =>
        let str := GzPutArmsS.cstr_before_nul cs in
        let wc := if ASTR_MAX <? wv then ASTR_MAX else wv in
        res <- lift (fun hk => GzPrintf_m.gzprintf_x hk g (pf_fmt fmt) (pf_args fmt a str wc)) ;;
        let '(r, g') := res in
        gz_hstore slot K_GZ (ZO_gz g') hn ;;;
        note (s"gz_printf fmt=" ++ udecZ (Z.of_N fmt) ++ s" w=" ++ udecZ wc ++ s" rc=" ++ sdecZ r ++ s" err="
              ++ sdecZ (gz_errS g') ++ [10]) ;;;
        ret (if r <=? 0 then DSL_LIBERR else DSL_OK)
    | _, _ => ret DSL_SKIP
    end.
End PrintfArm.
