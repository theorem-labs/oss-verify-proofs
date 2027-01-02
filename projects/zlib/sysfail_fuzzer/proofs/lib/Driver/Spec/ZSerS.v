(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslState.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
Import ListNotations.
Open Scope Z_scope.

 
Definition zsers_i32 (x : Z) : Z := let y := SysState.m32 x in if y <? 2 ^ 31 then y else y - 2 ^ 32.

 
Definition ser_gzS (t : DslZlibS.zt) (n : Z) (g : gzst) : list Z :=
  ser_tag 71 ++ ser_u32 n ++ ser_i64 (gzeof_m g) ++ ser_i64 (gztell_m g) ++ ser_i64 (gz_errnum g) ++ ser_str (gz_msgstr g).



Definition ser_fdS (t : DslZlibS.zt) (n : Z) : list Z :=
  let '(rc, info) := SysState.sysm_fd_info (DslZlibS.zt_sys t) (zsers_i32 n) in
  ser_tag 70 ++ ser_u32 n ++ ser_u8 (if rc =? 0 then 1 else 0)
  ++ (if rc =? 0 then match info with Some (off, fl, cx) => ser_i64 off ++ ser_u32 fl ++ ser_u8 cx | None => [] end else []).
