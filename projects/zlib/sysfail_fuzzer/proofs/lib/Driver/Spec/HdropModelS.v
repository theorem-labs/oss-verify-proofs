(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition u8DS (d : DS) : Z * DS := if d_fe d <=? d_pc d then (0, d) else (Prelim.znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).
 
Definition hdrop_slotS (kind : Z) (d : DS) : option N :=
  hscan DslZlib.Lz (N.to_nat (DSL_HANDLES DslZlib.Lz)) 0 (Z.to_N (fst (u8DS d) mod 16)) kind (d_h (snd (u8DS d))).
 
Definition hput_eS (kind : Z) (o : DslZlibS.zobj) (n : Z) : handle DslZlibS.zobj := {| h_kind := kind; h_p := Some o; h_n := n |}.
 
Definition kind_okS (kind : Z) (o : DslZlibS.zobj) : Prop :=
  match o with
  | ZO_raw _ => kind = K_RAW
  | ZO_zbuf _ => kind = K_ZBUF
  | ZO_def _ _ => kind = K_DEF
  | ZO_inf _ _ => kind = K_INF
  | ZO_gz _ => kind = K_GZ
  | ZO_fd _ => kind = K_FD
  end.
