(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.    
Import ListNotations.
Open Scope Z_scope.

#[local] Notation gzhooks := ZHooksS.gzhooks.

Section GzGetsM.
   
  Variable strerror_m : Z -> list Z.
  Variable gz_error_h : forall {G : Type}, gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Variable gz_look_m : forall {G : Type}, gzhooks G -> gzst -> ZIface.SM G (Z * gzst).
  Variable gz_decomp_m :
    forall {G : Type}, gzhooks G -> gzst -> GzReadM.gz_target -> Z -> ZIface.SM G (Z * list Z * gzst).

   
  Definition gz_x_avail (g : gzst) : list Z :=
    match gz_out g with
    | Some (_, oo) => firstn (Z.to_nat (gz_have g)) (skipn (Z.to_nat (gz_next g)) oo)
    | None => []
    end.
  

  Definition gz_x_consume (n : Z) (g : gzst) : gzst := gz_set_x (gz_have g - n) (gz_next g + n) (SysState.s64 (gz_pos g + n)) g.

  Fixpoint eol_index (l : list Z) (i : Z) : option Z :=
    match l with
    | [] => None
    | b :: t => if b =? 10 then Some i else eol_index t (i + 1)
    end.

  Section WithHooks.
    Context {G : Type} (hk : gzhooks G).

    

    Fixpoint gzgets_loop (fuel ffuel : nat) (left : Z) (acc : list Z) (g : gzst) : ZIface.SM G (list Z * gzst) :=
      match fuel with
      | O => ZIface.sret (acc, g)
      | S f =>
          ZIface.sbind
            (if gz_have g =? 0
             then GzReadM.gz_fetch_m strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk ffuel g
             else ZIface.sret (0, g)) (fun '(r, g1) =>
          if (gz_have g =? 0) && (r =? -1) && (gz_have g1 =? 0) then ZIface.sret (acc, g1)        
          else if gz_have g1 =? 0 then ZIface.sret (acc, gz_set_past 1 g1)                         
          else
            let n0 := Z.min (gz_have g1) left in
            let chunk := firstn (Z.to_nat n0) (gz_x_avail g1) in
            let '(n, found) := match eol_index chunk 0 with Some i => (i + 1, true) | None => (n0, false) end in
            let g2 := gz_x_consume n g1 in
            let acc2 := acc ++ firstn (Z.to_nat n) chunk in
            if (left - n =? 0) || found then ZIface.sret (acc2, g2) else gzgets_loop f ffuel (left - n) acc2 g2)
      end.

    

    Definition gzgets_m (sfuel ffuel : nat) (len : Z) (g : gzst) : ZIface.SM G (option (list Z) * gzst) :=
      if len <? 1 then ZIface.sret (None, g)
      else if negb (gz_mode g =? GZ_READ) then ZIface.sret (None, g)
      else if negb (gz_err g =? ZIface.Z_OK) && negb (gz_err g =? ZIface.Z_BUF_ERROR) && (gz_again g =? 0)
              && (gz_have g =? 0)
      then ZIface.sret (None, g)
      else
        ZIface.sbind (if negb (gz_again g =? 0) then gz_error_h hk g ZIface.Z_OK None else ZIface.sret g) (fun g =>
        ZIface.sbind
          (if negb (gz_skip g =? 0)
           then GzReadM.gz_skip_m strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk sfuel ffuel g
           else ZIface.sret (0, g)) (fun '(rs, g) =>
        if rs =? -1 then ZIface.sret (None, g)
        else
          let left := len - 1 in
          ZIface.sbind (if left =? 0 then ZIface.sret ([], g) else gzgets_loop (Z.to_nat left) ffuel left [] g)
            (fun '(bytes, g) =>
             if (length bytes =? 0)%nat && (1 <? len) then ZIface.sret (None, g)
             else ZIface.sret (Some (bytes ++ [0]), g)))).
  End WithHooks.
End GzGetsM.
