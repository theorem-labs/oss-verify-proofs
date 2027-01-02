(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.    
Import ListNotations.
Open Scope Z_scope.

#[local] Notation SM := ZIface.SM.
#[local] Notation sret := ZIface.sret.
#[local] Notation sbind := ZIface.sbind.
#[local] Notation gzhooks := ZHooksS.gzhooks.



Definition msg_fread_ovf : list Z :=    
  [114; 101; 113; 117; 101; 115; 116; 32; 100; 111; 101; 115; 32; 110; 111; 116; 32; 102; 105; 116; 32; 105; 110; 32;
   97; 32; 115; 105; 122; 101; 95; 116].
Definition msg_ungetc_room : list Z :=    
  [111; 117; 116; 32; 111; 102; 32; 114; 111; 111; 109; 32; 116; 111; 32; 112; 117; 115; 104; 32; 99; 104; 97; 114;
   97; 99; 116; 101; 114; 115].

 
 
Definition gz_out_at (g : gzst) (i : Z) : Z :=
  match gz_out g with Some (_, o) => nth (Z.to_nat i) o 0 | None => 0 end.
 
Definition gz_map_out (f : list Z -> list Z) (g : gzst) : gzst :=
  gz_set_out (match gz_out g with Some (b, o) => Some (b, f o) | None => None end) g.
 
Definition gz_put_out (i c : Z) (g : gzst) : gzst :=
  gz_map_out (fun o => firstn (Z.to_nat i) o ++ [c mod 256] ++ skipn (S (Z.to_nat i)) o) g.

 
Definition gz_take1 (g : gzst) : gzst := gz_set_x (gz_have g - 1) (gz_next g + 1) (SysState.s64 (gz_pos g + 1)) g.

 
Definition gz_push_empty (c : Z) (g : gzst) : gzst :=
  let i := 2 * gz_size g - 1 in
  gz_set_past 0 (gz_set_x 1 i (SysState.s64 (gz_pos g - 1)) (gz_put_out i c g)).


Definition gz_slide (g : gzst) : gzst :=
  let n := gz_have g in
  let w := 2 * gz_size g in
  gz_set_x n (w - n) (gz_pos g) (gz_map_out (fun o => firstn (Z.to_nat (w - n)) o ++ firstn (Z.to_nat n) o) g).
 
Definition gz_push (c : Z) (g : gzst) : gzst :=
  let i := gz_next g - 1 in
  gz_set_past 0 (gz_set_x (gz_have g + 1) i (SysState.s64 (gz_pos g - 1)) (gz_put_out i c g)).

Section RdOps.
   
  Variable strerror_m : Z -> list Z.
  Variable gz_error_h : forall {G : Type}, gzhooks G -> gzst -> Z -> option (list Z) -> SM G gzst.
  Variable gz_look_m : forall {G : Type}, gzhooks G -> gzst -> SM G (Z * gzst).
  Variable gz_decomp_m : forall {G : Type}, gzhooks G -> gzst -> gz_target -> Z -> SM G (Z * list Z * gzst).
  Context {G : Type} (hk : gzhooks G).

  #[local] Abbreviation rd := (gz_read_m strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk).
  #[local] Abbreviation skp := (gz_skip_m strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk).

   
  Definition gz_again_clear (g : gzst) : SM G gzst :=
    if negb (gz_again g =? 0) then gz_error_h hk g Z_OK None else sret g.

   
  Definition gzgetc_m (fuel sfuel ffuel : nat) (g : gzst) : SM G (Z * gzst) :=
    if negb (gz_mode g =? GZ_READ) then sret (-1, g)
    else if gz_serious g && (gz_again g =? 0) && (gz_have g =? 0) then sret (-1, g)
    else
      sbind (gz_again_clear g) (fun g1 =>
        if negb (gz_have g1 =? 0) then sret (gz_out_at g1 (gz_next g1), gz_take1 g1)
        else
          sbind (rd fuel sfuel ffuel 1 g1) (fun r =>
            match fst r with
            | b :: _ => sret (b, snd r)
            | [] => sret (-1, snd r)
            end)).

  

  Definition gzgetc_macro_m (fuel sfuel ffuel : nat) (g : gzst) : SM G (Z * gzst) :=
    if negb (gz_have g =? 0) then sret (gz_out_at g (gz_next g), gz_take1 g)
    else gzgetc_m fuel sfuel ffuel g.

  

  Definition gzfread_m (fuel sfuel ffuel : nat) (size nitems : Z) (g : gzst) : SM G (Z * list Z * gzst) :=
    if negb (gz_mode g =? GZ_READ) then sret (0, [], g)
    else if gz_serious g && (gz_again g =? 0) && (gz_have g =? 0) then sret (0, [], g)
    else
      sbind (gz_again_clear g) (fun g1 =>
        if negb (size =? 0) && (2 ^ 64 <=? size * nitems) then
          if gz_serious g1 then sret (0, [], g1)
          else sbind (gz_error_h hk g1 Z_STREAM_ERROR (Some msg_fread_ovf)) (fun g2 => sret (0, [], g2))
        else if size * nitems =? 0 then sret (0, [], g1)
        else
          sbind (rd fuel sfuel ffuel (size * nitems) g1) (fun r =>
            sret (Z.of_nat (length (fst r)) / size, fst r, snd r))).

  

  Definition gzungetc_m (sfuel ffuel : nat) (c : Z) (g : gzst) : SM G (Z * gzst) :=
    if negb (gz_mode g =? GZ_READ) then sret (-1, g)
    else
      sbind (if (gz_how g =? LOOK) && (gz_have g =? 0) then sbind (gz_look_m hk g) (fun r => sret (snd r))
             else sret g) (fun g1 =>
      if gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0) then sret (-1, g1)
      else
        sbind (gz_again_clear g1) (fun g2 =>
        sbind (if negb (gz_skip g2 =? 0) then skp sfuel ffuel g2 else sret (0, g2)) (fun r =>
          let g3 := snd r in
          if fst r =? -1 then sret (-1, g3)
          else if c <? 0 then sret (-1, g3)
          else if gz_have g3 =? 0 then sret (c, gz_push_empty c g3)
          else if gz_have g3 =? 2 * gz_size g3 then
            if gz_serious g3 then sret (-1, g3)
            else sbind (gz_error_h hk g3 Z_DATA_ERROR (Some msg_ungetc_room)) (fun g4 => sret (-1, g4))
          else sret (c, gz_push c (if gz_next g3 =? 0 then gz_slide g3 else g3))))).
End RdOps.
