(* Machine-generated data computed from the task's compiled program image. *)
(* Modified by Theorem Labs, 2026-11: relocate the GzPrintf_m image values for the zlib scripted driver library. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzWrite_m SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2.
Import ListNotations.
Open Scope Z_scope.

Definition gzv_inb (g : gzst) : list Z := match gz_in g with Some (_, s) => s | None => [] end.
Definition gzv_set_inb (s : list Z) (g : gzst) : gzst :=
  match gz_in g with Some (b, _) => gz_set_in (Some (b, s)) g | None => g end.

Definition vacate_x {G} (hk : ZHooksS.gzhooks G) (g : gzst) : ZIface.SM G (Z * gzst) :=
  match gz_next_in g with
  | GpAt _ => ZIface.sret (0, g)
  | GpBuf q =>
      if q + gz_avail_in g <=? gz_size g then ZIface.sret (0, g) else
      ZIface.sbind (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] 0) (fun p =>
      let '(_, g1, _) := p in
      if gz_avail_in g1 =? 0 then ZIface.sret (0, gz_set_next_in (GpBuf 0) g1) else
      let bs := gzv_inb g1 in
      let moved := firstn (Z.to_nat (gz_avail_in g1)) (skipn (Z.to_nat (match gz_next_in g1 with GpBuf k => k | GpAt _ => 0 end)) bs) in
      ZIface.sret (if gz_size g1 <? gz_avail_in g1 then 1 else 0,
                   gz_set_next_in (GpBuf 0) (gzv_set_inb (moved ++ skipn (length moved) bs) g1)))
  end.

Definition Z_STREAM_ERROR : Z := -2.
Definition Z_BUF_ERROR : Z := -5.

 
Definition STALL_MSG : list Z :=
  [115; 116; 97; 108; 108; 101; 100; 32; 119; 114; 105; 116; 101; 32; 111; 110; 32; 103; 122; 112; 114; 105; 110; 116; 102].

Definition gzv_off (p : gzptr) : Z := match p with GpBuf q => q | GpAt _ => 0 end.
Definition gzv_splice (l : list Z) (off : Z) (src : list Z) : list Z :=
  firstn (Z.to_nat off) l ++ src ++ skipn (Z.to_nat off + length src) l.

Section GzVprintfModel.
  Context {G : Type} (hk : ZHooksS.gzhooks G).

   
  Definition gzv_stall (g : gzst) : ZIface.SM G (Z * gzst) :=
    ZIface.sbind (GzErrorS.gz_error_h hk g Z_BUF_ERROR (Some STALL_MSG)) (fun g1 => ZIface.sret (gz_err g1, g1)).

   
  Definition gzv_tail (g : gzst) (r : Z) : ZIface.SM G (Z * gzst) :=
    let g := gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g) in
    ZIface.sbind (vacate_x hk g) (fun p =>
    let '(v, g) := p in
    if v =? 1 then
      let g := gz_set_pos (SysState.s64 (gz_pos g - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g - r)) g) in
      if negb (gz_again g =? 0) then gzv_stall g else ZIface.sret (gz_err g, g)
    else if negb (gz_err g =? Z_OK) && (gz_again g =? 0) then ZIface.sret (gz_err g, g)
    else ZIface.sret (r, g)).

   
  Definition gzvprintf_x (g0 : gzst) (out : list Z) (r : Z) : ZIface.SM G (Z * gzst) :=
    if negb (gz_mode g0 =? GZ_WRITE) || (negb (gz_err g0 =? Z_OK) && (gz_again g0 =? 0))
    then ZIface.sret (Z_STREAM_ERROR, g0) else
    ZIface.sbind (GzErrorS.gz_error_h hk g0 Z_OK None) (fun g =>
    ZIface.sbind (if gz_size g =? 0 then GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g else ZIface.sret (0, g))
      (fun p => let '(ri, g) := p in
    if ri =? -1 then ZIface.sret (gz_err g, g) else
    ZIface.sbind (if negb (gz_skip g =? 0)
                  then GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g else ZIface.sret (0, g))
      (fun p => let '(rz, g) := p in
    if rz =? -1 then ZIface.sret (gz_err g, g) else
    ZIface.sbind (vacate_x hk g) (fun p => let '(v, g) := p in
    if negb (gz_err g =? Z_OK) && (gz_again g =? 0) then ZIface.sret (gz_err g, g)
    else if negb (gz_err g =? Z_OK) && (v =? 1) then gzv_stall g else
    let g := if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g in
    let off := gzv_off (gz_next_in g) + gz_avail_in g in
    let n := gz_size g in
    let bs1 := gzv_splice (gzv_inb g) (off + n - 1) [0] in
    let k := Z.min r (n - 1) in
    let bs2 := gzv_splice bs1 off (firstn (Z.to_nat k) out ++ [0]) in
    let g := gzv_set_inb bs2 g in
    if (r =? 0) || (r <? 0) || (n <=? r) || negb (nth (Z.to_nat (off + n - 1)) bs2 0 =? 0)
    then ZIface.sret (0, g)
    else gzv_tail g r)))).

   
  Definition gzprintf_x (g0 : gzst) (fmt : list Z) (args : list Printf_model.parg) : ZIface.SM G (Z * gzst) :=
    match Printf_model2.printf_pieces2 fmt args with
    | Some (ps, r) => gzvprintf_x g0 (concat ps) r
    | None => gzvprintf_x g0 [] (-1)
    end.
End GzVprintfModel.
