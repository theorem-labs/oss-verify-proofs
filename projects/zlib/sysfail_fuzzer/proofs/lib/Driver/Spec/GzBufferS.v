(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
Open Scope Z_scope.

 
Definition gzbuffer_want (sz : Z) : Z := if 8 <? sz then sz else 8.

 
Definition gzbuffer_rc (mode size sz : Z) : Z :=
  if negb ((mode =? GZ_WRITE) || (mode =? GZ_READ)) then -1
  else if 2^31 <=? sz then -1
  else if negb (size =? 0) then -1
  else 0.

 
Definition gzbuffer_m (g : gzst) (sz : Z) : Z * gzst :=
  let r := gzbuffer_rc (gz_mode g) (gz_size g) sz in
  (r, if r =? 0 then gz_set_want (gzbuffer_want sz) g else g).
