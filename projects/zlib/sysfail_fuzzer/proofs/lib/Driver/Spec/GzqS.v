(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.    
Import ListNotations.
Open Scope Z_scope.

 
Definition gz_valid (g : gzst) : bool := (gz_mode g =? GZ_READ) || (gz_mode g =? GZ_WRITE).

 
Definition gz_errnum (g : gzst) : Z := if gz_valid g then gz_err g else 0.



Definition gztell_m (g : gzst) : Z :=
  if gz_valid g then SysState.s64 (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)) else -1.



Definition gzoffset_m (g : gzst) (r : Z) : Z :=
  if negb (gz_valid g) then -1 else if r =? -1 then -1
  else if gz_mode g =? GZ_READ then r - gz_avail_in g else r.

 
Definition gzeof_m (g : gzst) : Z := if gz_mode g =? GZ_READ then gz_past g else 0.



Definition gz_oom_bytes : list Z := [111; 117; 116; 32; 111; 102; 32; 109; 101; 109; 111; 114; 121].    
Definition gz_msgstr (g : gzst) : option (list Z) :=
  if negb (gz_valid g) then None
  else if gz_err g =? Z_MEM_ERROR then Some gz_oom_bytes
  else match gz_msg g with GzMsg _ bs => Some bs | GzNoMsg => Some [] end.



Definition gzdirect_looks (g : gzst) : bool := (gz_mode g =? GZ_READ) && (gz_how g =? LOOK) && (gz_have g =? 0).
Definition gzdirect_m (g : gzst) : Z := if gz_direct g =? 1 then 1 else 0.



Definition gz_clearerr_eof (g : gzst) : gzst := if gz_mode g =? GZ_READ then gz_set_past 0 (gz_set_eof 0 g) else g.
Definition gz_clearerr_m (g : gzst) : gzst :=
  if gz_valid g then gz_error_m (gz_clearerr_eof g) Z_OK None None else g.
