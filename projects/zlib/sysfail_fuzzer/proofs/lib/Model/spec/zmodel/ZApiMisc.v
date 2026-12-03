(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: separate the native image values and relocate the ZApiMisc proof to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/cks/CkModel.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMiscImageData.
From Stdlib Require Import ZArith List Bool Ascii String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface ZChecksum Deflate.
Import ListNotations.
Local Open Scope Z_scope.

 
Definition cbytes (s : string) : list Z := map (fun a => Z.of_N (N_of_ascii a)) (list_ascii_of_string s).

 
 
 

 
Definition zlibVersion_m : list Z := cbytes ZApiMiscImageData.zlibVersion_m_offset_0.



Definition zlibCompileFlags_m : Z := 169.

 
 
 
Definition zmsg_table : list string :=
  ZApiMiscImageData.zmsg_table_offset_1%string.

 
Definition zmsg (id : Z) : list Z :=
  if id <? 0 then [] else cbytes (nth (Z.to_nat id) zmsg_table EmptyString).

 
Definition zError_m (err : Z) : list Z := zmsg (MSG_ERR err).

 

 
Definition crc_tab (n : Z) : Z := xtn 8 n.

 
 
 

 
Definition adler32_m (adler : Z) (buf : option (list Z)) : Z :=
  match buf with None => 1 | Some bs => adler32_model adler bs end.

 
Definition crc32_m (crc : Z) (buf : option (list Z)) : Z :=
  match buf with None => 0 | Some bs => crc32_model (wrap32 crc) bs end.

 
 
 
Definition C_M32  : Z := 4294967295.
Definition C_POLY : Z := 3988292384.
Definition C_X0   : Z := 2147483648.
Definition C_BASE : Z := 65521.

Definition c_bstep (b : Z) : Z :=
  if Z.odd b then Z.lxor (Z.shiftr b 1) C_POLY else Z.shiftr b 1.

Fixpoint mm_loop_m (i : nat) (a b p : Z) : Z :=
  let hit := Z.testbit a (Z.of_nat i) in
  let p' := if hit then Z.lxor p b else p in
  if hit && (a mod 2 ^ (Z.of_nat i) =? 0) then p'
  else match i with
       | O => p'
       | S i' => mm_loop_m i' a (c_bstep b) p'
       end.
Definition multmodp_m (a b : Z) : Z := mm_loop_m 31 a b 0.

Definition x2n_table_m : list Z := ZApiMiscImageData.x2n_table_m_table_2%Z.
Definition x2n_m (i : Z) : Z := nth (Z.to_nat i) x2n_table_m 0.

Fixpoint x2n_loop_m (fuel : nat) (n k p : Z) : Z :=
  match fuel with
  | O => p
  | S f =>
      if n =? 0 then p
      else x2n_loop_m f (Z.shiftr n 1) (k + 1)
             (if Z.odd n then multmodp_m (x2n_m (k mod 32)) p else p)
  end.
Definition x2nmodp_m (n k : Z) : Z := x2n_loop_m 64 n k C_X0.

 


 


Definition crc32_combine_gen_m (len2 : Z) : Z := if len2 <? 0 then 0 else x2nmodp_m len2 3.
Definition crc32_combine_op_m (crc1 crc2 op : Z) : Z :=
  if op =? 0 then 0 else Z.lxor (multmodp_m (Z.land op C_M32) (Z.land crc1 C_M32)) (Z.land crc2 C_M32).


Definition crc32_combine_m (crc1 crc2 len2 : Z) : Z :=
  if len2 <? 0 then 0
  else if x2nmodp_m len2 3 =? 0 then 0
  else Z.lxor (multmodp_m (x2nmodp_m len2 3) (Z.land crc1 C_M32)) (Z.land crc2 C_M32).

 
 
 
Definition c_csub (x : Z) : Z := if C_BASE <=? x then x - C_BASE else x.
Definition c_adler_comb (a b : Z) : Z := Z.lor a (Z.shiftl b 16).
Definition adler32_combine_m (adler1 adler2 len2 : Z) : Z :=
  if len2 <? 0 then C_M32
  else
    let rem := len2 mod C_BASE in
    let sum1 := Z.land adler1 65535 in
    let sum2 := (rem * sum1) mod C_BASE in
    let sum1 := sum1 + (Z.land adler2 65535 + C_BASE - 1) in
    let sum2 := sum2 + (Z.land (Z.shiftr adler1 16) 65535
                        + Z.land (Z.shiftr adler2 16) 65535 + C_BASE - rem) in
    let sum1 := c_csub sum1 in
    let sum1 := c_csub sum1 in
    let sum2 := if 2 * C_BASE <=? sum2 then sum2 - 2 * C_BASE else sum2 in
    let sum2 := c_csub sum2 in
    c_adler_comb sum1 sum2.
