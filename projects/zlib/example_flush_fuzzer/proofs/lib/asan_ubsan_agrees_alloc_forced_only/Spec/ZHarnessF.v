(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia String.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZApiC ZApiF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Open Scope string_scope.
Definition NF_deflate1 : list Z := str "deflate flush 1".
Definition NF_deflate2 : list Z := str "deflate flush 2".
Definition NF_deflateEnd : list Z := str "deflateEnd".
Definition NF_inflate : list Z := str "inflate".
Definition NF_inflateSync : list Z := str "inflateSync".
Definition NF_inflateEnd : list Z := str "inflateEnd".
Definition MSGF_SHOULD : list Z := str "inflate should report DATA_ERROR or Z_STREAM_END" ++ [10].
Local Close Scope string_scope.

Section HarnessF.
Variable za : zapiF.

(* comprLen as LLVMFuzzerTestOneInput computes it. *)
Definition CLENF (size : Z) : Z := 100 + 2 * zf_bound za size.

(* test_flush over the data d (bytes) and the comprLen cl (the compr buffer is calloc'd, so zeros).
   Returns the stderr bytes, the comprLen after the call, and the compr buffer. *)
Definition test_flush_pure (d : list Z) (cl : Z) : list Z * Z * list Z :=
  let n := zlength d in
  let ds0 := df_init za in
  let '(ds1, _, ao1, bs1, rc1) := df_deflate za d ds0 3 cl Z_FULL_FLUSH in
  let buf1 := zstore (zrepeat 0 cl) (df_total_out za ds0) bs1 in
  if negb (rc1 =? Z_OK) then (msg_err NF_deflate1 rc1, cl, buf1)
  else
    let buf1' := zstore buf1 3 [(znth buf1 3 + 1) mod 256] in
    let '(ds2, _, _, bs2, rc2) := df_deflate za d ds1 (n - 3) ao1 Z_FINISH in
    let buf2 := zstore buf1' (df_total_out za ds1) bs2 in
    if negb (rc2 =? Z_STREAM_END) && negb (rc2 =? Z_OK) then (msg_err NF_deflate2 rc2, cl, buf2)
    else
      let re := df_end za ds2 in
      if negb (re =? Z_OK) then (msg_err NF_deflateEnd re, cl, buf2)
      else ([], df_total_out za ds2, buf2).

(* test_sync over the compr buffer comp, comprLen clen and uncomprLen ulen.  Returns the stderr bytes. *)
Definition test_sync_pure (comp : list Z) (clen ulen : Z) : list Z :=
  let '(is1, _, ao1, _, rc1) := if_inflate za comp (if_init za) 2 ulen true Z_NO_FLUSH in
  if negb (rc1 =? Z_OK) then msg_err NF_inflate rc1
  else
    let '(is2, ai2, rc2) := if_sync za comp is1 (clen - 2) in
    if negb (rc2 =? Z_OK) then msg_err NF_inflateSync rc2
    else
      let '(is3, _, _, _, rc3) := if_inflate za comp is2 ai2 ao1 true Z_FINISH in
      if negb (rc3 =? Z_DATA_ERROR) && negb (rc3 =? Z_STREAM_END) then MSGF_SHOULD
      else
        let re := if_end za is3 in
        if re =? Z_OK then [] else msg_err NF_inflateEnd re.

(* LLVMFuzzerTestOneInput: the stderr bytes of one call. *)
Definition harness_msgsF (d : list Z) : list Z :=
  let size := zlength d in
  if (size <? ZF_MIN) || (ZF_MAX <? size) then []
  else
    let d8 := norm8 d in
    let '(m1, clen, comp) := test_flush_pure d8 (CLENF size) in
    m1 ++ test_sync_pure comp clen size.

End HarnessF.
