(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  TreeModel FillWinModel SendModel RefFlushPend1 RefDeflateEnd1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3
  RefDeflateHdr4 RefDeflateHdr5 RefDeflateTrl1 RefDeflMidOk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)

(* [comment removed for export] *)


Section CoreRun.
Variables (ws hs PBL ILEN OCAP : Z) (flush : Z).
Hypothesis Hflush : 0 <= flush < 16.

(* [comment removed for export] *)
(* [comment removed for export] *)


Local Notation front_ok' := (RefDeflateHdr5.front_ok PBL ILEN OCAP flush).
Local Notation trl_ok' := (RefDeflateTrl1.trl_ok PBL OCAP flush).

(* [comment removed for export] *)
(* [comment removed for export] *)
End CoreRun.
