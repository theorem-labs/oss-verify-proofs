(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState GzHeader ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Import ListNotations.
Open Scope Z_scope.

 
Definition rih_note_line (g : gz_header) : list Z :=
  s"  " ++ s"hdr" ++ s" done=" ++ sdecZ (gzh_done g) ++ s" text=" ++ sdecZ (gzh_text g)
  ++ s" time=" ++ udecZ (gzh_time g) ++ s" xf=" ++ sdecZ (gzh_xflags g) ++ s" os=" ++ sdecZ (gzh_os g)
  ++ s" xlen=" ++ udecZ (gzh_extra_len g) ++ s" hcrc=" ++ sdecZ (gzh_hcrc g) ++ nl.
 
Definition rih_opt (what : list Z) (o : option (list Z)) : list (list Z) :=
  match o with Some bs => [firstn 239 (report_line what 0 bs)] | None => [] end.
 
Definition rih_lines (t : DslZlibS.zt) : list (list Z) :=
  if zt_ihdr t =? 0 then []
  else let b := ib_lookup (zt_ibufs t) (zt_ihdr t) in
       [rih_note_line (hd_lookup (zt_heads t) (zt_ihdr t))] ++ rih_opt (s"  hdr_extra") (ib_extra b)
       ++ rih_opt (s"  hdr_name") (ib_name b) ++ rih_opt (s"  hdr_comm") (ib_comm b).
