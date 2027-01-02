(*                       ARM 8's MODEL IN NAMED PIECES, the 11-15 text D17b/DP/Sp/P_dhdrO_model.v (      ;        's
   A8P_model definitions) WORD FOR WORD below its imports, under the SAME names (         image-free, arm 8's own vocabulary,
   no r2 twin). The one change: [want_def_mP] (11-15 A_wantdefO_stmt) is the r2 site's own name for the same body,
   sites/want_def_site_stmtO_r2.want_def_mP_r2 = ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps, made a local
   Notation so that the text below is unchanged. Nothing is proved about the model here beyond the definitional unfolding. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_def_site_stmtO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD ZArmsD ZArmsGen.   (* LAST *)
Import ListNotations.
#[local] Notation want_def_mP := want_def_mP_r2 (only parsing).
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation ZMD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj).

(** the DEF_USED / gzip reset: Some (ds1, z1, hn1, rewound), or None when deflateReset failed *)
Definition a8_preMO (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) : ZMD (option (deflate_state * zstrm * Z * Z)) :=
  if (negb (Z.land hn DEF_USED =? 0) && (15 <? WB_OF hn))%bool then
    let '(dsr, zr) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z) in
    let rc := zr_rc zr in
    let z' := zr_strm zr in
    if rc =? Z_OK then
      (let hn' := Z.land hn (Z.lnot DEF_USED) in
       hstore slot K_DEF (ZO_def z' dsr) hn' ;;; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (Some (dsr, z', hn', 1)))
    else (hstore slot K_DEF (ZO_def z' dsr) hn ;;; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret None)
  else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (Some (ds, z, hn, 0)).

(** the header [gh] dsl.c fills from the operands and the buffers *)
Definition a8_gzhO (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm cm : option (list Z)) : gz_header :=
  mkGZH (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os)
        ex (match ex with Some l => zlength l | None => 0 end) 0
        nm 0 cm 0 (if hcrc then 1 else 0) 0.

(** from the header on: hd_new, deflateSetHeader, the slot's re-file, the note *)
Definition a8_tailMO (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z) (h : gz_header) : ZMD Z :=
  hid <- hd_new h ;;
  let '(ds2, rc) := deflateSetHeader_m ds1 hid in
  hstore slot K_DEF (ZO_def z1 ds2) hn1 ;;;
  znote (ptr:=bptr) ps_so set_so_ps
        (s"def_header wb=" ++ sdecZ (WB_OF hn) ++ s" xlen=" ++ udecZ (gzh_extra_len h)
         ++ s" name=" ++ sdecZ (match gzh_name h with Some _ => 1 | None => 0 end)
         ++ s" comm=" ++ sdecZ (match gzh_comment h with Some _ => 1 | None => 0 end)
         ++ s" hcrc=" ++ sdecZ (gzh_hcrc h) ++ s" rw=" ++ sdecZ rewound ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (rc_okZ rc).

(** the labels of dsl.c's straight line: C (the comment), N (the name), the extra field's flag *)
Definition a8_cMO (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z)
    (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm : option (list Z)) : ZMD Z :=
  fc <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag ;;
  cm <- (if fc then DslPrimD.dsl_cstr raw_malloc Lz 128 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret None) ;;
  a8_tailMO slot hn ds1 z1 hn1 rewound (a8_gzhO text time os xf hcrc ex nm cm).
Definition a8_nMO (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z)
    (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex : option (list Z)) : ZMD Z :=
  fn <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag ;;
  nm <- (if fn then DslPrimD.dsl_cstr raw_malloc Lz 128 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret None) ;;
  a8_cMO slot hn ds1 z1 hn1 rewound text time os xf hcrc ex nm.
Definition a8_eMO (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z)
    (text : bool) (time : Z) (os xf : N) (hcrc : bool) : ZMD Z :=
  fe <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag ;;
  ex <- (if fe then (lit <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take Lz 256 ;; DslPrimD.dsl_dup raw_malloc Lz lit 0) else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret None) ;;
  a8_nMO slot hn ds1 z1 hn1 rewound text time os xf hcrc ex.

(** the body after the header's grant: the operands, the three buffers, then [a8_tailMO] *)
Definition a8_fieldsMO (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z) : ZMD Z :=
  text <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag ;; time <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 ;; os <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 256 ;; xf <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 256 ;; hcrc <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag ;;
  a8_eMO slot hn ds1 z1 hn1 rewound text time os xf hcrc.

(** the header's fields, buffers, deflateSetHeader and the note *)
Definition a8_bodyMO (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z) : ZMD Z :=
  ok <- DslPrimD.dsl_zalloc raw_malloc Lz SIZEOF_gz_header ;;
  if negb ok then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_SKIP else a8_fieldsMO slot hn ds1 z1 hn1 rewound.

(** ZArmsGen's text is these pieces (the definitional unfolding) *)
Lemma op_def_header_splitO : op_def_header raw_malloc raw_free ps_so set_so_ps =
  (w <- want_def_mP ;;
   match w with
   | None => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_SKIP
   | Some (slot, hn, z, ds) =>
       pre <- a8_preMO slot hn z ds ;;
       match pre with
       | None => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_SKIP
       | Some (ds1, z1, hn1, rewound) => a8_bodyMO slot hn ds1 z1 hn1 rewound
       end
   end).
Proof. reflexivity. Qed.
