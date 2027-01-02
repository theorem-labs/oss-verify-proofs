(* mmap-port (ASan arm 8 [def_header], r0 DRAFT           ): arm 8's model on ASan (ZArmsGen.op_def_header at
   zlib_targetDA's instance: PStateA, the ASan allocator model amallocD RESV, afreeD, the stdout lens psa_so) in named
   pieces, the ASan twin of                (       ), so that the proof can state its parts: want_def ;; [a8A_preM]
   (the DEF_USED reset) ;; [a8A_bodyM] (the header, deflateSetHeader, the note). [op_def_headerA_split] is the
   definitional unfolding (reflexivity), so the pieces are ZArmsGen's text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD ZArmsD ZArmsGen.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ZMDA := (MD PStateA aptrA zt zobj).

Section A8MA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

  (** want_def at the ASan instance (       's A_wdsiteS.want_defA is this term) *)
  Definition a8A_wantM : ZMDA (option ZArmsGen.defh) :=
    @ZArmsGen.want_def PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa.

  (** the DEF_USED / gzip reset: Some (ds1, z1, hn1, rewound), or None when deflateReset failed *)
  Definition a8A_preM (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) : ZMDA (option (deflate_state * zstrm * Z * Z)) :=
    if (negb (Z.land hn DEF_USED =? 0) && (15 <? WB_OF hn))%bool then
      (* zlib 1.4 (      ,           ): the arm calls the 1.4 row *)
      let '(dsr, zr) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z) in
      let rc := zr_rc zr in
      let z' := zr_strm zr in
      if rc =? Z_OK then
        (let hn' := Z.land hn (Z.lnot DEF_USED) in
         hstore slot K_DEF (ZO_def z' dsr) hn' ;;; ret (Some (dsr, z', hn', 1)))
      else (hstore slot K_DEF (ZO_def z' dsr) hn ;;; ret None)
    else ret (Some (ds, z, hn, 0)).

  (** the header [gh] dsl.c fills from the operands and the buffers *)
  Definition a8A_gzh (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm cm : option (list Z)) : gz_header :=
    mkGZH (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os)
          ex (match ex with Some l => zlength l | None => 0 end) 0
          nm 0 cm 0 (if hcrc then 1 else 0) 0.

  (** from the header on: hd_new, deflateSetHeader, the slot's re-file, the note *)
  Definition a8A_tailM (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z) (h : gz_header) : ZMDA Z :=
    hid <- hd_new h ;;
    let '(ds2, rc) := deflateSetHeader_m ds1 hid in
    hstore slot K_DEF (ZO_def z1 ds2) hn1 ;;;
    znote (ptr:=aptrA) psa_so set_so_psa
          (s"def_header wb=" ++ sdecZ (WB_OF hn) ++ s" xlen=" ++ udecZ (gzh_extra_len h)
           ++ s" name=" ++ sdecZ (match gzh_name h with Some _ => 1 | None => 0 end)
           ++ s" comm=" ++ sdecZ (match gzh_comment h with Some _ => 1 | None => 0 end)
           ++ s" hcrc=" ++ sdecZ (gzh_hcrc h) ++ s" rw=" ++ sdecZ rewound ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
    ret (rc_okZ rc).

  (** the labels of dsl.c's straight line: C (the comment), N (the name), the extra field's flag *)
  Definition a8A_cM (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm : option (list Z)) : ZMDA Z :=
    fc <- dsl_flag ;;
    cm <- (if fc then DslPrimD.dsl_cstr (amallocD RESV) Lz 128 else ret None) ;;
    a8A_tailM slot hn ds1 z1 hn1 rewound (a8A_gzh text time os xf hcrc ex nm cm).
  Definition a8A_nM (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex : option (list Z)) : ZMDA Z :=
    fn <- dsl_flag ;;
    nm <- (if fn then DslPrimD.dsl_cstr (amallocD RESV) Lz 128 else ret None) ;;
    a8A_cM slot hn ds1 z1 hn1 rewound text time os xf hcrc ex nm.
  Definition a8A_eM (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) : ZMDA Z :=
    fe <- dsl_flag ;;
    ex <- (if fe then (lit <- dsl_take Lz 256 ;; DslPrimD.dsl_dup (amallocD RESV) Lz lit 0) else ret None) ;;
    a8A_nM slot hn ds1 z1 hn1 rewound text time os xf hcrc ex.

  (** the body after the header's grant: the operands, the three buffers, then [a8A_tailM] *)
  Definition a8A_fieldsM (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z) : ZMDA Z :=
    text <- dsl_flag ;; time <- dsl_u32 ;; os <- dsl_choice 256 ;; xf <- dsl_choice 256 ;; hcrc <- dsl_flag ;;
    a8A_eM slot hn ds1 z1 hn1 rewound text time os xf hcrc.

  (** the header's grant and the body *)
  Definition a8A_bodyM (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z) : ZMDA Z :=
    ok <- DslPrimD.dsl_zalloc (amallocD RESV) Lz SIZEOF_gz_header ;;
    if negb ok then ret DSL_SKIP else a8A_fieldsM slot hn ds1 z1 hn1 rewound.

  Lemma op_def_headerA_split :
    @ZArmsGen.op_def_header PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa =
    (w <- a8A_wantM ;;
     match w with
     | None => ret DSL_SKIP
     | Some (slot, hn, z, ds) =>
         pre <- a8A_preM slot hn z ds ;;
         match pre with
         | None => ret DSL_SKIP
         | Some (ds1, z1, hn1, rewound) => a8A_bodyM slot hn ds1 z1 hn1 rewound
         end
     end).
  Proof. reflexivity. Qed.
End A8MA.
