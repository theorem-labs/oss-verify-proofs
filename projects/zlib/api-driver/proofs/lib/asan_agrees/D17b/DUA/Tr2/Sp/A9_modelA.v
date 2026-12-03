(*           (           )             WHOLE RETARGET to the r2 ASan pin (api r2         , ASan         ,
   lps         ) of 11-15         D17b/DUA/Sp/A9_modelA.v (md5                                 ); names kept (   (c)); module paths by                  
   Row A_A09's model in pieces (image-free; op 9 is the same ZArmsGen.op_def_prime on r2,    ). Module path only. *)
(*                   (G2 piece 4): ARM 9's MODEL ON ASan (ZArmsGen.op_def_prime at zlib_targetDA's instance:
   PStateA, the ASan allocator model amallocD RESV, afreeD, the stdout lens psa_so) IN NAMED PIECES, in the manner
   of my Orig/DUA/Sp/A11_modelA: want_def ;; dsl_choice 18 ;; dsl_u16 ;; [p9A_restM] (no stream: SKIP | a stream:
   [p9A_someM]: the pending count, the reset when the handle is used or bytes are pending, deflatePrime, the
   pending count again, the handle stored back, the note, the result). [op_def_primeA_split] is the definitional
   unfolding (reflexivity), so the pieces are ZArmsGen's text. Image-free (no address in it). UNREAD. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate GzHeader DeflateGz DeflateApi2 Api14.
Import -(notations) ZIface DeflateState Deflate GzHeader DeflateGz DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD ZHooksD ZArmsD ZArmsGen.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ZMDA := (MD PStateA aptrA zt zobj).

Section P9MA.
  Context {rcA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

  (** with a stream: the pending count ; the reset when the handle is used or bytes are pending (a failed reset
      stores the stream back under the OLD name and is SKIP) ; deflatePrime ; the pending count again ; the handle
      stored back ; the note ; the result *)
  Definition p9A_joinM (slot : N) (hn1 : Z) (z1 : zstrm) (ds1 : deflate_state) (b : N) (value : Z) : ZMDA Z :=
    let bits := Z.of_N b in
    let '(ds2, rc) := Api14.deflatePrime14_m ds1 bits value in
    let '(_, pending, pbits) := deflatePending14_m ds2 in
    ZArmsGen.hstore (St:=PStateA) (ptr:=aptrA) slot K_DEF (ZO_def z1 ds2) hn1 ;;;
    znote (ptr:=aptrA) psa_so set_so_psa
      (s"def_prime bits=" ++ sdecZ bits ++ s" val=" ++ sdecZ value ++ s" rc=" ++ sdecZ rc
       ++ s" pend=" ++ udecZ pending ++ s" pbits=" ++ sdecZ pbits ++ nl) ;;;
    ret (rc_okZ rc).

  Definition p9A_someM (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) (b : N) (value : Z) : ZMDA Z :=
    let bits := Z.of_N b in
    let '(_, pending0, _) := deflatePending14_m ds in
    let need_reset := (negb (Z.land hn DEF_USED =? 0) || negb (pending0 =? 0))%bool in
    let '(ds1, z1, hn1, rrc) :=
      (if need_reset then
         let '(dsr, zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
         (dsr, zr_strm zr, Z.land hn (Z.lnot DEF_USED), zr_rc zr)
       else (ds, z, hn, Z_OK)) in
    if negb (rrc =? Z_OK) then (ZArmsGen.hstore (St:=PStateA) (ptr:=aptrA) slot K_DEF (ZO_def z1 ds1) hn ;;; ret DSL_SKIP)
    else p9A_joinM slot hn1 z1 ds1 b value.

  (** after the three reads: no stream is SKIP *)
  Definition p9A_restM (w : option defh) (b : N) (value : Z) : ZMDA Z :=
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) => p9A_someM slot hn z ds b value
    end.

  Lemma op_def_primeA_split :
    @ZArmsGen.op_def_prime PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa =
    (w <- @ZArmsGen.want_def PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa ;;
     b <- dsl_choice 18 ;;
     value <- dsl_u16 ;;
     p9A_restM w b value).
  Proof. unfold p9A_restM, p9A_someM, p9A_joinM. reflexivity. Qed.
End P9MA.
