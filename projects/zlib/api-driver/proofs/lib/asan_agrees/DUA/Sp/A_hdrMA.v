(*         (ASan arm 18 [inf_header], r0           ): arm 18's model on ASan (ZArmsGen.op_inf_header at
   zlib_targetDA's instance: PStateA, the ASan allocator model amallocD RESV, afreeD, the stdout lens psa_so) in named
   pieces, in A8_modelA's form (mmap-port's arm 8), so that the proof can state its parts: want_inf ;; [h18A_bodyM] (the
   header's grant, then [h18A_fieldsM]: the three bounded reads, the three buffers ([h18A_eM] / [h18A_nM] /
   [h18A_cM]), then [h18A_tailM]: hd_new, ib_put, inflateGetHeader, hd_put, hstore, the note, the ihdr record).
   [op_inf_headerA_split] is the definitional unfolding (reflexivity), so the pieces are ZArmsGen's text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState InflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD ZArmsD ZArmsGen.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ZMDA := (MD PStateA aptrA zt zobj).

Section H18MA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

  (** the header record dsl.c builds: zeroed buffers of the granted caps, the caps of the granted ones *)
  Definition h18A_gzh (eok nok cok : bool) (em nm cm : N) : gz_header :=
    mkGZH 0 0 0 0 (if eok then Some (repeatN em 0) else None) 0 (if eok then Z.of_N em else 0)
          (if nok then Some (repeatN nm 0) else None) (if nok then Z.of_N nm else 0)
          (if cok then Some (repeatN cm 0) else None) (if cok then Z.of_N cm else 0) 0 0.

  (** from the header on: hd_new, the driver's view, inflateGetHeader, the record back, the slot, the note, ihdr *)
  Definition h18A_tailM (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (eok nok cok : bool) (em nm cm : N)
      : ZMDA Z :=
    let emax := if eok then Z.of_N em else 0 in
    let nmax := if nok then Z.of_N nm else 0 in
    let cmax := if cok then Z.of_N cm else 0 in
    let h := mkGZH 0 0 0 0 (if eok then Some (repeatN em 0) else None) 0 emax
                   (if nok then Some (repeatN nm 0) else None) nmax
                   (if cok then Some (repeatN cm 0) else None) cmax 0 0 in
    hid <- hd_new h ;;
    ib_put hid {| ib_extra := gzh_extra h; ib_name := gzh_name h; ib_comm := gzh_comment h |} ;;;
    let '(st', rc, h') := inflateGetHeader_m st hid h in
    hd_put hid h' ;;;
    hstore slot K_INF (ZO_inf z st') hn ;;;
    znote (ptr:=aptrA) psa_so set_so_psa
          (s"inf_header wb=" ++ sdecZ (WB_OF hn) ++ s" emax=" ++ udecZ emax ++ s" nmax=" ++ udecZ nmax
           ++ s" cmax=" ++ udecZ cmax ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
    if rc =? Z_OK then (t <- tget ;; tput (zt_set_ihdr t hid) ;;; ret (DSL_OK)) else ret (DSL_LIBERR).

  (** the three buffers: each granted only for a nonzero cap *)
  Definition h18A_cM (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (eok nok : bool) (em nm cm : N) : ZMDA Z :=
    cok <- (if (cm =? 0)%N then ret false else DslPrimD.dsl_zalloc (amallocD RESV) Lz cm) ;;
    h18A_tailM slot hn z st eok nok cok em nm cm.
  Definition h18A_nM (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (eok : bool) (em nm cm : N) : ZMDA Z :=
    nok <- (if (nm =? 0)%N then ret false else DslPrimD.dsl_zalloc (amallocD RESV) Lz nm) ;;
    h18A_cM slot hn z st eok nok em nm cm.
  Definition h18A_eM (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (em nm cm : N) : ZMDA Z :=
    eok <- (if (em =? 0)%N then ret false else DslPrimD.dsl_zalloc (amallocD RESV) Lz em) ;;
    h18A_nM slot hn z st eok em nm cm.

  (** the body after the header's grant: the three caps, then the buffers *)
  Definition h18A_fieldsM (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) : ZMDA Z :=
    em <- dsl_bounded Lz 256 ;; nm <- dsl_bounded Lz 128 ;; cm <- dsl_bounded Lz 128 ;;
    h18A_eM slot hn z st em nm cm.

  (** the header's grant and the body *)
  Definition h18A_bodyM (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) : ZMDA Z :=
    ok <- DslPrimD.dsl_zalloc (amallocD RESV) Lz SIZEOF_gz_header ;;
    if negb ok then ret DSL_SKIP else h18A_fieldsM slot hn z st.

  Lemma op_inf_headerA_split :
    @ZArmsGen.op_inf_header PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa =
    (w <- @ZArmsGen.want_inf PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa ;;
     match w with
     | None => ret DSL_SKIP
     | Some (slot, hn, z, st) => h18A_bodyM slot hn z st
     end).
  Proof. unfold h18A_bodyM, h18A_fieldsM, h18A_eM, h18A_nM, h18A_cM, h18A_tailM. reflexivity. Qed.

  (** the record [h18A_tailM] builds is [h18A_gzh] *)
  Lemma h18A_gzh_eq : forall (eok nok cok : bool) (em nm cm : N),
    mkGZH 0 0 0 0 (if eok then Some (repeatN em 0) else None) 0 (if eok then Z.of_N em else 0)
          (if nok then Some (repeatN nm 0) else None) (if nok then Z.of_N nm else 0)
          (if cok then Some (repeatN cm 0) else None) (if cok then Z.of_N cm else 0) 0 0 = h18A_gzh eok nok cok em nm cm.
  Proof. reflexivity. Qed.
End H18MA.
