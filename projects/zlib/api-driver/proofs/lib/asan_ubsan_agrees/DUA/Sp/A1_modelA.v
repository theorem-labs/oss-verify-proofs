(*         (ASan arm 1 [compress], r0           ): arm 1's model on ASan (ZArmsGen.op_compress at zlib_targetDA's
   instance: PStateA, amallocD RESV, afreeD, the stdout lens psa_so) in named pieces, as        's A26_modelA:
   zget ;; the scratch test ;; [a1A_bodyM] (the stage, the bound, the first flag and dlen, the level, the second flag,
   then [a1A_callM]: compress2 or compress, then [a1A_tailM]: the note, the report and keep or the failure note, the
   result). [op_compressA_split] is the definitional unfolding (reflexivity), so the pieces are ZArmsGen's text. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc DeflateState InflateState Deflate.
Import -(notations) ZIface ZApiMisc DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD ZHooksD ZArmsD ZArmsGen.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ZMDA := (MD PStateA aptrA zt zobj).

(** the two notes' lines *)
Definition a1A_line1 (lvl n : Z) : list Z := s"compress lvl=" ++ sdecZ lvl ++ s" in=" ++ udecZ n ++ nl.
Definition a1A_line2 (rc dl : Z) : list Z := s"  rc=" ++ sdecZ rc ++ s" dlen=" ++ udecZ dl ++ nl.

Section A1MA.
  Context {rcA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

  (** after the call: the note, the report and keep or the failure note, the result *)
  Definition a1A_tailM (lvl n rc : Z) (out : list Z) (dl : Z) : ZMDA Z :=
    znote (ptr:=aptrA) psa_so set_so_psa (a1A_line1 lvl n) ;;;
    (if ((rc =? Z_OK) && (dl <=? Z.of_N SC_OUT))%bool
     then zreport (ptr:=aptrA) psa_so set_so_psa (s"  out") rc out ;;;
          keepD (St:=PStateA) (ptr:=aptrA) (amallocD RESV) afreeD K_ZBUF out
     else znote (ptr:=aptrA) psa_so set_so_psa (a1A_line2 rc dl)) ;;;
    ret (rc_okZ rc).

  (** the call (compress2 at the chosen level, or compress) and the tail *)
  Definition a1A_callM (f2 : bool) (lv : N) (dlen : Z) (inb : list Z) : ZMDA Z :=
    r <- ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD req_zc G0
           (fun hk => if f2 then compress2_m hk dlen inb (-1 + Z.of_N lv) else compress_m hk dlen inb) ;;
    let '(rc, out, dlen') := r in
    a1A_tailM (if f2 then -1 + Z.of_N lv else Z_DEFAULT_COMPRESSION) (zlength inb) rc out dlen'.

  (** the body after the scratch test *)
  Definition a1A_bodyM : ZMDA Z :=
    inb <- stageD (St:=PStateA) (ptr:=aptrA) SC_IN K_RAW ;;
    let bound := compressBound_m (zlength inb) in
    let bound := if Z.of_N SC_OUT <? bound then Z.of_N SC_OUT else bound in
    f1 <- DslPrimD.dsl_flag ;;
    dlen <- (if f1 then ret bound else (b <- DslPrimD.dsl_bounded Lz SC_OUT ;; ret (Z.of_N b))) ;;
    lv <- DslPrimD.dsl_choice 11 ;;
    f2 <- DslPrimD.dsl_flag ;;
    a1A_callM f2 lv dlen inb.

  Lemma op_compressA_split :
    @ZArmsGen.op_compress PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa =
    (t <- @tget PStateA aptrA zt zobj ;;
     if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP else a1A_bodyM).
  Proof. unfold a1A_bodyM, a1A_callM, a1A_tailM, a1A_line1, a1A_line2. reflexivity. Qed.
End A1MA.
