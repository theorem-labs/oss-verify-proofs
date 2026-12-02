(* unit-d (ASan arm 2 [uncompress], r0           ;          ): arm 2's model on ASan (ZArmsD.opD_uncompress at
   zlib_targetDA's instance: PStateA, amallocD RESV, afreeD, the stdout lens psa_so) in named pieces, as        's
   A26_modelA: tget ;; the scratch test ;; [s2A_bodyM] (the stage, the bounded dlen, the flag, uncompress2's model under
   the zc hooks, then [s2A_tailM]: the note, the report and keep on success, the rc). Both machine paths (uncompress2,
   and uncompress through its stack word) run the same model call; only the note's "used" differs.
   [opD_uncompressA_split] is the definitional unfolding (reflexivity), so the pieces are ZArmsD's text. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc DeflateState InflateState InflateHead.
Import -(notations) ZIface ZApiMisc DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD ZHooksD ZArmsD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ZMDA := (MD PStateA aptrA zt zobj).

(** the note's line *)
Definition s2A_line (two : bool) (in_n used rc : Z) : list Z :=
  s"uncompress two=" ++ sdecZ (if two then 1 else 0) ++ s" in=" ++ udecZ in_n
  ++ s" used=" ++ udecZ used ++ s" rc=" ++ sdecZ rc ++ nl.

Section S2MA.
  Context {rcA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

  (** after uncompress2's model: the note, the report and keep on success, the rc *)
  Definition s2A_tailM (two : bool) (in_n : Z) (r : Z * list Z * Z * Z) : ZMDA Z :=
    let '(rc, out, dlen', slen') := r in
    let used := if two then slen' else in_n in
    znote (ptr:=aptrA) psa_so set_so_psa (s2A_line two in_n used rc) ;;;
    (if ((rc =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool then
       zreport (ptr:=aptrA) psa_so set_so_psa (s"  out") rc out ;;;
       @ZArmsD.keepD PStateA aptrA (amallocD RESV) afreeD K_RAW out
     else ret tt) ;;;
    ret (rc_okZ rc).

  (** the body after the scratch test: the stage, the bounded dlen, the flag, uncompress2's model, the tail *)
  Definition s2A_bodyM : ZMDA Z :=
    inb <- @ZArmsD.stageD PStateA aptrA SC_IN K_ZBUF ;;
    dl <- DslPrimD.dsl_bounded Lz SC_OUT ;;
    two <- DslPrimD.dsl_flag ;;
    r <- ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD req_zc G0
           (fun hk => InflateHead.uncompress2_hm ivar_16 hk (Z.of_N dl) inb (Prelim.zlength inb)) ;;
    s2A_tailM two (Prelim.zlength inb) r.

  Lemma opD_uncompressA_split :
    @ZArmsD.opD_uncompress PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa =
    (t <- @tget PStateA aptrA zt zobj ;;
     if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP else s2A_bodyM).
  Proof. unfold s2A_bodyM, s2A_tailM, s2A_line. reflexivity. Qed.
End S2MA.
