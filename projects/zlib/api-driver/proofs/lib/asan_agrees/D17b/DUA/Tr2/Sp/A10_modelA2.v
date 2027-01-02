(*                           (row A_A10 OWNER,                     ;                  ): ARM 10's r2 MODEL in named pieces.
   r2's z_stepD_all dispatches op 10 to ZArmsGen.op_def_push_r2 (dsl.c fa6ddf48 l.1101-1136): the 11-15 op_def_push
   WITHOUT patch 14x's guard. The placed 11-15 pieces                   keep the guard in [p10A_callM]; the r2 pieces here
   reuse its guard-free parts unchanged (A10_modelA.p10A_runM: deflate_gm, the hstore at hn | DEF_USED, then
   A10_modelA.p10A_tailM) and drop only the guard: [p10A_callM_r2] = hd_get ;; p10A_runM, [p10A_bodyM_r2] = the stage, the
   bounded cap, the flush choice, then [p10A_callM_r2]. [op_def_push_r2A_split] is the definitional unfolding
   (reflexivity), as A10_modelA.op_def_pushA_split, so the pieces are ZArmsGen's r2 text. No admitted proof, no axiom, no
   parameter. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate GzHeader DeflateGz.
Import -(notations) ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A10_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD ZHooksD ZArmsD ZArmsGen.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ZMDA := (MD PStateA aptrA zt zobj).

Section P10MA2.
  Context {rcA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

  (** the r2 call: the record the state's gzhead names, then A10_modelA.p10A_runM (no guard) *)
  Definition p10A_callM_r2 (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) (inb : list Z) (oc fl : N) : ZMDA Z :=
    let out_cap := Z.of_N oc in
    let flush := def_flushes fl in
    gzh <- ZArmsGen.hd_get (St:=PStateA) (ptr:=aptrA) (ds_gzhead ds) ;;
    A10_modelA.p10A_runM RESV slot hn z ds gzh inb out_cap flush.

  (** the r2 body after the scratch test: the stage, the bounded cap, the flush choice *)
  Definition p10A_bodyM_r2 (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) : ZMDA Z :=
    inb <- stageD (St:=PStateA) (ptr:=aptrA) SC_IN K_RAW ;;
    oc <- dsl_bounded Lz SC_OUT ;;
    fl <- dsl_choice 7 ;;
    p10A_callM_r2 slot hn z ds inb oc fl.

  Lemma op_def_push_r2A_split :
    @ZArmsGen.op_def_push_r2 PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa =
    (w <- @ZArmsGen.want_def PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa ;;
     t <- @tget PStateA aptrA zt zobj ;;
     match w with
     | None => ret DSL_SKIP
     | Some (slot, hn, z, ds) =>
         if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP else p10A_bodyM_r2 slot hn z ds
     end).
  Proof. unfold p10A_bodyM_r2, p10A_callM_r2, A10_modelA.p10A_runM, A10_modelA.p10A_tailM. reflexivity. Qed.
End P10MA2.
