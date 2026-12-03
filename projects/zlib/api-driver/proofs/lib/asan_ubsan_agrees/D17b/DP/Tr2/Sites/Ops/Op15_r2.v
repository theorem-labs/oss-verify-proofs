(*                             (       R4): the r2 model of op 15 (inf_reset). 11-15                            l.564-586
   (op_inf_reset: which = choice(3), Reset | ResetKeep | Reset2). r2 = api-driver.dsl.c fa6ddf48 l.1223-1247 (OP_INF_RESET:
   "inflateResetKeep is not called"), with want_inf l.678-696 (unchanged from the 11-15 model ZArmsGen.want_inf) and
   dsl_choice api-driver.dsl.h l.803-806 (b mod n). The r2 op = the 11-15 text with dsl_choice 3 -> dsl_choice 2 and the
   which = 1 (inflateResetKeep) branch removed: which = 0 -> inflateReset, which = 1 -> base, mode, inflateReset2 (dsl.c
   l.1236-1244). Plain pin: which = byte & 1 at target_run+0x9c8; inflateReset at target_run+0x1748; inflateReset2 at
   target_run+0x2ef4; the inlined dsl_hset (rc = Z_OK only) at target_run+0x31f8 .. +0x39d4; dsl_note at target_run+0x3a00.
   Written in the 11-15 op's style, over the Section variables of ZArmsGen.ArmsGen, so the owner of the r2 model
   (ZArmsGen.z_stepD_allP) can paste the body into Section ArmsGen as op_inf_reset (or keep this name). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Trees DeflateLz Deflate
     DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.
Import -(notations) ZIface DeflateState Trees DeflateLz Deflate DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc
     DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST: its names win (it exports ZArmsD) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

Section Op15R2.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation zliftD := (ZHooksD.zliftD (T:=zt) (H:=zobj) dmalloc dfree).
  #[local] Abbreviation want_inf := (ZArmsGen.want_inf dmalloc dfree get_so set_so).

  (** OP_INF_RESET 15 (r2         ): want_inf; which = choice(2); NULL check; Reset | (base, mode; Reset2;
      on Z_OK wb := nwb and n := nwb + 64); note. *)
  Definition op_inf_reset_r2 : ZMD Z :=
    w <- want_inf ;;
    which <- dsl_choice 2 ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        let wb := WB_OF hn in
        r <- (if (which =? 0)%N then (x <- zliftD req_fa G0 (fun hk => InflateSync.inflateResetH_m hk st z) ;;
                                         let '(st', z', rc) := x in ret (st', z', rc, wb, hn))
              else
                bs <- dsl_choice 8 ;; md <- dsl_choice 5 ;;
                let nwb := ZArmsGen.iwb_of (8 + Z.of_N bs) md in
                x <- zliftD req_fa G0 (fun hk => inflateReset2_m hk st z nwb) ;;
                let '(st', z', rc) := x in
                if rc =? Z_OK then ret (st', z', rc, nwb, nwb + WB_BIAS) else ret (st', z', rc, wb, hn)) ;;
        let '(st', z', rc, wb', hn') := r in
        ZArmsGen.hstore slot K_INF (ZO_inf z' st') hn' ;;;
        note (s"inf_reset which=" ++ udecN which ++ s" wb=" ++ sdecZ wb' ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
        ret (rc_okZ rc)
    end.
End Op15R2.

(** THE instance (the arguments of ZArmsGen.z_stepD_allP) *)
Definition op_inf_reset_r2P : MD PState bptr zt zobj Z := op_inf_reset_r2 raw_malloc raw_free ps_so set_so_ps.
