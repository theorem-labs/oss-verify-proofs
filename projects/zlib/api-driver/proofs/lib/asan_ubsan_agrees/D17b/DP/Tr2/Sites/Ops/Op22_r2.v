(*                            ,        R4: the r2 model of op 22 (OP_INF_SYNC). 11-15                            l.725-745
   (op_inf_sync; md5         , the same text in w2 and       ). r2 code:                                                
   l.1404-1418 (case OP_INF_SYNC); helpers want_inf l.678-695 and note_msg l.535-538 are unchanged against ZArmsGen's.
   The ONE change: r2 does not call inflateSyncPoint (dsl.c l.1383-1389, the public-API change) and its note is
   "inf_sync in=%lu rc=%d left=%lu tin=%lu\n" (dsl.c l.1413-1415): no " syncpt=" field. Everything else is op_inf_sync word
   for word: want_inf(V, NULL); s == NULL or sc_in == NULL -> DSL_SKIP; in_n = stage_bytes(V, sc_in, SC_IN, K_ZBUF);
   next_in = sc_in, avail_in = in_n; rc = inflateSync(s); note (in_n, rc, left = avail_in, tin = total_in); note_msg(V, s);
   next_in = Z_NULL, avail_in = 0; rc == Z_OK ? DSL_OK : DSL_LIBERR.
   Same Section shape as ZArmsGen.ArmsGen, so op_inf_sync_r2 takes the same four arguments as ZArmsGen.op_inf_sync:
   Z22 : zstepD 22%N = op_inf_sync_r2 raw_malloc raw_free ps_so set_so_ps. Image free.
       (                           , header only): BK22 / BKK22 for this op come from KR (op_inf_sync_r2 dmalloc dfree get_so
   set_so), proved by the 11-15 proof of BudKeepA.KR_op22 (DslSpec/BudKeepA.v l.147: unfold; kr_inf, with KR_want_inf) word for
   word (checked:           src/Op22_keep_chk.v, rc 0, Print Assumptions closed); the note's text, the only change, is read by
   neither dbud nor dblk. BKK22 from that KR through BlkKeepD.KR_dblk, as for the other non-deflate ops. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InflateSync.
Import -(notations) ZIface InflateState InflateSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST: exports ZArmsD, its names win *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section Op22R2.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation zliftD := (ZHooksD.zliftD (T:=zt) (H:=zobj) dmalloc dfree).
  #[local] Abbreviation zget := (@tget St ptr zt zobj).
  #[local] Abbreviation stage := (stageD (St:=St) (ptr:=ptr)).
  Let iv := ivar_16.

  (** OP_INF_SYNC 22 (r2): want_inf; NULL check (sc_in); stage(SC_IN, K_ZBUF); inflateSync; note; note_msg. *)
  Definition op_inf_sync_r2 : ZMD Z :=
    w <- ZArmsGen.want_inf dmalloc dfree get_so set_so ;;
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        if negb (zt_in_ok t) then ret DSL_SKIP
        else
          inb <- stage SC_IN K_ZBUF ;;
          let in_n := zlength inb in
          (* avail_out is whatever the stream last held: 0 (cleared after every op / zeroed at creation) *)
          r <- zliftD req_fa G0 (fun hk => InflateSync.V14.inflateSync_m iv hk st (mkZCall inb 0 z)) ;;
          let '(st', zr) := r in
          let rc := zr_rc zr in
          ZArmsGen.hstore slot K_INF (ZO_inf (zr_strm zr) st') hn ;;;
          note (s"inf_sync in=" ++ udecZ in_n ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ (in_n - zr_consumed zr)
                ++ s" tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ nl) ;;;
          ZArmsGen.note_msg get_so set_so (zr_strm zr) ;;;
          ret (rc_okZ rc)
    end.
End Op22R2.
