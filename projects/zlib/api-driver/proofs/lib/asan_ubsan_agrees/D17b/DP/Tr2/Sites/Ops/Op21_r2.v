(*                            ,        R4: the r2 model of OP_INF_QUERY 21. 11-15 op: DslSpec/ZArmsGen.v l.705-723 (op_inf_query; same text in w2 and        m7e). r2 code:                                                 l.1383-1397. *)
(* What r2 changed (dsl.c fa6ddf48 l.1386-1389 and l.101-108): inflateCodesUsed, inflateSyncPoint, inflateValidate and inflateUndermine
   are not called; so no flag is read (the 11-15 op read check and subvert with dsl_flag), the slot is not re-stored (inflateMark
   does not change the stream), the note is "inf_query mark=%ld\n" (one argument), and the result is DSL_LIBERR exactly when
   mark = -65536, else DSL_OK.  dsl.c l.1390-1397:
     case OP_INF_QUERY: { z_streamp s = (z_streamp)want_inf(V, NULL); long mark;
       if (s == NULL) return DSL_SKIP;
       mark = inflateMark(s);
       dsl_note(V, "inf_query mark=%ld\n", mark);
       return mark == -65536L ? DSL_LIBERR : DSL_OK; }
   Plain pin             (sha256 749732a7, checked), symbol + offset: entry target_run+0xcac; want_inf(V = SPF+520, NULL) at
   target_run+0xcb8; s = NULL -> target_run+0x2470 (rc 2 inline, then target_run+0x3b08); inflateMark at target_run+0xcc4;
   dsl_note(V, fmt, mark) at target_run+0xcdc (fmt read off the pin: "inf_query mark=%ld\n"); s11 = (mark == -65536) at
   target_run+0xce0 .. target_run+0xce8; j target_run+0x3960 (then the accounting tail target_run+0x3acc). No dsl_flag read,
   no other zlib call.
   Image-free: imports only the model (DslSpec/ZArmsGen and what it imports). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST: re-exports ZArmsD, as ZArmsGen's own users see it *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

Section Op21R2.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).

  (** OP_INF_QUERY 21 (r2, dsl.c fa6ddf48 l.1390-1397): want_inf; NULL check; inflateMark; note; mark = -65536 decides. *)
  Definition op_inf_query_r2 : ZMD Z :=
    w <- want_inf dmalloc dfree get_so set_so ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        let mark := inflateMark_m st in
        note (s"inf_query mark=" ++ sdecZ mark ++ nl) ;;;
        ret (if mark =? - 65536 then DSL_LIBERR else DSL_OK)
    end.
End Op21R2.

(** the instance the premise Z21 names: [zstepD 21%N = op_inf_query_r2 raw_malloc raw_free ps_so set_so_ps] *)
Definition op_inf_query_r2P : MD PState bptr zt zobj Z := op_inf_query_r2 raw_malloc raw_free ps_so set_so_ps.
