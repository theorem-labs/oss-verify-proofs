(*                            (       R4): the r2 model of op 0 (OP_INFO), op_info_r2, for Z0 : zstepD 0 = op_info_r2.
   It follows driver fa6ddf48 api-driver.dsl.c l.779-787 exactly:
     l.780 ver = zlibVersion();  l.781 flags = zlibCompileFlags();      (pure: no model effect)
     l.782 slen = (uLong)(dsl_u32(V) & 0xFFFFFu);                       (one 32-bit read: 4 program bytes)
     l.783-784 dsl_note(V, "info flags=%08lx cbound=%lu\n", flags, compressBound(slen));
     l.785 if (ver != NULL) dsl_report(V, "  version", 0, ver, strlen(ver));   (ver is never NULL: zlibVersion's static string)
     l.786 return DSL_OK;
   The 11-15 model DslSpec/ZArmsGen.op_info (ZArmsGen.v l.211-220, md5          in w2 and       ) also reads a choice byte
   (dsl_choice 12) before dsl_u32, adds " crctab=" ++ hex16 crctab_digest to the note, and reports "  zerror"; dsl.c l.777-778:
   "zError and get_crc_table are not called". Written in ZArmsGen's own style (Section ArmsGen's [note] / [report]
   abbreviations), so the owner of ZArmsGen.z_stepD_allP can adopt the body as is.
       (        ,       ): BK0 / BKK0 (bud_keep / blk_keep (fun _ => True) 0) at Z0 : zstepD 0 = op_info_r2 follow by the
   11-15 op 0 route (                   l.136 KR_op0 = unfold op_info; kr_inf, and its BlkKeep twin): op_info_r2 is the
   11-15 op_info with three steps removed (the dsl_choice byte, the crctab field of the note, the "  zerror" report); it
   makes no allocation and touches no handle, block or d_steps, as before. Comment-only change from md5           *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface Deflate ZApiMisc.
Import -(notations) ZIface Deflate ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST: ZArmsD's names, as in ZArmsGen *)
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section Op0R2.
  Context {St ptr : Type}.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation report := (zreport (ptr:=ptr) get_so set_so).

  (** OP_INFO 0 (r2) *)
  Definition op_info_r2 : ZMD Z :=
    sl <- dsl_u32 ;;
    let slen := Z.land sl 1048575 in
    note (s"info flags=" ++ hex8 zlibCompileFlags_m ++ s" cbound=" ++ udecZ (compressBound_m slen) ++ nl) ;;;
    report (s"  version") 0 zlibVersion_m ;;;
    ret (DSL_OK).
End Op0R2.

(** the line the r2 note writes, for the arm's glue (the 11-15 info_lineO without the crctab field) *)
Definition info_line_r2 (slen : Z) : list Z :=
  s"info flags=" ++ hex8 zlibCompileFlags_m ++ s" cbound=" ++ udecZ (compressBound_m slen) ++ nl.
