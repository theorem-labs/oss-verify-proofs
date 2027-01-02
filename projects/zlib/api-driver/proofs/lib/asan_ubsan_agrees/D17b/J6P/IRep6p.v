(*         P2-B: lifted to J6U/IRep6's statement (                  ). *)
(*         TRIAL            (ZI_INFLATE_P converter route): J6S/IRep6 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition ISREP6p (m : word -> option byte) (S ZP WB : Z) (s : inflate_state) : Prop :=
  is6_scalars m S (ISP ZP WB) s
  /\ cells DPImg.psegs m (S + 168) 2 2 320 (arr_get (is_lens s))
  /\ cells DPImg.psegs m (S + 808) 2 2 288 (arr_get (is_work s))
  /\ cells DPImg.psegs m (S + 1384) 4 4 1444 (arr_get (is_codes s))
  /\ (WB <> 0 -> cells DPImg.psegs m WB 1 1 (arr_len (is_window s)) (arr_get (is_window s)))
  /\ (WB = 0 <-> is_window_blk s = None)
  /\ (WB <> 0 -> arr_len (is_window s) = 2 ^ is_wbits s).   (* E9z (      ): any window size *)
End FXG.
