(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate IRep6p to the zlib scripted driver library. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

 
 
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition ISREP6p (m : word -> option byte) (S ZP WB : Z) (s : inflate_state) : Prop :=
  is6_scalars m S (ISP ZP WB) s
  /\ cells DPSImg.psegsS m (S + 168) 2 2 320 (arr_get (is_lens s))
  /\ cells DPSImg.psegsS m (S + 808) 2 2 288 (arr_get (is_work s))
  /\ cells DPSImg.psegsS m (S + 1384) 4 4 1444 (arr_get (is_codes s))
  /\ (WB <> 0 -> cells DPSImg.psegsS m WB 1 1 (arr_len (is_window s)) (arr_get (is_window s)))
  /\ (WB = 0 <-> is_window_blk s = None)
  /\ (WB <> 0 -> arr_len (is_window s) = 2 ^ is_wbits s).    
End FXG.
