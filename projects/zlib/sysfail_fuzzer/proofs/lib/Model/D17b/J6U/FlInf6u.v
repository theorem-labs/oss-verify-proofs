(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate FlInf6u to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/FlLibIface.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim StoreOk Frame Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 MemRel DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inflate InflateRc InflateSync
     InflateInv InflateInvCall HarnessKit HarnessFacts HarnessSmallFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Import IS6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Import IRep6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Import FlGen6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflInvC.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition FL_A_INFLATE : Z := AddrU.f_inflate.
Definition FL_A_ZW      : Z := (addr! (AddrU.f_updatewindow + 0x6c)).
Definition FL_A_ZB      : Z := (addr! (AddrU.f_updatewindow + 0x70)).
Definition FL_IFR       : Z := 464.
Definition FL_ZWD       : Z := 320.

Definition IRANGES (q : iptrs) : Prop :=
  0 <= ip_p q /\ ip_p q + FL_ISTATE_N <= 2 ^ 63 /\ 0 <= ip_w q /\ ip_w q + FL_WIN_N <= 2 ^ 63.

Definition FL_IREP (m : word -> option byte) (q : iptrs) (s : inflate_state) : Prop :=
  ISREP6 m (ip_p q) (ip_strm q) (ip_w q) s /\ HEAD <= is_mode s <= SYNC /\ IRANGES q.

Definition FL_MSGA : Z -> Z := msg6_addr.
Lemma FL_MSGA_null : FL_MSGA MSG_NULL = 0.
Proof. reflexivity. Qed.

Definition LXS4 (s : inflate_state) : Prop :=
  (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s)) \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))    
  /\ ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23)    
  /\ live_mode (is_mode s)
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ (is_flags s = -1 /\ is_wrap s = 0)
      \/ ((is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))    
  /\ (is_havedict s = 0 \/ is_havedict s = 1)                              
  /\ bk_ok (is_mode s) (is_back s)
  /\ (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).    

Definition FL_ISAFE (s : inflate_state) (zc : ZCall) (f : Z) : Prop :=    
  UIc s /\ zcall_ok zc /\ LXS4 s /\ - 1 <= zs_msg (zc_strm zc) <= 27 /\ 0 <= f <= 6.                               
End FXG.
