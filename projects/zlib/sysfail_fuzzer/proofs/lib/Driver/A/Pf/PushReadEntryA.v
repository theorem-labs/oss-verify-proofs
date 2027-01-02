(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PushSelectA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PushSelectA.
Import ListNotations.
Open Scope Z_scope.
Definition capacity_return := (addr! (AddrAS.f_dsl_step + 0x1c48)).
Section Capacity.
Context {rc : runConstT}.
Lemma enter (Q:machine_state->Prop) (R:footprint) (m:mem) (fr:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtFA psegsAS R Q
    (MS (mkR (wz capacity_return) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11 x12 x13 x14 x15 x16 x17
         x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       fr (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)) ->
  evtFA psegsAS R Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       fr (wz PushSelectA.staged) fc None m (seg_rom psegsAS)).
Proof. intros next. unfold PushSelectA.staged,capacity_return in *. do 3 zstep. exact next. Qed.
End Capacity.
