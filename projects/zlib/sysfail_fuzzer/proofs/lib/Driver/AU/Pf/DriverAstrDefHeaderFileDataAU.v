(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderByteDriverAU DriverAstrDefHeaderCrcAU DriverAstrDefHeaderScalarAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderByteDriverAU DriverAstrDefHeaderScalarAU DriverAstrDefHeaderCrcAU
 DefHeaderLayoutA HeaderRangesA DefHeaderBufferFlagsA DefHeaderStringBuffersA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Data.
Context {rc:runConstT}.
Variables (F:actxA)(r:DefHeaderModel.ready)(key:aptrA)(hb:Z)(text:bool)(time:Z)(os xf:N)(crc:bool).
Let sp:=ac_s1 F. Let node:=(key,hb-16,96).
Definition slots m := DriverAstrDefHeaderScalarAU.saved F m /\ DriverAstrDefHeaderByteDriverAU.saved_mark F r m /\
 rw_cells psegsAUS m (sp+DriverAstrDefHeaderCrcAU.shadow_slot) [C8(wz(shadow_of(hb+68)))] /\ rw_cells psegsAUS m (sp+80) [C8(wz(hb+32))].
Definition preserves_stack_cells (m mx:mem) := forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w].
Definition layout ex ep np cp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderLayoutA.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os)
 ep (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderBufferFlagsA.size ex) np cp (Z.b2z crc).
Definition ready pre m ex nm cm ep np cp :=
 rw_cells psegsAUS m hb (layout ex ep np cp) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderRangesA.a8A_bufsA (pre++[node]) node m ex nm cm ep np cp /\
 (forall bs,nm=Some bs -> In 0 bs) /\ (forall bs,cm=Some bs -> In 0 bs) /\ slots m.
Lemma preserve_slots m mx : slots m -> preserves_stack_cells m mx -> slots mx.
Proof.
 intros (pin & mark & shadow & extra) same. split;[first [exact I|exact (same 88 _ ltac:(lia) pin)]|].
 split;[first [exact I|exact (same 72 _ ltac:(lia) mark)]|]. split;[apply same;[unfold DriverAstrDefHeaderCrcAU.shadow_slot;lia|exact shadow]|apply same;[lia|exact extra]].
Qed.
Lemma transport pre m mx ex nm cm ep np cp : ready pre m ex nm cm ep np cp -> preserves_stack_cells m mx ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderStringBuffersA.keeps (pre++[node]) m mx -> ready pre mx ex nm cm ep np cp.
Proof.
 intros (fields & (qe & qn & qc & eq & e & n & c) & nz & cz & stack) loc keep.
 split.
 - apply (keep node);[apply in_or_app;right;now left|change (hb-16<=hb);lia|change (hb+80<=hb-16+96);lia|exact fields].
 - split;[|exact (conj nz (conj cz (preserve_slots _ _ stack loc)))]. exists qe,qn,qc. split;[exact eq|].
   split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderStringBuffersA.move;[exact keep|rewrite eq;intros b h;apply in_or_app;right;apply in_or_app;right;apply in_or_app;now left|exact e]|].
   split;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderStringBuffersA.move;[exact keep|rewrite eq;intros b h;apply in_or_app;right;apply in_or_app;now left|exact n
     |exact keep|rewrite eq;intros b h;apply in_or_app;now left|exact c].
Qed.
End Data.
