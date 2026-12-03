(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A18_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibLawsGlueA LibLawsSlotOpenA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Definition rep := mem -> DS -> list Z -> list (aptrA*Z*Z) -> list (aptrA*Z*Z) -> Prop.
Definition record hb pe pn pc me mn mc := [C8(wz hb);C8(wz pe);C8(wz pn);C8(wz pc);C4(wz me);C4(wz mn);C4(wz mc);C4(wz 0)].
Definition complete {rc:runConstT} (P:rep) (d:DS) hb pe pn pc me mn mc hid :=
 forall m mx dx ps la lb, P m dx ps la lb -> d_h dx=d_h d -> d_t dx=d_t d -> d_blocks dx=d_blocks d ->
 d_arena dx=d_arena d -> LibLawsSlotOpenA.heap_atA AI m la lb ->
 rw_cells psegsAS mx AddrAS.d_ihdr (record hb pe pn pc me mn mc) ->
 munch [(AddrAS.d_ihdr,AddrAS.d_ihdr+48)] m mx -> wmono psegsAS m mx ->
 LR mx (sd_t dx (zt_set_ihdr (d_t dx) hid)) ps la lb.
Definition filed {rc:runConstT} F FB R (d:DS) s (m:mem) sv hn hb pe pn pc me mn mc hid :=
 exists (P:rep) (c:vmc),
 LibLawsGlueA.LR_FRAME_lawA P /\ LibLawsGlueA.LR_VM_lawA P /\
 (forall m d ps la lb,P m d ps la lb -> LR m d ps la lb) /\ complete P d hb pe pn pc me mn mc hid /\
 0<=me<2^32 /\ 0<=mn<2^32 /\ 0<=mc<2^32 /\
 fpA F R /\ MemInvAc P HP AI (arm_ctxA F FB) R d s m c /\ SA_A18_proof.frame18 F FB sv (wz pn) (wz pe) (wz hn) m /\ dfkA FB m.
Lemma forget {rc:runConstT} (P:rep) F R (d:DS) s m c :
 (forall m d ps la lb,P m d ps la lb -> LR m d ps la lb) ->
 MemInvAc P HP AI F R d s m c -> MemInvAc LR HP AI F R d s m c.
Proof.
 intros cast inv. destruct (proj1 (A_minvA.MemInvAc_iff P HP AI _ _ _ _ _ _) inv) as (la & lb & er & inv0).
 apply (proj2 (A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _)). exists la,lb,er.
 destruct inv0 as (v & rel & wf & ch & scr & heap & lib & rest). unfold A_minvA.MemInvAo.
 exact (conj v (conj rel (conj wf (conj ch (conj scr (conj heap (conj (cast _ _ _ _ _ lib) rest))))))).
Qed.
