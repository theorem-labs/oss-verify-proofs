(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFdHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PendingVictimA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FdHandleAU.
Local Open Scope Z_scope.

Section Slot.
 Context {rc:runConstT}.
 Variable AI: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
 Lemma separation fd F R st m d ps LA LBL :
  FD_BASE<=fd<FD_BASE+NFD -> dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep m d ps LA LBL ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R st (LBa F LA LBL) m -> DriverAstrFdHandleAU.separate fd (d_h d) ps.
 Proof.
  intros FR DI [(table & LR) buffer] HEAP j J LIVE NONFD.
  assert (HIGH:forall b, In b (LA++LBL) -> fd+1<ab3_addr b).
  { intros [[p a] n] INS. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p a n HEAP
      (In_LBa_l F LA LBL _ (in_or_app _ _ _ (or_intror INS)))) as (_ & (AB & _) & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ AB) as (IMG & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in IMG.
    unfold FD_BASE,NFD in FR. change (fd+1<a);lia. }
  assert (ARENA:forall pv n,in_lib_arenaA LA pv n -> pv<>fd+1).
  { intros pv n (b & IN & EQ & SZ). apply pay_arenaA_sub, In_lib_arenaA in IN.
    specialize (HIGH b (in_or_app _ _ _ (or_introl IN))). lia. }
  pose proof LR as (_ & (_ & SLOTS) & _).
  pose proof (SLOTS j J) as (_ & _ & DATA).
  destruct (h_p (nth j (d_h d) h_empty)) as [[b|b|z ds|z iz|g|f]|] eqn:E;try contradiction.
  - exact (ARENA _ _ (proj2 (proj2 DATA))).
  - exact (ARENA _ _ (proj2 (proj2 DATA))).
  - exact (ARENA _ _ (proj1 DATA)).
  - exact (ARENA _ _ (proj1 DATA)).
  - assert (EZ:h_p(nthN (N.of_nat j) (d_h d) h_empty)=Some (ZO_gz g)) by (rewrite nthN_nth,Nat2N.id;exact E).
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PendingVictimA.slot_gzip m d _ _ _ table _ _ LR DI EZ)) as [H|(b & IN & EQ & SZ)].
    + rewrite nthN_nth,Nat2N.id in H. exact (ARENA _ _ H).
    + rewrite nthN_nth,Nat2N.id in EQ. specialize (HIGH b (in_or_app _ _ _ (or_intror IN))). lia.
  - exfalso;apply NONFD;eauto.
 Qed.
 Lemma at_site fd F R d s m c :
  FD_BASE<=fd<FD_BASE+NFD -> dinv d -> MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep hpA AI F R d s m c ->
  MemInvAc (DriverAstrFdHandleAU.pending fd) hpA AI F R d s m c.
 Proof.
  intros FR DI (la & lb & er & v & m1 & w & c1 & sc & heap & rep & rest).
  exists la,lb,er. do 6 (split; [eassumption|]). split;[split;[exact rep|eapply separation;eassumption]|exact rest].
 Qed.
End Slot.
