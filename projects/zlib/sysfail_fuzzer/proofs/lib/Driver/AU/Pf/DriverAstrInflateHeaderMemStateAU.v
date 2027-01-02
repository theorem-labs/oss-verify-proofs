(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFieldsAU DriverAstrInflateHeaderWritesAU DriverAstrSerializationFrameAU HeaderMemStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderWritesAU DriverAstrInflateHeaderFieldsAU DefHeaderEditMemoryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AcquireCloseA LibRepAP LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Store.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (s:PStateA) (m mx:mem) (p:aptrA) (hb:Z) (pre tail lb:list(aptrA*Z*Z)).
Let G:=arm_ctxA F FB.
Local Notation b:=(p,hb-16,96).
Let LA:=pre++b::tail.
Definition bare (_:mem) (_:DS) (_:list Z) (_ _:list(aptrA*Z*Z)) := True.
Hypotheses (ctx:actx_okA F)(top:ac_sp F=ac_s1 F+SAU_DS_FRAME)(site:actx_siteA G)
 (mu:munch (DriverAstrInflateHeaderFieldsAU.writes F hb) m mx)(mono:wmono psegsAUS m mx)(valid:mem_inv psegsAUS mx).
Lemma reopen (d:DS) c er : MemInvAo LR HP AI G R d s m c LA lb er -> (4<=length tail)%nat ->
 MemInvAo bare HP AI G R d s mx c LA lb er.
Proof.
 intros strengthened size. apply DriverAstrSerializationFrameAU.opened in strengthened as [ordinary _].
 exact (HeaderMemStateA.reopen F FB R s m mx p hb pre tail lb ctx top site mu mono valid d c er ordinary size).
Qed.
End Store.
