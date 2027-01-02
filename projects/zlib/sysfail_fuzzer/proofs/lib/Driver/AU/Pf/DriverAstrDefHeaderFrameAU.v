(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SpillFrameAU ArmFrameKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Writes.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(R:footprint)(d:DS)(s:PStateA)(m mx:mem)(c:vmc)(p:aptrA)(hb:Z)
 (pre tail lb:list(aptrA*Z*Z))(er:word)(lo mid:list BvBase.byte)(sv:list word).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F.
Lemma keep : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 MemInvAo LR HP AI G R d s m c (pre++(p,hb-16,96)::tail) lb er ->
 dframeA F FB lo mid sv m -> dfkA FB m ->
 munch [(hb,hb+80);(sp+64,sp+96)] m mx -> wmono psegsAUS m mx ->
 (exists lo',dframeA F FB lo' mid sv mx) /\ dfkA FB mx /\ presFA AI G (winArmSAU F FB) m mx.
Proof.
 intros ctx top fake opened df fk mu mono. pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof opened as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderHeapA.geometry G R s m p hb pre tail lb heap) as (_ & htop & _).
 pose proof ctx as (_ & floor & depth & _). unfold sp,SAU_DS_FRAME,ARM_STACK_A in *. pose proof (@ATOP_lo rc);unfold ATOP_MIN in *.
 assert (stk:Frame.stk psegsAUS mx (ac_lo F) (ac_sp F)) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA;[exact stack|lia|exact mono]).
 destruct (FreeFrameBand.stack_bytes psegsAUS mx _ _ (ac_s1 F) 96 stk ltac:(lia) ltac:(lia)) as (lo' & free).
 assert (pr:presFA AI G (winVA G) m mx).
 { eapply (presF_armA AI G R s _ _ m mx _ [(hb,hb+80)] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderHeapA.focus G R s m p hb pre tail lb heap) site mu mono).
   - apply warmA_cons_scr;[now left|]. apply warmA_cons_stk;[change (ac_lo F+4096<=ac_s1 F+64);lia|change (ac_s1 F+96<=ac_sp F);lia|apply warmA_nil].
   - intros iv [<-|[]]. exists (p,hb-16,96);split;[now left|change (hb-16+16<=hb /\ hb<=hb+80 /\ hb+80<=hb-16+96);lia]. }
 split.
 - exists lo';eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.dframeA_respillSA;[exact df|exact mu| |exact free].
   cbn [disjoint_from];split;[right;lia|split;[right;lia|exact I]].
 - split.
   + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.dfkA_presSA AI F FB);
       [exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c _ _ er ctx opened))
       |exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake)))|exact fk|exact pr].
   + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken;[exact pr|intros x inside;right;exact inside].
Qed.
End Writes.
