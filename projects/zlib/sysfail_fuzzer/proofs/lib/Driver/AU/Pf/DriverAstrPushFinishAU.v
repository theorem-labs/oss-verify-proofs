(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushKeepEntryAU DriverAstrPushRestoreAU DriverAstrPushArmAU PushClearA SAU_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA AFpZoneSAU SpillFrameAU DriverRuntimeKitA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Entry:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushKeepEntryAU. Module Clear:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushClearA.
Module K:=Clear.K. Module Branch:=Clear.Branch. Module C:=K.C. Module M:=Entry.M. Module Mark:=Entry.Mark. Module Zone:=Entry.Message.Zone.
Lemma spills F FB lo mid sv m mx pv : length sv=13%nat -> dframeA F FB lo mid sv m -> dframeA F FB lo mid sv mx ->
 Clear.spills F pv m -> Clear.spills F pv mx.
Proof.
 intros len old now (s0 & s8 & s24 & s32 & p8 & p24 & p32);unfold Clear.spills;cbn zeta.
 repeat (split;[eapply K.saved_word;[exact len|exact old|exact now|lia|eassumption]|]).
 eapply K.saved_word;[exact len|exact old|exact now|lia|exact p32].
Qed.
Section Finish.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z)) (R0 R:footprint) (d0 d:DS) (m0 m:mem)
 (s:PStateA) (c:vmc) (lo mid:list BvBase.byte) (pv:Z) (cap fl:N) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let v:=V_A F. Let count:=Z.of_N cap. Let flush:=M.Arm.def_flushes fl.
Let produced:=zlength (zr_output zr). Let code:=zr_rc zr.
Theorem complete k dx sx Rx mx :
 B.ctx13 resv F FB sv -> fpA G R -> MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> Clear.spills F pv m ->
 -2^31<=code<2^31 -> 0<=k<=49 -> mfSA k d0 d -> Zone.fpk (ac_L F) R0 R -> presFA AI G (winArmSAU F FB) m0 m ->
 Entry.post F FB sv R d m lo mid pv  fl zr (tt,dx) sx Rx mx ->
 evtFA psegsAUS Rx (DriverAstrPushArmAU.returned F FB R0 d0 m0 sv (M.result zr,dx) sx Rx) mx.
Proof.
 intros context fp closed frame dfk saved signed bound before growth prior (grown & ordinary & cx & tracked).
 pose proof context as (ctx & top & fake & length & reserve).
 destruct ordinary as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & buf & cv & machine & round & initial & real & preserved & progress & valid).
 rewrite machine in tracked|-*. cbn [ms_mem snd] in tracked.
 destruct (DriverAstrPushRestoreAU.clear F FB Rx dx sx buf cx sv lo mid pv ctx top fake length valid tracked real) as (ready & below & final_inv & final_frame & final_pres).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc AI LR HP G R Rx R d s m c site closed grown fp) as fpx.
 pose proof fpx as (stack & _). pose proof ctx as (_ & floor & depth & height & ceiling & _ & _ & layout & _).
 assert (lower:ATOP<=sp /\ ac_lo F<=sp /\ sp+120<2^47 /\ sp+120<=ac_sp F) by (unfold sp,ARM_STACK_A,SAU_DS_FRAME in *;lia).
 rewrite MState.ret_pc_even by (vm_compute;easy).

 eapply (Clear.run F FB Rx buf pv code ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz flush) (wz v) (wz produced) (wz Mark.Flag.Guard.output_page) t3 t4 t5 t6 fr fc);
 [exact ready|lia|lia|lia|exact (C.minvc_meminv23 LR HP AI _ _ _ _ _ _ initial)|
  eapply ExecF.rng_sub;[exact stack|change (ac_lo F<=sp);lia|change (sp+120<=ac_lo F+(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F)-ac_lo F));unfold SAU_DS_FRAME in top;lia]|
  exact (spills F FB lo mid sv m buf pv length frame real saved)|].
 intros arg b2 b3 b4 b5. eapply Branch.run;[exact signed| |].
 - intros fl' range. destruct final_inv as (L & LL & er & opened).
   apply (Branch.D.Table.selected G Rx (K.cleared pv buf) fl');[exact range|exact fpx| |];
   unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto.
 - intros ix u0 u1 u2. apply ExecF.evtF_done. unfold DriverAstrPushArmAU.returned. split;[eapply Zone.fpk_trans;eassumption|].
   assert (kept_all:presFA AI G (winVA G) m (K.cleared pv buf)) by (eapply C.presFA_trans23;[exact preserved|exact final_pres]).
   destruct closed as (la & lbl & err & opened).
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.dfkA_presSA AI F FB m (K.cleared pv buf)
     (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c la lbl err ctx opened))
     (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake))) dfk kept_all) as final_fk.
   unfold Branch.done. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_exitSA.
   + exact round.
   + change (0<=Branch.result code<=2). unfold Branch.result. destruct ((code=?0)||(code=?1))%bool;lia.
   + exists cx;exact final_inv.
   + exact final_frame.
   + exact final_fk.
   + eapply C.presFA_trans23;[exact prior|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact kept_all]. intros a hit;now right.
   + eapply C.mf_arm_frame23 with (k:=k+15);[eapply mf_transA;[exact before|exact progress|lia|lia]|lia].
Qed.
End Finish.
