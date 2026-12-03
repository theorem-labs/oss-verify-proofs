(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateCopyOutcomeAU DriverAstrInflateCopyStateAU DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateNewExitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU SAU_A23_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=InflateCopyBodyA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateCopySourceA InflateCopyNativeA InflateCopyStateA InflateCopyOutcomeA DriverAstrInflateNewExitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InitCallerFrames14A ArmFrameKitSA AFpZoneSAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
Module K:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Theorem call {rc:runConstT} resv : C.IC23_stmt resv LR HP AI DriverAstrInflateCopyStateAU.granted DriverAstrInflateCopyStateAU.pending.
Proof.
 intros F FB R d0 d s m sv idx hn z st pv q t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
  (ctx & top & fake & len & res) (before & c & p & A & LA & LBL & er & HA & lo & mid & -> & inv & origin & arena & handles & target & blocks & src & fp & df & fk & out & fresh)
  (room & gz & budget & di) qr f0.
 set (G:=arm_ctxA F FB). set (head:=(p,A,128)::LA). set (q:=A+16). set (sp:=ac_s1 F).
 pose proof src as (_ & _ & _ & hn_rng & _). pose proof ctx as (_ & _ & depth & height & ceil & _).
 pose proof room as ((_ & ticks & _) & _);pose proof (mf_alloc_nA _ _ _ budget) as allocation.
 unfold ARM_TICKS_MAX in ticks. pose proof top as top';unfold SAU_DS_FRAME in top'. unfold ARM_STACK_A in depth.
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site. pose proof inv as (_ & _ & _ & _ & _ & heap & _).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopySourceA.get G R before d s m c p A LA LBL HA idx hn z st pv heap (proj1 origin) handles target blocks src)) as sl.
 eapply K.implMDA_mono.
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyNativeA.run resv F FB R before d s m c p A LA LBL HA er idx hn z st pv);
    first [exact ctx|exact top|exact fp|exact res|exact (proj1 (proj1 (DriverAstrSerializationFrameAU.opened _ _ _ _ _ _ _ _ _ _ _ _) inv))|exact (proj1 origin)|exact handles|exact target|exact blocks|exact src|exact di|exact f0|exact fresh|reflexivity|lia].
 - intros [[os rv] d'] s' R' ms' native. cbn [fst snd].
   pose proof (DriverAstrInflateCopyOutcomeAU.close G p A HA R s m before d c LA LBL er sp hn z st (wz SAU23_RET_IC) (wz (ac_gp F)) (wz RATP_A) (wz(ac_sp F)) (wz sp)
    (wz FB) (wz(shadow_of FB)) (wz FB) (wz 2) (wz q) (wz pv) s8 s9 s10 s11 os rv d' s' R' ms'
    sl site inv origin arena handles target blocks ltac:(change (ac_lo F<=ac_s1 F<=ac_sp F);lia) di ltac:(lia) native) as finished.
   destruct native as (_ & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & nb & nl & -> & good & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & range & branch).
   destruct finished as (grow & okay & mf & above & kept & result);cbn [ms_mem MS] in *.
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.keep F FB R d s m mx c head LBL er lo mid sv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA) ctx top fake len inv above
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken AI G _ _ m mx kept ltac:(tauto)) df fk) as (df' & fk' & pres).
   assert (previous:MemInvAc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA) HP AI G R d s m c) by (apply MemInvAc_iff;now exists head,LBL,er).
   assert (fp':fpA F R') by (change (fpA G R');eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact previous|exact grow|exact fp]).
   assert (out':rw_cells psegsAUS mx (ac_s1 F+112) [C8(wz hn)]) by (apply above;[unfold sp;lia|change (ac_s1 F+112+8<=2^47);lia|exact out]).
   rewrite (MState.ret_pc_even SAU23_RET_IC) by (vm_compute;intuition congruence).
   split;[exact grow|]. exists fc',mx. split;[do 16 eexists;reflexivity|]. split;[exact good|]. split;[exact range|]. split;[exact pres|].
   split;[exact (conj room (conj gz (conj (mf_transA 21 2 d0 d d' budget mf ltac:(lia) ltac:(lia)) okay)))|].
   destruct os as [dst|].
   + destruct result as (ok & n & ls & final). split;[exact ok|]. exists c,n,lo,mid;split;[apply MemInvAc_iff;now exists head,(ls++LBL),er|].
     exact (conj fp' (conj df' (conj fk' (conj out' (conj qr hn_rng))))).
   + destruct result as (bad & final). split;[exact bad|]. exists (wz hn),c. split;[exact fp'|]. split.
     * apply (DriverAstrInflateNewExitAU.fixed_closed F FB HA);apply MemInvAc_iff;now exists head,LBL,er.
     * exact (conj (conj (ex_intro _ lo (ex_intro _ mid df')) out') fk').
Qed.
