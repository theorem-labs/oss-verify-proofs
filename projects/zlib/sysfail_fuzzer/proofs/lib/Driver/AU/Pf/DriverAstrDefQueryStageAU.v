(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefQueryCalleeFrameAU DriverAstrDefQueryNoteAU DriverAstrDefQueryRepairAU DriverAstrDefQueryScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrQueryPostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA SA_A11_walk_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require QueryWalkA QueryPostA DeflatePrimeBodyA DefQueryScopeA DefQueryPairA DefQueryNoteA DefQueryRepairA DefQueryCalleeFrameA SA_A11_walk_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpPresSAU ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone ABytes ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A11_lib.
Module W:=QueryWalkA.
Module Q:=DeflatePrimeBodyA.
Module A:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Import ListNotations.
Local Open Scope Z_scope.
Section Stage.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation sp:=(ac_s1 F).
#[local] Abbreviation final:=(DriverAstrQueryPostAU.final F FB R0 d0 m0 sv).
Variables (R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(hw:word)(wb slen bound cb pend bits prc:Z).
Variables (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let line:=SU_A11_lib.query_line11 wb slen bound cb pend bits prc.
Let code:=if prc =? 0 then 0 else 1.
Theorem stage : Q.ctx09 resv F FB sv -> DriverAstrDefQueryScopeAU.frame F FB R d s m c sv hw (wz pend) (wz bits) ->
  A.fpk (ac_L F) R0 R -> presFA AI G (winArmSAU F FB) m0 m -> mfSA 21 d0 d -> d_pc d<=d_fe d -> d_out_bytes d+239<2^63 ->
 -2^31<=wb<2^31 -> 0<=slen<2^20 -> 0<=bound<2^64 -> 0<=cb<2^64 -> 0<=pend<2^31 -> 0<=bits<2^31 -> -2^31<=prc<2^31 -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (bindD (znote psa_so set_so_psa line) (fun _=>retD code) d) s final
  (W.state F FB m t0 t1 t2 a3 a4 a5 a6 a7 (wz (FB+512)) (wz bound) (wz slen) (wz prc) (wz wb) t3 t4 t5 t6 fr fc (wz (FB+496)) ra (wz cb) a1 a2 (wz SA11_RET_CB)).
Proof.
 intros ctx old grow pres mf pc room wbr slr br cr pr bi rr f0. pose proof ctx as (ok & top & fake & len & reserve).
 pose proof old as (fp & inv & hn & rest & (gap & xp & xg & xq) & sh).
 pose proof inv as (la & lb & er & mo).
 pose proof mo as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & reg & _).
 pose proof ok as (align & low & depth & height & ceil & _ & _ & htop & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake) as (_ & fl & fh & _). change (FB+1024<=ATOP) in fh.
 pose proof (FrameAlignment.AU.arm_frame_aligned DriverAstrRepAU.rep HP F FB R d s m c inv) as fa.
 pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc). unfold ARM_STACK_A,SAU_DS_FRAME in depth,top.
 pose proof (ArmLocalKitSA.arm_slot_rngA DriverAstrRepAU.rep HP AI F FB R d s m c 496 20 62 3 DefQueryPairA.span_ok fp inv) as (rngloc & _).
 pose proof fp as (stkr & _ & img & _).
 change (stk psegsAUS m (ac_lo F) (ac_sp F)) in reg.
 destruct (stk_split psegsAUS m (ac_lo F) (sp-8) (ac_sp F) reg ltac:(lia)) as [stack _].
 destruct (stk_carve psegsAUS m _ _ 8 stack ltac:(change (ac_lo F<=sp-8-8);lia)) as (_ & bytes & slot).
 replace (sp-8-Z.of_nat 8) with (sp-16) in slot by lia.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.c8_of_CB m (sp-16) bytes slot) as (prev & cell & _).
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
 unfold W.state,arm_regsSAU. eapply (SA_A11_walk_2.sa11_s5 _ _ sp FB pend bits prev);
  [lia|lia|Z.div_mod_to_equations;lia|lia|lia|Z.div_mod_to_equations;lia|left;lia|lia|lia|exact mi|exact xp|exact xq|exact cell|
    eapply rng_sub';[exact rngloc|lia]|eapply rng_sub';[exact rngloc|lia]|eapply rng_sub';[exact stkr|lia]|exact img|].
 intros m1 mu wm mi1 saved p1 q1.
 assert (wide:munch [(sp-16,sp)] m m1) by (intros a ha;apply mu;clear - ha;cbn [outside] in *;intuition lia).
 destruct (DriverAstrDefQueryRepairAU.restore F FB R d s m c ok top fake inv pc 16 m1 ltac:(lia) wide wm mi1) as [inv1 keep].
 apply evtF_done. eapply (DriverAstrDefQueryNoteAU.call resv F FB R0 d0 m0 sv R d s m1 c hw wb slen bound cb pend bits prc);
   first [assumption|idtac].
 - eapply (DriverAstrDefQueryCalleeFrameAU.vm_after resv);[exact ctx|exact old|exact fp|exact inv1|exact keep|].
   intros a arange. apply wide. rewrite Mem.wa_unsigned by lia. cbn [outside];intuition lia.
 - eapply ASpPresSAU.presFA_trans;[exact pres|]. eapply ASpPresSAU.presFA_weaken;[exact keep|]. intros a h;now right.
Qed.
End Stage.
