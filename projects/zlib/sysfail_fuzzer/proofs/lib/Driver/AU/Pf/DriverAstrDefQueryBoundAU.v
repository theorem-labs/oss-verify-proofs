(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBound Require ReadBoundCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefQueryCalleeFrameAU DriverAstrDefQueryRepairAU DriverAstrDefQueryScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefQueryScopeA DefQueryCalleeFrameA DefQueryAccessA DefQueryRepairA StreamObjectsAU DeflatePrimeBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ShadowKitA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA A_dbStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState ZIface.
Import ListNotations.
Open Scope Z_scope.
Module Q:=DeflatePrimeBodyA.
Section Call.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Variables (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (sv:list word) (hw p q:word).
Variables (idx:N) (n:Z) (z:ZIface.zstrm) (ds:DeflateState.deflate_state) (slen ret:Z).
Variables (rcw t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation sp:=(ac_s1 F).
Let pv:=nthN idx (pws c) 0.
Let v:=A_dbStmt.dboundA (d_t d) ds slen.
Definition result ms := 0<=v<2^64 /\ exists fc1 m1,
 Q.ret09 F FB rcw ret (wz v) s6 s7 s8 s9 s10 s11 fc1 m1 ms /\
 frm0 fc1 /\ DriverAstrDefQueryScopeAU.frame F FB R d s m1 c sv hw p q /\ presFA AI G (winArmSAU F FB) m m1.
Theorem call : Q.ctx09 resv F FB sv -> DriverAstrDefQueryScopeAU.frame F FB R d s m c sv hw p q ->
  d_pc d<=d_fe d -> 0<=slen<2^32 -> (idx<16)%N ->
  nthN idx (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=n|} ->
  0<=ret<2^64 -> bv_unsigned (wz ret) mod 2=0 -> frm0 fc ->
  evtF psegsAUS R result (MS (arm_regsSAU F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz slen)
   a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_deflateBound) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx old pc sr hi slot ret_ok aligned f0. pose proof ctx as (ok & top & fake & len & reserve). pose proof old as (fp & inv & _).
 pose proof inv as (la & lb & er & mo).
 pose proof mo as (_ & _ & _ & _ & _ & heap & lib & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & reg & _ & rt & sh & _).
 destruct (StreamObjectsAU.deflate G m d (pws c) la lb idx z n (proj1 lib) hi ds slot) as (ha & obj & rep & tree & nul).
 pose proof ok as (align & low & depth & height & ceil & _ & _ & htop & _).
 pose proof fp as (stkr & _ & img & imgsh & _). pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
 unfold ARM_STACK_A,SAU_DS_FRAME in top,depth.
 assert (lit:bv_unsigned (wz sp)=sp) by (apply MState.unsigned_lit;lia).
 assert (range:rng R (bv_unsigned (wz sp)-16) 16) by (rewrite lit;eapply rng_sub';[exact stkr|lia]).
 destruct (DefQueryAccessA.deflate G R (psa_m s) m pv (sp-16) la lb (d_blocks d) heap obj ltac:(lia) ds (wz sp) 16 img imgsh range) as [apart fits].
 assert (inc:forall blk, In blk la -> In (to_ablock blk) (LBa G la lb)).
 { intros blk a. apply In_LBa_l,in_or_app;right;apply in_or_app;now left. }
 unfold arm_regsSAU;eapply evtF_mono.
 { eapply (ReadBoundCombined.lower R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) lb) ha la (d_t d) m fr fc) with (lo:=sp-16)(z:=z)(ds:=ds);
    [exact rep|exact tree|exact nul| |exact apart|exact fits| | |exact sr].
   - unfold ZdStmtA.zd_preA. rewrite lit. change (stk psegsAUS m (ac_lo F) (ac_sp F)) in reg.
     destruct (stk_split psegsAUS m (ac_lo F) (sp-16) (ac_sp F) reg ltac:(lia)) as [_ r1].
     destruct (stk_split psegsAUS m (sp-16) sp (ac_sp F) r1 ltac:(lia)) as [stack _].
     change (shz0 psegsAUS m (ac_sp F-ARM_STACK_A) ARM_STACK_A) in sh.
     split;[exact mi|]. split;[exact rt|]. split;[exact stack|]. split;[change (sp-16+16<=sp);lia|].
     split;[unfold ATOP_MIN in *;lia|]. split;[change (17594333495296<=sp-16);unfold ATOP_MIN in *;lia|].
     split;[lia|]. split;[Z.div_mod_to_equations;lia|]. split.
     + unfold stk_shz0,A_dbStmt.BOUND_STACK_A. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub;[| | | | |exact sh];unfold ARM_STACK_A;lia.
     + split;assumption.
   - intros b incb. exact (DefQueryAccessA.slice G R (psa_m s) m la lb heap b (inc b incb)).
   - intros b incb. left. exact (DefQueryAccessA.below G R (psa_m s) m (sp-16) la lb heap ltac:(lia) b (inc b incb)). }
 intros ms (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fc1 & m1 & -> & fc0 & bnd & moved & mono & mi1 & _).
 change (munch [(sp-16,bv_unsigned (wz sp))] m m1) in moved. rewrite lit in moved.
 destruct (DriverAstrDefQueryRepairAU.restore F FB R d s m c ok top fake inv pc 16 m1 ltac:(lia) moved mono mi1) as (inv1 & pr).
 split;[exact bnd|]. exists fc1,m1. split.
 - unfold Q.ret09. rewrite (ret_pc_even ret) by (first [exact ret_ok|rewrite unsigned_lit in aligned by lia;exact aligned|lia]).
   do 16 eexists;reflexivity.
 - split;[exact fc0|]. split.
   + eapply (DriverAstrDefQueryCalleeFrameAU.vm_after resv);[exact ctx|exact old|exact fp|exact inv1|exact pr|].
     intros a arange. apply moved. rewrite Mem.wa_unsigned by lia. cbn [outside];intuition lia.
   + eapply ASpPresSAU.presFA_weaken;[exact pr|]. intros a inside;now right.
Qed.
End Call.
