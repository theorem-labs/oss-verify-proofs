(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefQueryBoundAU DriverAstrDefQueryPendingAU DriverAstrDefQueryScopeAU DriverAstrDefQueryStageAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrQueryPostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA SA_A11_walk_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require QueryWalkA QueryPostA DeflatePrimeBodyA PrimeSlotA DefQueryScopeA DefQueryPendingA DefQueryBoundA DefQueryStageA SA_A11_walk_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dbStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require compressBound_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A11_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateApi2 ZIface DeflateState.
Module W:=QueryWalkA.
Module Q:=DeflatePrimeBodyA.
Module FPZ:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Local Open Scope Z_scope.
Section Found.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation sp:=(ac_s1 F).
#[local] Abbreviation final:=(DriverAstrQueryPostAU.final F FB R0 d0 m0 sv).
Variables (R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(hw:word)(i:N)(n:Z)(z:ZIface.zstrm)(ds:DeflateState.deflate_state)(pv slen prc pend bits:Z).
Variables (t0 t1 t2 a3 a4 a5 a6 a7 s9 s10 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let wb:=n mod 256-64.
Let bound:=A_dbStmt.dboundA (d_t d) ds slen.
Let cb:=Deflate.compressBound_m slen.
Let line:=SU_A11_lib.query_line11 wb slen bound cb pend bits prc.
Let code:=if prc =? 0 then 0 else 1.
Theorem found : Q.ctx09 resv F FB sv -> DriverAstrDefQueryScopeAU.frame F FB R d s m c sv hw (wz 0) (wz 0) ->
  FPZ.fpk (ac_L F) R0 R -> presFA AI G (winArmSAU F FB) m0 m -> Q.room09 d0 21 d -> d_pc d<=d_fe d -> d_out_bytes d+239<2^63 ->
  Q.src09 d c i n z ds pv hw -> DeflateApi2.deflatePending14_m ds=(prc,pend,bits) -> 0<=slen<2^20 -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (bindD (znote psa_so set_so_psa line) (fun _=>retD code) d) s final
  (W.state F FB m t0 t1 t2 a3 a4 a5 a6 a7 (wz (FB+512)) (wz pv) (wz slen) s9 s10 t3 t4 t5 t6 fr fc (wz (FB+496)) (wz SA11_RET_PEND) (wz pv) (wz (FB+496)) (wz (FB+512)) (wz AddrAUS.f_deflatePending)).
Proof.
 intros ctx old grow pres room pc space (pos & -> & small & nr & slot & ptr) model sl f0.
 pose proof ctx as (ok & top & fake & _). pose proof ok as (align & low & depth & height & ceil & _ & _ & htop & _).
 pose proof old as (fp & inv & _). pose proof fp as (stack & _). pose proof room as (_ & _ & mf & di).
 pose proof (@ATOP_lo rc). unfold ARM_STACK_A,SAU_DS_FRAME in depth,top.
 pose proof (PrimeSlotA.pending _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) inv)) small slot model) as (rc0 & _).
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut.
 { eapply (DriverAstrDefQueryPendingAU.run resv F FB R d0 d s m c sv (wz n) (wz 0) (wz 0) i z ds n pv (wz (FB+496)) SA11_RET_PEND prc pend bits);
    first [assumption|vm_compute;intuition congruence]. }
 intros ms1 (pb & bb & fc1 & m1 & (r1 & j5 & j6 & j7 & j11 & j12 & j13 & j14 & j15 & j16 & j17 & j28 & j29 & j30 & j31 & fr1 & ->) & f1 & pr1 & frame1 & _).
 pose proof frame1 as (_ & inv1 & (_ & wordcell) & _). pose proof inv1 as (la & lb & er & mo).
 pose proof mo as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
 unfold arm_regsSAU. eapply (SA_A11_walk_2.sa11_s3 _ _ sp n);[lia|lia|Z.div_mod_to_equations;lia|exact nr|exact mi|apply ASegKitA.c8_cb8S;exact wordcell|eapply rng_sub';[exact stack|lia]|].
 unfold arm_regsSAU in *. rewrite <-ptr at 1. eapply ExecF.evtF_cut.
 { eapply (DriverAstrDefQueryBoundAU.call resv F FB R d s m1 c sv (wz n) (wz pend) (wz bits) i n z ds slen SA11_RET_BOUND);
    first [assumption|lia|vm_compute;intuition congruence]. }
 intros ms2 (br & fc2 & m2 & (r2 & k5 & k6 & k7 & k11 & k12 & k13 & k14 & k15 & k16 & k17 & k28 & k29 & k30 & k31 & fr2 & ->) & f2 & frame2 & pr2).
 unfold arm_regsSAU. eapply SA_A11_walk_2.sa11_s4. eapply compressBound_siteSA_proof.compressBound_siteSA;[exact sl|].
 intros v11 v12 v13. rewrite (ret_pc_even SA11_RET_CB) by (vm_compute;intuition congruence). apply ExecF.evtF_done.
 eapply (DriverAstrDefQueryStageAU.stage resv F FB R0 d0 m0 sv R d s m2 c (wz n) wb slen bound cb pend bits prc);
   first [assumption|idtac].
 - eapply ASpPresSAU.presFA_trans;[exact pres|]. eapply ASpPresSAU.presFA_trans;[exact pr1|exact pr2].
 - unfold wb. pose proof (Z.mod_pos_bound n 256 ltac:(lia));lia.
 - unfold cb. pose proof (proj2 (SU_A11_lib.compressBound_small slen sl));lia.
 - change (prc=0) in rc0;lia.
Qed.
End Found.
