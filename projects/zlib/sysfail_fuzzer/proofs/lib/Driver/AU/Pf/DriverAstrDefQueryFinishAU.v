(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefQueryScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrQueryPostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require QueryWalkA QueryPostA DeflatePrimeBodyA DefQueryScopeA SA_A11_walk_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
Module W:=QueryWalkA.
Module Q:=DeflatePrimeBodyA.
Module A:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Local Open Scope Z_scope.
Section Tail.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation final:=(DriverAstrQueryPostAU.final F FB R0 d0 m0 sv).
Variables (R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(hw p q:word).
Variables (code k:Z)(ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Theorem finish : Q.ctx09 resv F FB sv -> DriverAstrDefQueryScopeAU.frame F FB R d s m c sv hw p q -> A.fpk (ac_L F) R0 R ->
 presFA AI G (winArmSAU F FB) m0 m -> frm0 fc -> 0<=code<=2 -> 0<=k<=64 -> mfSA k d0 d ->
 evtF psegsAUS R (final (code,d) s R)
  (W.state F FB m t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc (wz code) ra a0 a1 a2 (wz SA_A11_walk_1.SA11_TAIL)).
Proof.
 intros ctx old grow pre f0 limit budget mf.
 destruct (DriverAstrDefQueryScopeAU.close_scope resv F FB R d s m c sv hw p q ctx old) as (b1 & b2 & sh0 & sh1 & mi & r1 & r2 & w1 & w2 & edit).
 eapply SA_A11_walk_1.sa11_tail_stores;first [exact sh0|exact sh1|exact mi|exact r1|exact r2|exact w1|exact w2|idtac].
 intros m1 mu wm mi1 c1 c2. destruct (edit m1 mu wm mi1 c1 c2) as ((fp & inv & ((lo & mid & df) & cell) & fk) & pr).
 apply evtF_done. eapply (DriverAstrQueryPostAU.done F FB R0 d0 m0 sv k code d s R m1 lo mid);
  first [exact limit|exact budget|exact grow|exact f0|eexists;exact inv|exact df|exact fk|eapply ASpPresSAU.presFA_trans;[exact pre|exact pr]|exact mf].
Qed.
End Tail.
