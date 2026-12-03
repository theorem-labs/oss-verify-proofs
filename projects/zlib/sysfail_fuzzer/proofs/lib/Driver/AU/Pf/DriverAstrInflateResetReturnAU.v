(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateResetHsetAU DriverAstrInflateResetJoinAU DriverAstrInflateResetResultAU DriverAstrInputAU DriverAstrResetEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA InflateResetLabelsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetBaseAU DriverAstrInflateResetJoinAU InflateResetWalkAU DriverAstrInflateResetResultAU DriverAstrInflateResetHsetAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=InflateResetBaseAU. Module J:=DriverAstrInflateResetJoinAU.
Module G:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Lemma old_range n : -2^31<=DslZlib.WB_OF n<2^31.
Proof. unfold DslZlib.WB_OF,DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
 pose proof (Z.mod_pos_bound n (2^8) ltac:(lia));lia. Qed.
Section Return.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0 R:footprint)(d0 d:DS)(s:PStateA)(m0 m:mem)(c:vmc)(sv:list word)
 (hw:word)(idx:N)(n:Z)(z:zstrm)(st:inflate_state)(pv:Z).
Let oldw:=DslZlib.WB_OF n.
Variables (ctx:Q.ctx15 resv F FB sv)(state:Q.st15c DriverAstrRepAU.rep HP AI F FB R d s m c sv hw)(room:Q.room15 d0 21 d)
 (src:Q.src15 d c idx n z st pv hw)(grow:G.fpk (ac_L F) R0 R)(keep:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m).
Variables (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32)(f0:frm0 fc).
Definition ordinary:=bindD (Q.mIR15 resv z st)
 (fun r:inflate_state*zstrm*Z=>let '(st',z',v):=r in retD(st',z',v,oldw,n)).
Lemma plain :
 implMDA R (ordinary d) s (J.ready F FB R0 d0 m0 sv idx 0 pv)
 (MS (arm_regsSAU F FB (wz 0) (wz IR) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) a1 a2 a3 a4 a5 a6 a7
   (wz pv) (wz oldw) s8 s9 (wz SHB) (wz(V_A F)) t3 t4 t5 t6) fr (wz AddrAUS.f_inflateReset) fc None m (seg_rom psegsAUS)).
Proof.
 unfold ordinary;eapply B.implMDA_bindD13.
 { eapply (DriverAstrInflateResetResultAU.reset resv F FB R d0 d s m c sv hw idx n z st pv);
   [exact ctx|exact state|exact room|exact f0|exact src]. }
 intros [[st' z'] v] raw s' R' ms' (grow' & fc' & m' & c' & ret & f0' & vr & state' & pr & room').
 destruct ret as (ra' & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & ->).
 apply (B.implMDA_run13 R' _ (fun d:DS=>((st',z',v,oldw,n),d)));[intros;reflexivity|].
 unfold arm_regsSAU;eapply InflateResetWalkAU.reset_join;apply ExecF.evtF_done.
 split;[exact (G.fpk_trans _ _ _ _ grow grow')|]. exists m',c',(wz n),(wz v),s8,fc';split.
 - unfold Q.ret15;do 16 eexists;reflexivity.
 - exact (conj f0' (conj state' (conj (B.presFA_trans13 AI _ _ _ _ _ keep pr) (conj room' (conj (old_range n) vr))))).
Qed.
Definition changed w:=bindD (Q.mIR2_15 resv z st w)
 (fun r:inflate_state*zstrm*Z=>let '(st',z',v):=r in
 if v=?0 then retD(st',z',v,w,w+64) else retD(st',z',v,oldw,n)).
Lemma alternate w : -15<=w<=47 ->
 implMDA R (changed w d) s (J.ready F FB R0 d0 m0 sv idx 1 pv)
 (MS (arm_regsSAU F FB (wz 1) (wz IR2) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz w) a2 a3 a4 a5 a6 a7
   (wz pv) (wz oldw) (wz w) s9 (wz SHB) (wz(V_A F)) t3 t4 t5 t6) fr (wz AddrAUS.f_inflateReset2) fc None m (seg_rom psegsAUS)).
Proof.
 intros wb. unfold changed;eapply B.implMDA_bindD13.
 { eapply (DriverAstrInflateResetResultAU.reset2 resv F FB R d0 d s m c sv hw idx n z st pv);[exact ctx|exact state|exact room|exact f0|exact src|exact wb]. }
 intros [[st' z'] v] raw s' R' ms' (grow' & fc' & m' & c' & ret & f0' & vr & state' & ptr & pr & room').
 destruct ret as (ra' & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & ->).
 apply B.implMDA_prefix13;unfold arm_regsSAU;cbn [fst snd] in *.
 eapply InflateResetWalkAU.after_reset2;[exact vr| |].
 - intros nz;apply ExecF.evtF_done. rewrite (proj2 (Z.eqb_neq v 0) nz).
   apply (B.implMDA_run13 R' _ (fun d:DS=>((st',z',v,oldw,n),d)));[intros;reflexivity|].
   apply ExecF.evtF_done. split;[exact (G.fpk_trans _ _ _ _ grow grow')|].
   exists m',c',(wz n),(wz v),(wz w),fc';split;[unfold Q.ret15;do 16 eexists;reflexivity|].
   exact (conj f0' (conj state' (conj (B.presFA_trans13 AI _ _ _ _ _ keep pr) (conj room' (conj (old_range n) vr))))).
 - intros ->. pose proof src as (_ & _ & small & _). eapply ExecF.evtF_cut.
   { eapply (DriverAstrInflateResetHsetAU.call resv F FB R' d0 raw s' m' c' sv (wz n) idx n z' st' pv w oldw);
     [exact ctx|exact state'|exact room'|exact small|exact ptr|lia]. }
   intros ms (mj & aj & ret & (cj & statej) & prj & roomj).
   destruct ret as (rj & j0 & j1 & j2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & j3 & j4 & j5 & j6 & frj & ->).
   unfold arm_regsSAU;eapply InflateResetWalkAU.filed;apply ExecF.evtF_done.
   apply (B.implMDA_run13 R' _ (fun d:DS=>((st',z',0,w,w+64),d)));[intros;reflexivity|].
   apply ExecF.evtF_done. split;[exact (G.fpk_trans _ _ _ _ grow grow')|].
   exists mj,cj,(wz n),aj,(wz w),fc';split;[unfold Q.ret15;do 16 eexists;reflexivity|].
   split;[exact f0'|]. split;[exact statej|]. split;[exact (B.presFA_trans13 AI _ _ _ _ _ (B.presFA_trans13 AI _ _ _ _ _ keep pr) prj)|].
   split;[exact roomj|]. split;[lia|exact vr].
Qed.
End Return.
