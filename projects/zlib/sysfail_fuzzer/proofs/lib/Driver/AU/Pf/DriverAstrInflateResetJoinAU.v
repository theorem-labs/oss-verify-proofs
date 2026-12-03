(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateResetNoteAU DriverAstrInputAU DriverAstrResetEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA InflateResetLabelsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetBaseAU DriverAstrInflateResetNoteAU InflateResetWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=InflateResetBaseAU.
Definition line which w v:=DslBytes.s "inf_reset which="%string ++ udecN which ++ DslBytes.s " wb="%string ++ sdecZ w
 ++ DslBytes.s " rc="%string ++ sdecZ v ++ DslZlib.nl.
Definition Result:Type:=(inflate_state*zstrm*Z*Z*Z)%type.
Section Result.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word)(slot:N)(which:N)(pv:Z).
Definition ready (r:Result*DS)(s:PStateA)(R:footprint)(ms:machine_state):=
 let '(((((st,z),v),w),n),raw):=r in
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R /\ exists m c hw a0 s8 fc,
 Q.ret15 F FB (wz (Z.of_N which)) JOIN a0 (wz pv) (wz w) s8 (wz v) (wz SHB) (wz(V_A F)) fc m ms /\
 frm0 fc /\ Q.st15c DriverAstrRepAU.rep HP AI F FB R (Q.hrefile15 raw slot n z st) s m c sv hw /\
 presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m /\ Q.room15 d0 23 (Q.hrefile15 raw slot n z st) /\
 -2^31<=w<2^31 /\ -2^31<=v<2^31.
Definition final (r:Z*DS)(s:PStateA)(R:footprint)(ms:machine_state):=
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R /\ arm_postSAU DriverAstrRepAU.rep HP AI F FB 15%N d0 m0 sv (wz(ac_gp F)) (wz RATP_A) r s R ms.
Lemma tail resv st z v w n raw s R ms :
 Q.ctx15 resv F FB sv -> (which<2)%N -> ready ((st,z,v,w,n),raw) s R ms ->
 implMDA R (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore slot DslZlib.K_INF (ZO_inf z st) n)
 (fun _:unit=>bindD (Q.mNT15 (line which w v)) (fun _:unit=>retD (ZArmsD.rc_okZ v))) raw) s final ms.
Proof.
 intros ctx bits (grow & m & c & hw & a0 & s8 & fc & ret & f0 & state & kept & room & wr & vr).
 destruct ret as (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->).
 eapply (B.implMDA_pure13 R _ (fun d:DS=>(tt,Q.hrefile15 d slot n z st)));[intros;reflexivity|]. cbn [fst snd].
 apply B.implMDA_prefix13;unfold arm_regsSAU;eapply InflateResetWalkAU.note;apply ExecF.evtF_done.
 eapply B.implMDA_bindD13.
 { eapply (DriverAstrInflateResetNoteAU.note resv F FB R d0 _ s m c sv hw (line which w v) which w v);
   [exact ctx|exact state|exact room|exact f0|exact bits|exact wr|exact vr|reflexivity]. }
 intros [] d' s' R' ms' (grow' & a0' & fc' & m' & hw' & ret & f0' & state' & pr & room').
 destruct ret as (ra' & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & ->).
 apply (B.implMDA_run13 R' _ (fun d:DS=>(ZArmsD.rc_okZ v,d)));[intros;reflexivity|].
 unfold arm_regsSAU;eapply InflateResetWalkAU.finish;[exact vr|]. apply ExecF.evtF_done. 
 eapply (B.post13 DriverAstrRepAU.rep HP AI F FB R0 R' d0 d' s' m0 m' sv hw' _ _ (ZArmsD.rc_okZ v) 24);
 [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ grow grow')|exact state'|exact f0'|exact (B.rc_okZ_range13 v)
  |exact (B.presFA_trans13 AI _ _ _ _ _ kept pr)|exact room'|lia].
Qed.
End Result.
