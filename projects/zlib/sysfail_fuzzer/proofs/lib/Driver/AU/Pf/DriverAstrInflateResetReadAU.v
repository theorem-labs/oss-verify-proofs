(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInputAU DriverAstrResetEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetBaseAU InflatePrimeBodyA ArmInputAU PrimeInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=InflateResetBaseAU.
Section Read.
Context {rc:runConstT}.
Variables (resv:list(Z*Z)) (F:actxA)(FB:Z)(R:footprint)(d0 d:DS)(s:PStateA)(m:mem)(c:vmc)(sv:list word)
 (hw rcw:word)(ret:Z)(t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(FR:bvmap 5 word)(fc:bv 32).
Let pc:=u8_pc c. Let v:=u8_val c (to_bytes (d_prog d)). Let after:=sd_pc d pc. Let cell:=VmCells.set_pc c pc.
Definition post (count:N) (r:N*DS) (s':PStateA)(R':footprint)(ms':machine_state) :=
 R'=R /\ s'=s /\ fst r=(Z.to_N v mod count)%N /\ snd r=after /\ 0<=v<256 /\
 exists m',Q.ret15 F FB rcw ret (wz v) s6 s7 s8 s9 s10 s11 fc m' ms' /\ Q.st15c DriverAstrRepAU.rep HP AI F FB R after s m' cell sv hw /\
 presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\ Q.room15 d0 21 after.
Lemma choice count : Q.ctx15 resv F FB sv -> Q.st15c DriverAstrRepAU.rep HP AI F FB R d s m c sv hw -> Q.room15 d0 21 d -> frm0 fc ->
 0<=ret<2^64 -> ret mod 2=0 -> count<>0%N ->
 implMDA R (DslPrimD.dsl_choice count d) s (post count)
 (MS (arm_regsSAU F FB rcw (wz ret) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(V_A F)) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
 FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)).
Proof.
 intros (ok & top & bk & len & reserve) (fp & inv & (df & hn) & fk) rm f0 rr even nz.
 pose proof rm as ((_ & pos) & gz & mf & di). assert (live:0<zlength(d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ mf);exact pos).
 pose proof inv as (la & lb & er & vat & rel & wf & _).
 destruct (SA_A05_proof_2.cursor8_model05 HP _ _ d c rel wf) as (model & valid). change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d=(v,after)) in model.
 apply (B.implMDA_run13 R (DslPrimD.dsl_choice count) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.choiceDA count));[intros;apply InflatePrimeBodyA.dsl_choice_run19|].
 unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.choiceDA. rewrite model. unfold arm_regsSAU. eapply ExecF.evtF_mono.
 - eapply (DriverAstrInputAU.read false F FB R d s m c sv hw);[exact ok|exact top|exact bk|exact fp|exact len|exact inv|exact df|exact fk|exact hn|exact live].
 - intros ms (r1 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & m' & -> & pbound & vbound & inv' & df' & fk' & hn' & pres).
   unfold post;cbn [fst snd]. rewrite (proj2 (N.eqb_neq count 0) nz). repeat (split;[reflexivity|]);split;[exact vbound|]. exists m';split.
   + unfold Q.ret15. rewrite (MState.ret_pc_even ret) by lia. do 16 eexists;reflexivity.
   + split;[exact (conj fp (conj inv' (conj (conj df' hn') fk')))|]. split;[exact pres|].
     eapply PrimeInputAU.room_pc;[exact rm|exact pbound|exact (di_wf _ di)].
Qed.
End Read.
