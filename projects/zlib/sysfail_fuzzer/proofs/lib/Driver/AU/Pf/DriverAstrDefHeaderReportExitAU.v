(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderReportFrameAU DriverAstrDefHeaderReportNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderReportFrameAU DriverAstrDefHeaderReportNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A04_walk3 SA_A05_proof_3 ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A08_T.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Exit.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0 R:footprint)(d0 d:DS)(s:PStateA)(m0 m:mem)(c:vmc)(sv:list word)(hw:word).
Variables (hb wb xl nm cm hc rw code:Z).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let line:=SU_A08_T.dheader_line8T wb xl nm cm hc rw code.
Let cx:=U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line)).
Lemma finish dx sx Rx ms :
 B.ctx13 resv F FB sv -> B.st13c LR HP AI F FB R d s m c sv hw ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 presFA AI G (winArmSAU F FB) m0 m -> B.room13 d0 21 d -> -2^31<=code<2^31 ->
 DriverAstrDefHeaderReportNoteAU.post F FB R d m c wb xl nm cm hc rw code (wz(ac_sp F)) (wz sp)
  (wz FB) (wz(shadow_of FB)) (wz FB) (wz(hb+68)) (wz(hb+40)) (wz code) (wz hb) (wz(V_A F)) (wz SHB) (wz(hb+56))
  (tt,dx) sx Rx ms ->
 evtFA psegsAUS Rx (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv (ZArmsD.rc_okZ code,dx) sx Rx) ms.
Proof.
 intros ctx old grow prior room rc_range report. pose proof ctx as (ok & top & fake & len & reserve).
 pose proof old as (fp & inv & _). pose proof room as (base & gz & mf & di).
 destruct report as (grown & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & mx & -> & f0 & result & current & keep & writes & mono & same).
 cbn [snd] in result,current. fold line cx in result,current.
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
 assert (fpx:fpA F Rx) by (change (fpA G Rx);eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact inv|exact grown|exact fp]).
 destruct (DriverAstrDefHeaderReportFrameAU.public F FB R d s m mx c sv hw ok top fake len old Rx dx sx cx fpx current keep)
  as (ready & preserved).
 { intros a bounds. split;[apply same;unfold sp in *;lia|apply mono]. }
 pose proof (SU_A08_T.dheader_line8T_len wb xl nm cm hc rw code) as line_size.
 assert (bytes:d_out_bytes d+239<2^63).
 { pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf) as out.
   pose proof base as ((_ & _ & amount) & _). unfold ARM_OUT_MAX,ARM_NOTES_MAX in *;lia. }
 assert (room':B.room13 d0 22 dx).
 { rewrite result. split;[exact base|]. split;[exact gz|]. split.
   - eapply (ArmKitPA.mf_transA 21 1 _ d);[exact mf| |lia|lia].
     apply SA_A05_proof_3.tune_mf_note05;[exact (proj2 line_size)|exact (ModelFrameA.mf_pcfeA _ _ _ mf)].
   - apply ModelFrameA.vnote_dA_dinvA;[exact (proj2 line_size)|exact bytes|exact di]. }
 unfold DriverAstrDefHeaderReportNoteAU.returned,SAU_DEPI. rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
 do 4 zstep. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
 rewrite (SA_A04_walk3.snez_rc4A code rc_range).
 replace (ac_s1 F-16+16) with (ac_s1 F) by lia. apply ExecF.evtF_done. eapply (B.post13 LR HP AI F FB R0 Rx d0 dx sx m0 mx sv hw _ _ (ZArmsD.rc_okZ code) 22).
 - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact grow|exact grown].
 - now exists cx.
 - exact f0.
 - apply B.rc_okZ_range13.
 - eapply B.presFA_trans13;[exact prior|exact preserved].
 - exact room'.
 - lia.
Qed.
End Exit.
