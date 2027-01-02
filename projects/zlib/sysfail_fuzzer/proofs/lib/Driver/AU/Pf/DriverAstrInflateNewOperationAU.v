(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewStateAU DriverAstrInflateNewExitAU DriverAstrInflateNewFlagAU DriverAstrInputAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateNewWidthA DriverAstrInputAU RealOutFrameAU DriverAstrInflateNewFlagAU DriverAstrInflateNewExitAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateNewStateA SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfChoicesA A_wantinfWA A_zallocA LocalCursorA ProgramInputA DriverOperationsA DriverCloseSiteA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewOperands.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module B:=DriverAstrInflateNewFlagAU. Module O:=DeflateNewOperands. Module E:=DriverAstrInflateNewExitAU.
Lemma wb_two c data :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wantinfWA.wiA_wb c data=SA_A15_lib.nwbSA (u8_val c data) (u8_val (set_pc c (u8_pc c)) data).
Proof.
 unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wantinfWA.wiA_wb,SA_A15_lib.nwbSA.
 set (mode:=u8_val (set_pc c (u8_pc c)) data mod 5).
 assert (m:mode=0 \/ mode=1 \/ mode=2 \/ mode=3 \/ mode=4) by (unfold mode;pose proof (Z.mod_pos_bound (u8_val (set_pc c (u8_pc c)) data) 5 ltac:(lia));lia).
 destruct m as [->|[->|[->|[->| ->]]]];reflexivity.
Qed.
Theorem operation_14 {rc:runConstT} resv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv -> DriverAstrOperationsAU.operation resv 14%N.
Proof.
 intro close. unfold DriverAstrOperationsAU.operation,arm_stmtSAUx.
 intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ctx top fake fp (c & inv) len df fk di room _ reserve -> -> f0 _ _ kit.
 match goal with |- implMDA _ _ _ _ ?ms => change (implMDA R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfChoicesA.draws (B.model resv) d) s (E.result F FB R d m sv) ms) end.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available LR HP AI F FB R d s m c ctx top fake fp inv (proj2 room)) as
  (vat & payload & mi & pre & stk & depth & high & apart & pend & plen & shb & shv & shp & vr & pr & img & sr & ir & vf & vs & pf & ps & rel & wf).
 set (data:=to_bytes (d_prog d)) in *. set (c1:=set_pc c (u8_pc c)).
 set (c2:=set_pc c1 (u8_pc c1)). set (p:=mv_pc c2).
 set (base:=u8_val c data). set (mode:=u8_val c1 data).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfChoicesA.two HP _ _ d c rel wf) as read. rewrite wb_two in read.
 change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfChoicesA.read2 d=(SA_A15_lib.nwbSA base mode,sd_pc d p)) in read.

 apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfChoicesA.run (B.model resv) R d s _ _ _ _ read).
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. unfold arm_regsSAU.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateNewWidthA.first.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.open_frame F FB sv m ltac:(now exists lo,mid)) as (hw & junk & padding & _ & word & _).
 eapply ExecF.evtF_cut.
 - eapply (DriverAstrInputAU.read false F FB R d s m c sv hw);first [assumption|now exists lo,mid|exact (proj2 room)].
 - intros ms (r1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m1 & -> & pc1 & br & inv1 & drv1 & fk1 & w1 & pr1).
   cbn [DriverAstrInputAU.cursor DriverAstrInputAU.value] in *;fold c1 in inv1. fold base in br. fold base.
   replace (MState.ret_pc(wz(addr! (AddrAUS.f_dsl_step+0xaa8)))) with (wz(addr! (AddrAUS.f_dsl_step+0xaa8))) by (apply bv_eq;vm_compute;reflexivity).
   eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateNewWidthA.second;[exact br|].
   eapply ExecF.evtF_cut.
   + eapply (DriverAstrInputAU.read false F FB R (sd_pc d (u8_pc c)) s m1 c1 sv hw);first [assumption|exact (proj2 room)].
   + intros ms (r2 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & mx & -> & pc2 & mr & inv2 & (lo2 & mid2 & df2) & fk2 & w2 & pr2).
     cbn [DriverAstrInputAU.cursor DriverAstrInputAU.value] in *;fold c2 in inv2. fold mode in mr. fold mode.
     replace (MState.ret_pc(wz(addr! (AddrAUS.f_dsl_step+0xab4)))) with (wz(addr! (AddrAUS.f_dsl_step+0xab4))) by (apply bv_eq;vm_compute;reflexivity).
     eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateNewWidthA.flag;[exact mr|]. intros y z. apply ExecF.evtF_done.
     change (d_pc d<=u8_pc c<=d_fe d) in pc1. change (u8_pc c<=p<=d_fe d) in pc2.
     destruct (DriverAstrDeflateNewStateAU.advance d p di ltac:(lia)) as (valid & mf).
     assert (hist:E.history F FB R d m 0 R (sd_pc d p) mx) by
       (split;[apply E.P.fpk_refl|];split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact pr1|exact pr2]|exact mf]).
     eapply (B.run resv F FB R d (sd_pc d p) s m mx c2 lo2 mid2 sv base mode false);
       first [exact close|exact ctx|exact top|exact fake|exact len|exact reserve|exact room|exact kit|exact hist|exact valid|exact fp|exact inv2|exact df2|exact fk2|exact f0|exact br|exact mr|discriminate].
Qed.
