(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerBodyA SerializerWritesA SerializerRegionA SerializerRangesA SerializerOutputA SerializerPreparedA SerializerLocalsA SerializerWordA SerializerDigestA StructuredStateA StructuredLayoutA DescriptorQueryA DescriptorStepsA DescriptorInlineA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require EntryKitA A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DescriptorStream ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_serbytes.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Opaque Z.to_nat.
Module B:=SerializerBodyA.
Module G:=SerializerRegionA.
Module W:=SerializerWritesA.
Module D:=SerializerRangesA.
Module L:=StructuredLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerCallerA SerializerContractA SerializerInvokeA SerializerDispatchA StructuredReturnA DescriptorEntryA DescriptorStageA DescriptorPresenceA DescriptorTailA DescriptorFinishA SA_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameEntSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_fd_raw_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflatePrefixA InflatePrefixA StreamViewA StreamCleanA StreamLocalsA StreamStageA NativeStreamHeaderA StreamQueriesA StreamAfterA StreamWindowCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZSerPub.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_serkitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dbStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2 DeflateApi2.
Definition kind (df:bool):=if df then K_DEF else K_INF.
Definition stream (df:bool):=if df then SA_ser_callS.ser_def_streamfSA ZSerDI.zser_defS else SA_ser_callS.ser_inf_streamfSA ZSerDI.zser_infS.
Theorem streams {rc:runConstT} (df:bool) : SA_ser_callS.ser_stmtSA LR HP AI (kind df) (stream df).
Proof.
 unfold SA_ser_callS.ser_stmtSA;intros until m. intros CTX FP MC DI PS SH II SL SF SP GP TP RA A0 A1 A2 A3 FC.
 destruct df;destruct o as [bytes|bytes|z zs|z zs|g|fd];cbn [stream SA_ser_callS.ser_def_streamfSA SA_ser_callS.ser_inf_streamfSA] in SF;try discriminate;injection SF as <-.
 all: subst sp gp tp a0 a1 a2 a3;apply MemInvAc_iff in MC;destruct MC as (LA & LBL & errv & MO).
 all: pose proof MO as (_ & _ & _ & _ & _ & H0 & LR0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RT & _ & _ & _ & [GS0 _] & _).
 all: pose proof (proj1 CTX) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & _).
 all: pose proof (ArmFrameEntSA.lb_ablk_LBa AI _ _ _ F LA LBL m H0 FKA) as BK;pose proof FP as (_ & _ & RI & _).
 all: set (sav:=ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);set (LB:=LBa F LA LBL) in *.
 all: cbn [kind] in *;eapply SerializerInvokeA.invoke;[exact CTX|exact FP|exact MO|];intros until y31;intros PF SHC.
 all: pose proof PF as [PL HE KP WM MI ST CZ UZ REC WR TA SV].
 all: pose proof (D.ranges F K SPE LB live fk loc sp CTX PL RNG FP) as (RF & RQ & _ & RS).
 all: pose proof (L.locate F K SPE LB live fk loc sp CTX PL) as GE.
 all: eapply SerializerDispatchA.valid;[unfold K_DEF,K_INF;lia|exact MI|exact RI|];intros aa ab ac.
 all: set (body:=B.state F RNG (psa_m st) LB live m sav fk loc sp).
 all: assert (B0:body [] md) by
   (eapply (B.start F K SPE RNG (psa_m st) LB live m sav fk loc sp CTX FP);[exact PF|exact PS|exact SH|eapply SerializerContractA.clean_dictionary;[exact CTX|exact MO|exact KP]]).
 all: assert (ORIG:StreamCleanA.original m md) by (eapply StreamCleanA.entry;[exact CTX|exact KP]).
 1: destruct (StreamViewA.from_deflate F m d (pws c) LA LBL i z zs n LR0 II SL) as (mp & ha & OBJ & REP & MSG & SRC & POS & AL);
   eapply DeflatePrefixA.begin_ with (K:=K)(SPE:=SPE)(st:=psa_m st)(LB:=LB)(live:=live)(m0:=m)(sav:=sav);
     [exact CTX|exact FP|exact BK|reflexivity|exact GE|exact RF|exact RQ|exact RS|exact H0|exact RT|exact B0|exact ORIG|].
 2: destruct (StreamViewA.from_inflate F m d (pws c) LA LBL i z zs n LR0 II SL) as (mp & ha & OBJ & REP & MSG & SRC & POS & AL);
   eapply InflatePrefixA.begin_ with (K:=K)(SPE:=SPE)(st:=psa_m st)(LB:=LB)(live:=live)(m0:=m)(sav:=sav);
     [exact CTX|exact FP|exact BK|reflexivity|exact GE|exact RF|exact RQ|exact RS|exact H0|exact RT|exact B0|exact ORIG|].
 all: intros mt z0 z1 z2 c0 c1 c2 c3 c4 c5 c6 c7 z3 BD LOC CL.
 1: assert (CUR:StreamStageA.stage F RNG (psa_m st) LB live m sav fk loc sp true ([68]++ser_u32 (bv_swrap 32 (n mod 2^64+0))) 0 0 0 mt)
      by (split;[exact BD|split;[exact CL|unfold DeflatePrefixA.locals in LOC;unfold StreamLocalsA.live,StreamLocalsA.cell4;tauto]]).
 2: assert (CUR:StreamStageA.stage F RNG (psa_m st) LB live m sav fk loc sp false ([73]++ser_u32 (bv_swrap 32 (n mod 2^64+0))) 0 0 0 mt)
      by (split;[exact BD|split;[exact CL|unfold InflatePrefixA.locals in LOC;unfold StreamLocalsA.live,StreamLocalsA.cell4;tauto]]).
 1: eapply evtF_cut;[eapply NativeStreamHeaderA.run with (K:=K)(SPE:=SPE)(st:=psa_m st)(LB:=LB)(live:=live)(m0:=m)(sav:=sav)(df:=true)(p:=0)(b:=0)(n:=0)(z:=z)(mp:=mp);first [exact CUR|eassumption|reflexivity]|].
 2: eapply evtF_cut;[eapply NativeStreamHeaderA.run with (K:=K)(SPE:=SPE)(st:=psa_m st)(LB:=LB)(live:=live)(m0:=m)(sav:=sav)(df:=false)(p:=0)(b:=0)(n:=0)(z:=z)(mp:=mp);first [exact CUR|eassumption|reflexivity]|].
 all: intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mx & -> & NEXT).
 1: eapply evtF_cut;[eapply StreamQueriesA.deflate with (K:=K)(SPE:=SPE)(d:=d)(st:=st)(c:=c)(LA:=LA)(LBL:=LBL)(errv:=errv)(m0:=m)(sav:=sav)(live:=live)(fk:=fk)(loc:=loc)(sp:=sp)(slot:=i)(z:=z)(hn:=n)(ds:=zs);first [exact NEXT|eassumption|reflexivity]|].
 2: eapply evtF_cut;[eapply StreamQueriesA.inflate with (K:=K)(SPE:=SPE)(d:=d)(st:=st)(c:=c)(LA:=LA)(LBL:=LBL)(errv:=errv)(m0:=m)(sav:=sav)(live:=live)(fk:=fk)(loc:=loc)(sp:=sp)(slot:=i)(z:=z)(hn:=n)(ist:=zs);first [exact NEXT|eassumption|reflexivity]|].
 all: intros my ENT;eapply evtF_cut.
 1: eapply StreamAfterA.deflate with (K:=K)(SPE:=SPE)(d:=d)(st:=st)(c:=c)(LA:=LA)(LBL:=LBL)(errv:=errv)(m0:=m)(sav:=sav)(live:=live)(fk:=fk)(loc:=loc)(sp:=sp)(slot:=i)(z:=z)(hn:=n)(zs:=zs);first [exact ENT|eassumption|reflexivity].
 2: eapply StreamAfterA.inflate with (K:=K)(SPE:=SPE)(d:=d)(st:=st)(c:=c)(LA:=LA)(LBL:=LBL)(errv:=errv)(m0:=m)(sav:=sav)(live:=live)(fk:=fk)(loc:=loc)(sp:=sp)(slot:=i)(z:=z)(hn:=n)(zs:=zs);first [exact ENT|eassumption|reflexivity].
 all: intros ? OUT.
 all: destruct OUT as (out1 & out2 & out5 & out6 & out7 & out9 & out11 & out12 & out13 & out14 & out15 & out16 & out17 & out19 & out20 & out21 & out22 & out23 & out24 & out25 & out28 & out29 & out30 & out31 & outfc & outm & -> & OUTFC & MEM).
 all: unfold ZSerDI.zser_defS,ZSerDI.zser_infS,ZSerPub.ser_def_pub,ZSerPub.ser_inf_pub,ZSerPub.ser_zhead,DslState.ser_tag.
 all: rewrite U_serkitSU.ld_loSU in MEM;repeat rewrite app_assoc in MEM|-*.
 all: eapply StructuredReturnA.leave;[exact CTX|exact FP|exact MO|exact MEM|exact OUTFC].
Qed.
Definition inflate {rc:runConstT}:=streams false.
Definition deflate {rc:runConstT}:=streams true.
