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
Theorem descriptor {rc:runConstT} : SA_ser_callS.ser_stmtSA LR HP AI K_FD (SA_ser_callS.ser_fd_streamfSA ZSerS.ser_fdS).
Proof.
 unfold SA_ser_callS.ser_stmtSA;intros until m. intros CTX FP MC DI PS SH II SL SF SP GP TP RA A0 A1 A2 A3 FC.
 destruct o;cbn [SA_ser_callS.ser_fd_streamfSA] in SF;try discriminate;injection SF as <-.
 subst sp gp tp a0 a1 a2 a3. apply MemInvAc_iff in MC;destruct MC as (LA & LBL & errv & MO).
 pose proof MO as (_ & _ & _ & _ & _ & H0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RT & _).
 pose proof (proj1 CTX) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & _).
 pose proof (ArmFrameEntSA.lb_ablk_LBa AI _ _ _ F LA LBL m H0 FKA) as BK. pose proof FP as (_ & _ & RI & _).
 change K_FD with 6 in *. set (sav:=ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11). set (LB:=LBa F LA LBL) in *.
 eapply SerializerInvokeA.invoke;[exact CTX|exact FP|exact MO|]. intros until y31. intros PF SHC.
 pose proof PF as [PL HE KP WM MI ST CZ UZ REC WR TA SV].
 pose proof (D.ranges F K SPE LB live fk loc sp CTX PL RNG FP) as (RF & RQ & _ & RS).
 pose proof (L.locate F K SPE LB live fk loc sp CTX PL) as GE.
 eapply SerializerDispatchA.valid;[lia|exact MI|exact RI|]. intros aa ab ac.
 set (body:=B.state F RNG (psa_m st) LB live m sav fk loc sp).
 assert (B0:body [] md).
 { eapply (B.start F K SPE RNG (psa_m st) LB live m sav fk loc sp CTX FP);[exact PF|exact PS|exact SH|eapply SerializerContractA.clean_dictionary;[exact CTX|exact MO|exact KP]]. }
 set (sy:=zt_sys(d_t d)). set (fd0:=ZSerS.zsers_i32 n).
 assert (SYS:forall mx,body [] mx -> TrampSysStmtSA.sys_cells mx sy) by
   (intros mx [[_ _ keep _ _ _ _ _ _ _ _ _] _ _ _];eapply SerializerCallerA.system;[exact CTX|exact MO|exact keep]).
 eapply evtF_cut with (P:=DescriptorTailA.done F RNG (psa_m st) LB live m sav fk loc sp (wz (ac_gp F)) FR fc (ZSerS.ser_fdS (d_t d) n)).
 - destruct (ser_fd_raw_SU.fd_info_cases sy fd0) as [MODEL|(off & fl & cx & MODEL)].
   all: eapply DescriptorEntryA.enter with (K:=K)(SPE:=SPE)(st:=psa_m st)(m0:=m)(sav:=sav)(r:=_)(sy:=sy);
     [exact CTX|exact FP|exact BK|reflexivity|exact GE|exact RF|exact RQ|exact RS|exact SYS|exact B0|exact MODEL|].
   all: intros until v6;intros BB DATA; eapply DescriptorStageA.tag with (K:=K)(SPE:=SPE)(st:=psa_m st)(LB:=LB)(live:=live)(m0:=m)(sav:=sav);[exact CTX|exact FP|exact BK|reflexivity|exact GE|exact RS|exact H0|exact RT|exact BB|exact DATA|].
   all: intros mw w0 w1 w2 c0 c1 c2 c3 c4 c5 c6 c7 w3 READY.
   + eapply DescriptorPresenceA.emit with (K:=K)(SPE:=SPE)(st:=psa_m st)(LB:=LB)(live:=live)(m0:=m)(sav:=sav)(opened:=false);[exact CTX|exact FP|exact BK|reflexivity|exact GE|exact RS|exact READY|].
     intros mx1 e0 e1 e2 e3 e4 e5 e6 e7 [BN _]. apply evtF_done. unfold DescriptorTailA.done;do 24 eexists;split;[reflexivity|].
     rewrite <-(DescriptorStream.absent (d_t d) n MODEL);exact BN.
   + eapply DescriptorPresenceA.emit with (K:=K)(SPE:=SPE)(st:=psa_m st)(LB:=LB)(live:=live)(m0:=m)(sav:=sav)(opened:=true);[exact CTX|exact FP|exact BK|reflexivity|exact GE|exact RS|exact READY|].
     intros mx1 e0 e1 e2 e3 e4 e5 e6 e7 C. eapply DescriptorTailA.present;[exact CTX|exact FP|exact BK|reflexivity|exact GE|exact RF|exact RS|exact H0|exact RT|exact MODEL|exact C].
 - intros ms (r1 & b5 & b6 & b7 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & b19 & b20 & b21 & b22 & b23 & b24 & b25 & b28 & b29 & b30 & b31 & mf & -> & BF).
   eapply DescriptorFinishA.release with (K:=K)(SPE:=SPE)(st:=psa_m st)(LB:=LB)(live:=live)(m0:=m)(sav:=sav);[exact CTX|exact BK|reflexivity|exact GE|exact RQ|exact BF|].
   intros mx END. eapply StructuredReturnA.leave;[exact CTX|exact FP|exact MO|exact END|exact FC].
Qed.
