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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBytesA GzipReadA GzipStageA GzipValuesA GzipPrefixA GzipObjectA GzipSerializerStepsA GzipSerializeEndA StringCharactersA MessageStringA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzqLeaf GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_gz_siteSU_proof.
Theorem gzip {rc:runConstT} : SA_ser_callS.ser_stmtSA LR HP AI K_GZ (SA_ser_callS.ser_gz_streamfSA ZSerS.ser_gzS).
Proof.
 unfold SA_ser_callS.ser_stmtSA;intros until m. intros CTX FP MC DI PS SH II SL SF SP GP TP RA A0 A1 A2 A3 FC.
 destruct o;cbn [SA_ser_callS.ser_gz_streamfSA] in SF;try discriminate;injection SF as <-.
 subst sp gp tp a0 a1 a2 a3. apply MemInvAc_iff in MC;destruct MC as (LA & LBL & errv & MO).
 pose proof MO as (_ & _ & _ & _ & _ & H0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RT & _).
 pose proof (proj1 CTX) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & _).
 pose proof (ArmFrameEntSA.lb_ablk_LBa AI _ _ _ F LA LBL m H0 FKA) as BK. pose proof FP as (_ & _ & RI & _).
 change K_GZ with 5 in *. set (sav:=ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11). set (LB:=LBa F LA LBL) in *.
 eapply SerializerInvokeA.invoke;[exact CTX|exact FP|exact MO|]. intros until y31. intros PF SHC.
 pose proof PF as [PL HE KP WM MI ST CZ UZ REC WR TA SV].
 pose proof (D.ranges F K SPE LB live fk loc sp CTX PL RNG FP) as (RF & RQ & _ & RS).
 pose proof (L.locate F K SPE LB live fk loc sp CTX PL) as GE.
 eapply SerializerDispatchA.valid;[lia|exact MI|exact RI|]. intros aa ab ac.
 set (body:=B.state F RNG (psa_m st) LB live m sav fk loc sp).
 assert (B0:body [] md).
 { eapply (B.start F K SPE RNG (psa_m st) LB live m sav fk loc sp CTX FP);[exact PF|exact PS|exact SH|eapply SerializerContractA.clean_dictionary;[exact CTX|exact MO|exact KP]]. }
 set (p:=nthN i (pws c) 0) in *.
 assert (OBJ:h_p(nthN i(d_h d) h_empty)=Some(ZO_gz g)) by (rewrite SL;reflexivity).
 destruct (GzipObjectA.observe F K SPE RNG d st m c LA LBL errv CTX FP MO live sav fk loc sp i g II OBJ) as (ma & VAL & P0 & PEND & RG & OBJVIEW).
 assert (VIEW:forall bs mx,body bs mx -> GzipObjectA.view RNG mx p g ma /\ (p+248<=loc+96 \/ loc+100<=p)).
 { intros bs mx BD;destruct (OBJVIEW _ _ BD) as (A & C & _); exact (conj A C). }
 eapply GzipPrefixA.begin_ with (K:=K)(SPE:=SPE)(st:=psa_m st)(LB:=LB)(live:=live)(m0:=m)(sav:=sav);
   [exact CTX|exact FP|exact BK|reflexivity|exact GE|exact RF|exact RQ|exact RS|exact H0|exact RT|exact B0|].
 intros mt z0 z1 z2 c0 c1 c2 c3 c4 c5 c6 c7 z3 BD LOC.
 eapply evtF_cut.
 { eapply GzipValuesA.run with (K:=K)(SPE:=SPE)(st:=psa_m st)(LB:=LB)(live:=live)(m0:=m)(sav:=sav)(g:=g)(ma:=ma);
    try first [eassumption|reflexivity|exact (conj BD LOC)]. }
 intros ms (r1 & z5 & z6 & z7 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & z28 & mx & -> & STG).
 pose proof STG as [BX _]. destruct (OBJVIEW _ _ BX) as (_ & _ & tx & MODEL & CHAR).
 set (ptr:=GzqLeaf.gzerror_ret AddrAS.d_gzlib____str__1 AddrAS.d_gzlib____str__2 p (GzStateS.gz_mode g)(GzStateS.gz_err g) ma) in *.
 destruct (StringCharactersA.from_data RNG mx ptr tx CHAR) as (pad & CH & LIMIT).
 pose proof (proj1 CTX) as (_ & LOW & _). pose proof CHAR as (_ & VALID & _). 
 eapply evtF_cut;[eapply GzipSerializerStepsA.message|]. intros ms1 ->.
 eapply GzipStageA.text with (K:=K)(SPE:=SPE)(st:=psa_m st)(LB:=LB)(live:=live)(m0:=m)(sav:=sav)(str:=GzStateP.zbytes tx)(pad:=pad);
   [exact CTX|exact FP|exact BK|reflexivity|exact GE|exact H0|exact RT|exact CH|unfold GzStateP.zbytes;rewrite length_map;lia|exact STG|vm_compute;easy|].
 intros mn v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 [BFINAL _]. rewrite ret_pc_even by (vm_compute;easy).
 rewrite ser_gz_siteSU_proof.zbytes_unsigned in BFINAL by (eapply Forall_impl;[|exact VALID];cbn;intros;lia).
 rewrite (GzipBytesA.model (d_t d) n g p tx P0 RG VAL MODEL) in BFINAL.
 eapply GzipSerializeEndA.release with (K:=K)(SPE:=SPE)(st:=psa_m st)(LB:=LB)(live:=live)(m0:=m)(sav:=sav);
  [exact CTX|exact BK|reflexivity|exact GE|exact RQ|exact BFINAL|].
 intros mr FIN. eapply StructuredReturnA.leave;[exact CTX|exact FP|exact MO|exact FIN|exact FC].
Qed.
