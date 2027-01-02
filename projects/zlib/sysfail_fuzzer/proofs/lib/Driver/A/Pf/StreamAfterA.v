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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DescriptorDataA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamCleanA StreamLocalsA StringReadyA SerializerStringA StringCharactersA GzipSerializerStepsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamStageA StreamViewA StreamSourceA StreamMessageA StreamFoldA StreamFieldA ObjectMemoryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serKeptA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_gz_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import StreamFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamQueryStateA StreamAccessA StreamObjectsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_pureA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdStmtA A_dbA A_dbStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
Module A:=StreamAccessA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require NativeStreamHeaderA StreamPendingA StreamLeafA StreamInflateCodeA StreamDeflateCodeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StreamQueryWords.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_serkitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZSerPub.
Module I:=StreamInflateCodeA. Module V:=StreamDeflateCodeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamDictionaryA StreamWindowCallA StreamQueriesA.
Section After.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(d:DS)(st:PStateA)(c:vmc)
 (LA LBL:list (AsanCtrl.aptr*Z*Z))(errv:word)(live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z)
 (FR:bvmap 5 word)(fc:bv 32)(gp:word).
Let LB:=LBa F LA LBL. Let S:=G.slot F. Let q:=shadow_of loc. Let qs:=shadow_of S. Let rsp:=ac_sp F-160.
Let stage:=StreamStageA.stage F R (psa_m st) LB live m0 sav fk loc sp.
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(MO:MemInvAo LR HP AI F R d st m0 c LA LBL errv).
Hypotheses (BK:EntryKitA.lb_ablk LB)(SAV:Z.of_nat(cells_size sav)=104)(GE:L.geometry F loc sp).
Hypotheses (H0:AMalloc_iface.AHEAP AI (ac_L F) R (psa_m st) LB m0)(RT:RtCellsA.rt_cellsA m0).
Variables (slot:N)(z:zstrm)(hn:Z). Hypothesis HI:(slot<16)%N. Let pv:=nthN slot (pws c) 0.
Let r8 (df:bool):=if df then loc+48 else loc+80.
Let r9 (df:bool):=if df then loc+32 else qs+1.
Let ptr (df:bool):=if df then loc+64 else loc+80.
Hypotheses (GS:GlobShzA.glob_shz_tabA m0)(RF:rng R loc 192)(RQ:rng R q 24)(RR:rng R rsp 160).
Let entry:=StreamQueriesA.entry F R st c LA LBL live m0 sav fk loc sp FR gp slot.
Let finish:=StreamWindowCallA.finish F R (psa_m st) LB live m0 sav fk loc sp FR gp.
Local Notation pc ofs := (addr! (AddrAS.f_dsl_serialize+ofs)).
Lemma inflate zs acc ms : nthN slot (d_h d) h_empty={|h_kind:=K_INF;h_p:=Some(ZO_inf z zs);h_n:=hn|} ->
 entry false acc ms -> evtF psegsAS R (finish(acc++DslZlib.ser_window(InflateApi2.inflateGetDictionary_m zs))) ms.
Proof.
 intros NTH (fc1 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & u7 & y28 & y29 & y30 & y31 & m2 & p & b & -> & FC1 & ST2).
 pose proof (StreamDictionaryA.inflate F K SPE R d st c LA LBL errv live m0 sav fk loc sp FR fc1 (wz(pc 0x568)) gp y5 y6 y7 (wz(ac_sp F))(wz rsp)
 u3 u4 u5 u6 u7 (wz fk)(wz S)(wz(pv))(wz AddrAS.d_ser_win)(wz(S+8))(wz SHB)(wz(r8 false))(wz(r9 false))(wz q)(wz loc)y28 y29 y30 y31 CTX FP MO GE H0 RT ltac:(reflexivity) FC1 slot z hn HI GS zs acc m2 p b NTH ST2) as DICT.
 destruct(InflateApi2.inflateGetDictionary_m zs) as [v bytes] eqn:EQ. eapply evtF_cut;[exact DICT|].
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc2 & m3 & -> & FC2 & OUT).
 rewrite ret_pc_even by (vm_compute;easy).
 eapply StreamWindowCallA.inflate with (K:=K)(SPE:=SPE)(m:=m2);first [exact OUT|exact ST2|exact (proj1 ST2)|eassumption].
Qed.
Lemma deflate zs acc ms : nthN slot (d_h d) h_empty={|h_kind:=K_DEF;h_p:=Some(ZO_def z zs);h_n:=hn|} ->
 entry true acc ms -> evtF psegsAS R (finish(acc++DslZlib.ser_window(DeflateApi2.deflateGetDictionary_m zs))) ms.
Proof.
 intros NTH (fc1 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & u7 & y28 & y29 & y30 & y31 & m2 & p & b & -> & FC1 & ST2).
 pose proof (StreamDictionaryA.deflate F K SPE R d st c LA LBL errv live m0 sav fk loc sp FR fc1 (wz(pc 0x808)) gp y5 y6 y7 (wz(ac_sp F))(wz rsp)
 u3 u4 u5 u6 u7 (wz fk)(wz S)(wz(loc+64))(wz AddrAS.d_ser_win)(wz(S+8))(wz SHB)(wz(r8 true))(wz(r9 true))(wz q)(wz loc)y28 y29 y30 y31 CTX FP MO GE H0 RT ltac:(reflexivity) FC1 slot z hn HI GS zs acc m2 p b NTH ST2) as DICT.
 destruct(DeflateApi2.deflateGetDictionary_m zs) as [v bytes] eqn:EQ. eapply evtF_cut;[exact DICT|].
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc2 & m3 & -> & FC2 & OUT).
 rewrite ret_pc_even by (vm_compute;easy).
 eapply StreamWindowCallA.deflate with (K:=K)(SPE:=SPE)(m:=m2)(p:=p)(b:=b);first [exact OUT|exact ST2|exact (proj1 ST2)|eassumption].
Qed.
End After.
