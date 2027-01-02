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
Section Queries.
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
Let machine fc df:=StreamFieldA.cpu FR fc (wz sp) gp (wz RATP_A)(wz(ac_sp F))(wz rsp)(wz fk)(wz(S+8))(wz(r8 df))(wz(r9 df))(wz q)(wz loc)(wz S) pv.
Local Notation pc ofs := (addr! (AddrAS.f_dsl_serialize+ofs)).
Definition entry (df:bool) acc ms :=
 exists fc t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m p b,
 ms=MS (mkR (wz(if df then pc 0x808 else pc 0x568))(wz sp) gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F))(wz rsp)(wz pv)(wz AddrAS.d_ser_win)(wz(ptr df)) a3 a4 a5 a6 a7 (wz fk)(wz S)(wz(if df then ptr df else pv))(wz AddrAS.d_ser_win)(wz(S+8))(wz SHB)(wz(r8 df))(wz(r9 df))(wz q)(wz loc)t3 t4 t5 t6)
 FR (wz(if df then AddrAS.f_deflateGetDictionary else AddrAS.f_inflateGetDictionary)) fc None m (seg_rom psegsAS) /\ frm0 fc /\ stage df acc p b 0 m.
Hypotheses (FC:frm0 fc)(RF:rng R loc 192)(RR:rng R rsp 160).
Variables (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 sd t3 t4 t5 t6:word).
Local Ltac raw proof := eapply evtF_cut;[eapply proof|];intros ? ->.
Local Ltac num := unfold rsp in *;pose proof(proj1 CTX) as (_ & _ & _ & AB & HI0 & _);L.numeric GE.
Local Ltac data proof := eapply evtF_cut;[eapply proof;first [eassumption|num]|];intros ? ->.
Local Tactic Notation "put" constr(kind) constr(fc0) hyp(prev) ident(next) :=
 eapply evtF_cut;[eapply (NativeStreamHeaderA.word F K SPE R (psa_m st) LB live m0 sav fk loc sp CTX FP BK SAV GE H0 RT kind) with (fr:=FR)(pv:=pv);[exact prev|reflexivity]|];
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & next).
Lemma inflate ist acc m : nthN slot (d_h d) h_empty={|h_kind:=K_INF;h_p:=Some (ZO_inf z ist);h_n:=hn|} ->
 stage false acc 0 0 0 m -> evtF psegsAS R (entry false (acc++ser_i64(InflateApi2.inflateMark_m ist)))
 (machine fc false (wz(pc 0x52c)) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 sd t3 t4 t5 t6 m).
Proof.
 intros NTH F0. raw I.mark.
 eapply evtF_cut;[eapply (StreamLeafA.mark F K SPE R d st c LA LBL errv live m0 sav fk loc sp) with (slot:=slot)(z:=z)(hn:=hn)(ist:=ist)(acc:=acc);first [exact F0|eassumption|reflexivity]|].
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc' & m1 & -> & FC' & MS & F1).
 rewrite ret_pc_even by (vm_compute;easy). raw I.low_word. put false fc' F1 F2. raw I.high_word. put false fc' F2 F3. raw I.dictionary.
 apply evtF_done;unfold entry;do 16 eexists;split;[reflexivity|];split;[exact FC'|].
 rewrite <-StreamQueryWords.long_words by exact MS;rewrite app_assoc;exact F3.
Qed.
Lemma deflate ds acc m : nthN slot (d_h d) h_empty={|h_kind:=K_DEF;h_p:=Some(ZO_def z ds);h_n:=hn|} ->
 stage true acc 0 0 0 m -> evtF psegsAS R (entry true (acc++ZSerPub.ser_pending(DeflateApi2.deflatePending14_m ds)++ser_u64(A_dbStmt.dboundA (d_t d) ds 0)))
 (machine fc true (wz(pc 0x770)) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 sd t3 t4 t5 t6 m).
Proof.
 intros NTH F0. raw V.query.
 pose proof (StreamPendingA.pending F K SPE R d st c LA LBL errv live m0 sav fk loc sp FR fc (wz(pc 0x780)) gp t0 t1 t2 (wz(ac_sp F))(wz rsp) a3 a4 a5 a6 a7 (wz fk)(wz S)(wz pv)sd(wz(S+8))(wz SHB)(wz(r8 true))(wz(r9 true))(wz q)(wz loc)t3 t4 t5 t6 CTX FP MO BK SAV GE H0 RT ltac:(reflexivity) FC slot z hn HI ds acc m NTH F0) as PC.
 destruct(DeflateApi2.deflatePending14_m ds) as [[v p] b] eqn:EQ. eapply evtF_cut;[exact PC|].
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc' & m1 & -> & FC' & VR & PR & BR & F1).
 rewrite ret_pc_even by (vm_compute;easy). raw V.pending_status. put true fc' F1 F2. raw V.pending_high. put true fc' F2 F3.
 pose proof (proj1(proj1(proj2(proj2 F3)))) as PD. data V.pending_value.
 put true fc' F3 F4. pose proof (proj1(proj1(proj2(proj2(proj2 F4))))) as BD. data V.bits_value.
 put true fc' F4 F5. raw V.bits_high. put true fc' F5 F6. raw V.bound.
 eapply evtF_cut;[eapply (StreamLeafA.bound F K SPE R d st c LA LBL errv live m0 sav fk loc sp) with (slot:=slot)(z:=z)(hn:=hn)(ds:=ds);first [exact F6|eassumption|reflexivity]|].
 intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc2 & m2 & -> & FC2 & BOUND & FB).
 rewrite ret_pc_even by (vm_compute;easy). raw V.low_word. put true fc2 FB F8. raw V.high_word. put true fc2 F8 F9.
 pose proof (proj1(proj2(proj2(proj2(proj2(proj2 F9)))))) as PTR. data V.dictionary.
 apply evtF_done;unfold entry;do 16 eexists;split;[reflexivity|];split;[exact FC2|].
 cbn [ZSerPub.ser_pending]. rewrite <-StreamQueryWords.int_words by exact VR.
 rewrite <-U_serkitSU.i64_wordsSU by exact BR. rewrite <-U_serkitSU.u64_wordsSU by exact BOUND.
 rewrite U_serkitSU.lw_loSU in F9;rewrite !app_assoc;exact F9.
Qed.
End Queries.
