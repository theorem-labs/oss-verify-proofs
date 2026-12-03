(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerBodyA SerializerWritesA SerializerRegionA SerializerRangesA SerializerOutputA SerializerPreparedA SerializerLocalsA SerializerWordA SerializerDigestA StructuredStateA StructuredLayoutA DescriptorQueryA GzipSerializerStepsA DescriptorInlineA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamDeflateCodeA StreamInflateCodeA.
Section Finish.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(st:AsanCtrl.astate)(LB live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z).
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(BK:EntryKitA.lb_ablk LB)(SAV:Z.of_nat(cells_size sav)=104).
Let body:=B.state F R st LB live m0 sav fk loc sp.
Let S:=G.slot F. Let q:=shadow_of loc. Let qs:=shadow_of S. Let rsp:=ac_sp F-160.
Hypotheses (GE:L.geometry F loc sp)(RF:rng R loc 192)(RQ:rng R q 24)(RS:rng R rsp 160).
Local Ltac number:=unfold qs,q,rsp,S in *;L.numeric GE.
Local Ltac apart:=cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];repeat split;try exact I;number.
Local Ltac regions:=repeat (apply Forall_cons;[unfold W.region;cbn [fst snd];number|]);apply Forall_nil.
Local Ltac temp data width a H := let v:=fresh "value" in let C:=fresh "cell" in
  let bs:=fresh "bytes" in let A:=fresh "available" in
  destruct (SerializerLocalsA.data F K SPE R st LB live m0 sav fk loc sp CTX _ _ H a width) as [bs A];[cbn;number|];
  destruct (data _ _ _ A) as [v C];clear bs A.
Local Ltac shade at_ H := let v:=fresh "shadow" in let C:=fresh "byte" in
  destruct (SerializerLocalsA.shade F K SPE R st LB live m0 sav fk loc sp CTX _ _ H at_) as [v C];[number|].
Lemma inflate (Q:machine_state->Prop) bytes m (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32) :
 body bytes m ->
 (forall m',body bytes m' -> evtF psegsAS R Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz 0) (wz (-8)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz q) s11 t3 t4 t5 t6) fr (wz A_SER_REL) fc None m' (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz q) s11 t3 t4 t5 t6) fr (wz(addr! (AddrAS.f_dsl_serialize+0x638))) fc None m (seg_rom psegsAS)).
Proof.
 intros B0 CT. pose proof B0 as [[_ _ _ _ MI _ _ _ _ _ _ _] _ _ _]. shade (q+10) B0.
 eapply evtF_cut;[eapply StreamInflateCodeA.release;first [eassumption|number]|]. intros ms (m1 & -> & MU & GR & MI1 & _).
 apply CT. eapply (StructuredStateA.same F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B0|exact MU|exact GR|exact MI1|regions|apart|apart].
Qed.
Lemma deflate (Q:machine_state->Prop) bytes m (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32) :
 body bytes m ->
 (forall m',body bytes m' -> evtF psegsAS R Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz 0) (wz (-8)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz q) s11 t3 t4 t5 t6) fr (wz A_SER_REL) fc None m' (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz q) s11 t3 t4 t5 t6) fr (wz(addr! (AddrAS.f_dsl_serialize+0x8dc))) fc None m (seg_rom psegsAS)).
Proof.
 intros B0 CT. pose proof B0 as [[_ _ _ _ MI _ _ _ _ _ _ _] _ _ _]. shade (q+4) B0. shade (q+6) B0. shade (q+8) B0.
 eapply evtF_cut;[eapply StreamDeflateCodeA.release;first [eassumption|number]|]. intros ms (m1 & -> & MU & GR & MI1 & _).
 apply CT. eapply (StructuredStateA.same F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B0|exact MU|exact GR|exact MI1|regions|apart|apart].
Qed.

End Finish.
