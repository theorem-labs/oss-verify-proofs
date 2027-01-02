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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerDeflateStartA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamCleanA.
Section Begin.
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
Hypotheses (H0:AMalloc_iface.AHEAP AI (ac_L F) R st LB m0)(RT:RtCellsA.rt_cellsA m0).
Definition locals (m:mem) := rw_cells psegsAS m (q+4) [C1 (Z_to_bv 8 4)] /\
 rw_cells psegsAS m (loc+32) [C4 (wz (0))] /\
 rw_cells psegsAS m (q+6) [C1 (Z_to_bv 8 4)] /\
 rw_cells psegsAS m (loc+48) [C4 (wz (0))] /\
 rw_cells psegsAS m (q+8) [C1 (Z_to_bv 8 4)] /\
 rw_cells psegsAS m (rsp+24) [C8 (wz (loc+64))] /\
 rw_cells psegsAS m (loc+64) [C4 (wz (0))] /\
 rw_cells psegsAS m (rsp+16) [C8 (wz (qs+1))].
Variables (v:Z)(fr:bvmap 5 word)(fc:bv 32).
Lemma begin_ (Q:machine_state->Prop) m (ra gp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s8 s9 t3 t4 t5 t6:word) :
 body [] m -> StreamCleanA.original m0 m ->
 (forall mt z0 z1 z2 b0 b1 b2 b3 b4 b5 b6 b7 z3,
  body ([68]++ser_u32 (bv_swrap 32 (v mod 2^64+0))) mt -> locals mt -> StreamCleanA.original m0 mt ->
  evtF psegsAS R Q (MS (mkR (wz(addr!(AddrAS.f_dsl_serialize+0x690))) (wz sp) gp (wz RATP_A) z0 z1 z2 s0 (wz rsp) b0 b1 b2 b3 b4 b5 b6 b7 s2 (wz S) s4 (wz v) (wz(S+8)) (wz SHB) (wz(loc+48)) (wz(loc+32)) (wz q) (wz loc) z3 t4 t5 t6) fr (wz(addr!(AddrAS.f_dsl_serialize+0x690))) fc None mt (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 (wz rsp) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz S) s4 (wz v) s6 (wz SHB) s8 s9 (wz q) (wz loc) t3 t4 t5 t6) fr (wz(addr!(AddrAS.f_dsl_serialize+0x284))) fc None m (seg_rom psegsAS)).
Proof.
 intros B0 CL CONT. pose proof B0 as [[_ _ _ _ MI _ _ _ _ _ _ _] _ _ _].
 shade (q+4) B0.
 temp SerializerLocalsA.cell4 4%nat (loc+32) B0.
 shade (q+6) B0.
 temp SerializerLocalsA.cell4 4%nat (loc+48) B0.
 shade (q+8) B0.
 temp SerializerLocalsA.cell8 8%nat (rsp+24) B0.
 temp SerializerLocalsA.cell4 4%nat (loc+64) B0.
 eapply evtF_cut;[eapply SerializerDeflateStartA.locals with (rsp:=rsp);first [eassumption|number]|].
 intros ms (m1 & -> & M1 & G1 & MI1 & C0 & C1 & C2 & C3 & C4 & C5 & C6).
 assert (B1:body [] m1) by (eapply (StructuredStateA.same F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B0|exact M1|exact G1|exact MI1|regions|apart|apart]).
 pose proof B1 as [_ SC SQ _]. destruct (SerializerDigestA.view m1 S [] 0 SC eq_refl ltac:(lia)) as (H & C & T).
 destruct (SerializerOutputA.location F K SPE CTX R FP) as (S8 & HI & S47 & SEP & _ & _ & RS0 & RQ0 & _).
 temp SerializerLocalsA.cell8 8%nat (rsp+16) B1.
 eapply evtF_cut;[eapply SerializerDeflateStartA.tag with (hash:=fnv64 [])(QS:=qs); first [eassumption|apply H_serbytes.fnv64_range|reflexivity|number]|].
 intros ms (m2 & e2 & e3 & e4 & e5 & e6 & e7 & -> & M2 & G2 & MI2 & PTR & HD & LN).
 assert (B2:body [68] m2).
 { change (body ([]++[68]) m2). eapply (StructuredStateA.append F K SPE R st LB live m0 sav fk loc sp CTX BK SAV) with (n:=0);
   [exact B1|exact M2|exact G2|exact MI2|regions|apart|apart|reflexivity|lia|exact HD|exact LN]. }
 assert (LC:locals m2).
 { unfold locals;repeat first [assumption|solve [eapply ASpPresSA.rw_cells_munchD;[eassumption|exact M2|apart]]|split]. }
 eapply (SerializerWordA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV H0 RT);[exact B2|vm_compute;easy|].
 intros until y28. intros MU GR N. rewrite ret_pc_even by (vm_compute;easy). apply CONT;[exact N| |].
 2:{ eapply StreamCleanA.after;[|exact MU|unfold SerializerWordA.writes;apart].
     eapply StreamCleanA.after;[|exact M2|apart]. eapply StreamCleanA.after;[exact CL|exact M1|apart]. }
 unfold locals in *. repeat match type of LC with _ /\ _ => let H:=fresh in destruct LC as [H LC] end.
 repeat first [solve [eapply ASpPresSA.rw_cells_munchD;[eassumption|exact MU|apart]]|split].
Qed.
End Begin.
