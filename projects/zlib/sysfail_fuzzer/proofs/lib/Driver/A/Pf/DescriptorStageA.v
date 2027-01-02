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
Section Stage.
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
Let prime:=wz 1099511628211.
Definition stage info bytes m:=body bytes m /\ DescriptorDataA.locals loc rsp info m /\ rw_cells psegsAS m (rsp+24) [C8 prime].
Lemma put Q info v s m (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32) :
 stage info s m -> bv_unsigned ra mod 2=0 ->
 (forall (m':mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28:word),stage info (s++ser_u32 v) m' ->
  evtF psegsAS R Q (MS (mkR ra (wz sp) gp tp y5 y6 y7 s0 s1 y10 y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 t4 t5 t6) fr (ret_pc ra) fc None m' (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S)(wz v) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_dsl_ser_u32) fc None m (seg_rom psegsAS)).
Proof.
 intros [ST [DATA PRI]] RA CONT. eapply (SerializerWordA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV H0 RT);[exact ST|exact RA|].
 intros until y28. intros MU GR NEXT. apply CONT. split;[exact NEXT|]. split.
 - eapply DescriptorDataA.carry;[exact DATA|exact MU| |];unfold SerializerWordA.writes;apart.
 - eapply ASpPresSA.rw_cells_munchD;[exact PRI|exact MU|]. unfold SerializerWordA.writes. change (disjoint_from [(sp-16,sp);(S,S+20)] (rsp+24) 8);apart.
Qed.
Variables (n r:Z)(info:option(Z*Z*Z))(fr:bvmap 5 word)(fc:bv 32).
Let fd:=ZSerS.zsers_i32 n.
Lemma tag (Q:machine_state->Prop) m (ra gp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 t3 t4 t5 t6:word) :
 body [] m -> DescriptorDataA.locals loc rsp info m ->
 (forall mt v0 v1 v2 b0 b1 b2 b3 b4 b5 b6 b7 v3,
  stage info ([70]++ser_u32 fd) mt ->
  evtF psegsAS R Q (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize+0x934))) (wz sp) gp (wz RATP_A) v0 v1 v2 s0 (wz rsp) b0 b1 b2 b3 b4 b5 b6 b7 s2 (wz S) (wz(S+8)) (wz(qs+1)) (wz r) (wz SHB) (wz(loc+112)) (wz fd) (wz q) (wz loc) v3 t4 t5 t6) fr (wz (addr! (AddrAS.f_dsl_serialize+0x934))) fc None mt (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 (wz rsp) (wz r) a1 a2 a3 a4 a5 a6 a7 s2 (wz S) s4 (wz n) s6 (wz SHB) (wz(loc+112)) (wz fd) (wz q) (wz loc) t3 t4 t5 t6) fr (wz(addr! (AddrAS.f_dsl_serialize+0x334))) fc None m (seg_rom psegsAS)).
Proof.
 intros B0 LD CONT. pose proof B0 as [[_ _ _ _ MI _ _ _ _ _ _ _] SC SQ _].
 destruct (SerializerDigestA.view m S [] 0 SC eq_refl ltac:(lia)) as (H & C & T).
 destruct (SerializerOutputA.location F K SPE CTX R FP) as (S8 & HI & S47 & SEP & _ & _ & RS0 & RQ0 & _).
 temp SerializerLocalsA.cell8 8%nat (rsp+24) B0.
 eapply evtF_cut. { eapply DescriptorInlineA.tag with (hash:=fnv64 [])(QS:=qs);first [eassumption|apply H_serbytes.fnv64_range|reflexivity|number]. }
 intros ms (m1 & v2 & v3 & v4 & v5 & v6 & v7 & -> & MU & GR & MI1 & PRI & HD & LN).
 assert (B1:body [70] m1).
 { change (body ([]++[70]) m1). eapply (StructuredStateA.append F K SPE R st LB live m0 sav fk loc sp CTX BK SAV) with (n:=0);
   [exact B0|exact MU|exact GR|exact MI1|regions|apart|apart|reflexivity|lia|exact HD|exact LN]. }
 assert (E:stage info [70] m1).
 { split;[exact B1|]. split;[eapply DescriptorDataA.carry;[exact LD|exact MU|apart|apart]|exact PRI]. }
 eapply put;[exact E|vm_compute;reflexivity|]. intros until y28. intro N. rewrite ret_pc_even by (vm_compute;easy). apply CONT;exact N.
Qed.
End Stage.
