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
Definition stage df bs p b n m := body bs m /\ StreamCleanA.original m0 m /\ StreamLocalsA.live df loc rsp qs m p b n.
Lemma put Q df p b n v s m (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32) :
 stage df s p b n m -> bv_unsigned ra mod 2=0 ->
 (forall (m':mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28:word),stage df (s++ser_u32 v) p b n m' ->
  evtF psegsAS R Q (MS (mkR ra (wz sp) gp tp y5 y6 y7 s0 s1 y10 y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 t4 t5 t6) fr (ret_pc ra) fc None m' (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S)(wz v) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_dsl_ser_u32) fc None m (seg_rom psegsAS)).
Proof.
 intros [ST [CL LC]] RA CONT. eapply (SerializerWordA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV H0 RT);[exact ST|exact RA|].
 intros until y28. intros MU GR NEXT. apply CONT. split;[exact NEXT|]. split.
 - eapply StreamCleanA.after;[exact CL|exact MU|unfold SerializerWordA.writes;apart].
 - eapply StreamLocalsA.carry;[exact LC|exact MU|]. unfold StreamLocalsA.untouched,SerializerWordA.writes. repeat split;try exact I;number.
Qed.
Lemma text Q df pend bits n p str pad s m (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32) :
 StringCharactersA.chars R m p str pad -> p+Z.of_nat(length str)+1+Z.of_nat(length pad)<=ac_lo F -> stage df s pend bits n m -> bv_unsigned ra mod 2=0 ->
 (forall (m':mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31:word),stage df (s++ser_str (Some(map bv_unsigned str))) pend bits n m' ->
  evtF psegsAS R Q (MS (mkR ra (wz sp) gp tp y5 y6 y7 s0 s1 y10 y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) fr (ret_pc ra) fc None m' (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S)(wz p) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_dsl_ser_str) fc None m (seg_rom psegsAS)).
Proof.
 intros CH END [ST [CL LC]] RA CONT. pose proof CH as (POS & BY & _).
 pose proof (StringReadyA.ready F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV H0 RT s m p str pad ST CH END) as [AR SOK].
 pose proof (proj1 CTX) as (_ & _ & _ & _ & AB & _). pose proof(@ATOP_hi rc). pose proof ST as [[PL _ _ _ _ _ _ _ _ _ _ _] _ _ _].
 pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (_ & _ & LOW & _ & DW & _ & MAX & _).
 assert (DEEP:q+24<=sp-4144). { unfold q;pose proof (proj1 CTX) as (_ & AT & _);pose proof (@ATOP_lo rc);pose proof (L.record_end _ _ _ GE);pose proof (L.stack_limits _ _ _ GE);rewrite ShzArithA.shadow_of_div;unfold SHB;Z.div_mod_to_equations;lia. }
 eapply (SerializerStringA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV H0 RT Q p str pad).
 - exact ST.
 - exact RA.
 - number.
 - intros _;exact (conj END (conj AR BY)).
 - intros _;exact SOK.
 - intros until y31. intros MU GR NEXT. rewrite (proj2(Z.eqb_neq p 0) ltac:(lia)) in NEXT.
   apply CONT. split;[exact NEXT|]. split.
   + eapply StreamCleanA.after;[exact CL|exact MU|unfold SerializerStringA.writes;apart].
   + eapply StreamLocalsA.carry;[exact LC|exact MU|]. unfold StreamLocalsA.untouched,SerializerStringA.writes. repeat split;try exact I;number.
Qed.
Lemma null Q df pend bits n s m (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32) :
 stage df s pend bits n m -> bv_unsigned ra mod 2=0 ->
 (forall (m':mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31:word),stage df (s++ser_str None) pend bits n m' ->
  evtF psegsAS R Q (MS (mkR ra (wz sp) gp tp y5 y6 y7 s0 s1 y10 y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) fr (ret_pc ra) fc None m' (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S)(wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_dsl_ser_str) fc None m (seg_rom psegsAS)).
Proof.
 intros [ST [CL LC]] RA CONT. pose proof ST as [[PL _ _ _ _ _ _ _ _ _ _ _] _ _ _].
 pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (_ & _ & _ & _ & _ & _ & MAX & _).
 assert (DEEP:q+24<=sp-4144). { unfold q;pose proof (proj1 CTX) as (_ & AT & _);pose proof (@ATOP_lo rc);pose proof (L.record_end _ _ _ GE);pose proof (L.stack_limits _ _ _ GE);rewrite ShzArithA.shadow_of_div;unfold SHB;Z.div_mod_to_equations;lia. }
 eapply (SerializerStringA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV H0 RT Q 0 [] []);[exact ST|exact RA|lia|congruence|congruence|].
 intros until y31. intros MU GR NEXT.
   apply CONT. split;[exact NEXT|]. split.
   + eapply StreamCleanA.after;[exact CL|exact MU|unfold SerializerStringA.writes;apart].
   + eapply StreamLocalsA.carry;[exact LC|exact MU|]. unfold StreamLocalsA.untouched,SerializerStringA.writes. repeat split;try exact I;number.
Qed.
End Stage.
