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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DescriptorStageA DescriptorDataA.
Section Tail.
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
Let stage:=DescriptorStageA.stage F R st LB live m0 sav fk loc sp.
Variables (t:zt)(n:Z)(gp:word)(fr:bvmap 5 word)(fc:bv 32).
Let fd:=ZSerS.zsers_i32 n.
Definition done bytes (ms:machine_state) := exists (r1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6:word) (m:mem),
 ms=MS (mkR r1 (wz sp) gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz rsp) a0 a1 a2 a3 a4 a5 a6 a7 (wz fk) s3 s4 s5 s6 s7 s8 s9 (wz q)(wz loc) t3 t4 t5 t6) fr (wz(addr! (AddrAS.f_dsl_serialize+0xb1c))) fc None m (seg_rom psegsAS) /\ body bytes m.
Lemma present off flags cx m (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) :
 let info:=Some(off,flags,cx) in
 SysState.sysm_fd_info (zt_sys t) fd=(0,info) -> stage info (DescriptorStream.prefix n 1) m ->
 evtF psegsAS R (done (ZSerS.ser_fdS t n)) (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz rsp) a0 a1 a2 a3 a4 a5 a6 a7 (wz fk) (wz S)(wz(S+8))(wz(qs+1))(wz 0)(wz SHB)(wz(loc+112))(wz fd)(wz q)(wz loc) t3 t4 t5 t6) fr (wz(addr!(AddrAS.f_dsl_serialize+0xa80))) fc None m (seg_rom psegsAS)).
Proof.
 intros info MODEL ST0. pose proof ST0 as [_ [[_ [_ [OF _]]] _]].
 eapply evtF_cut;[eapply DescriptorStepsA.low with (off:=off);first [eassumption|number]|]. intros ms ->.
 eapply (DescriptorStageA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV GE H0 RT);[exact ST0|vm_compute;easy|].
 intros mt p5 p6 p7 p10 p11 p12 p13 p14 p15 p16 p17 p28 ST1;rewrite ret_pc_even by (vm_compute;easy).
 eapply evtF_cut;[eapply DescriptorStepsA.high|]. intros ms ->.
 eapply (DescriptorStageA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV GE H0 RT);[exact ST1|vm_compute;easy|].
 intros mf q5 q6 q7 q10 q11 q12 q13 q14 q15 q16 q17 q28 ST2;rewrite ret_pc_even by (vm_compute;easy).
 pose proof ST2 as [_ [[PTR [_ [_ [FL _]]]] _]].
 eapply evtF_cut;[eapply DescriptorStepsA.flags with (flag:=flags)(f:=loc);first [eassumption|solve [eapply rng_sub;[exact RS|number|number]]|number]|]. intros ms ->.
 eapply (DescriptorStageA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV GE H0 RT);[exact ST2|vm_compute;easy|].
 intros mc c5 c6 c7 c10 c11 c12 c13 c14 c15 c16 c17 c28 ST3;rewrite ret_pc_even by (vm_compute;easy).
 set (src:=((DescriptorStream.prefix n 1++ser_u32 (bv_swrap 32 (off mod 2^64 + 0)))++ser_u32 (Z.shiftr (bv_signed (wz off)) 32))++ser_u32 (bv_swrap 32 (bv_unsigned(wz flags)))).
 change (stage info src mc) in ST3. pose proof ST3 as [B3 [[_ [P2 [_ [_ CX]]]] PRI]]. pose proof B3 as [[_ _ _ _ MI _ _ _ _ _ _ _] SC SH _].
 pose proof (DescriptorDataA.low_byte _ _ _ CX) as CB.
 destruct (SerializerDigestA.view mc S src 18 SC eq_refl ltac:(lia)) as (H & C & T).
 destruct (SerializerOutputA.location F K SPE CTX R FP) as (S8 & HI & S47 & SEP & _ & _ & RS0 & RQ0 & _).
 eapply evtF_cut;[eapply DescriptorInlineA.cloexec with (hash:=fnv64 src)(QS:=qs)(cx:=cx)(f:=loc);first [eassumption|apply H_serbytes.fnv64_range|reflexivity|number]|].
 intros ms (m1 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & -> & MU & GR & MI1 & HD & LN). apply evtF_done. unfold done;do 24 eexists;split;[reflexivity|].
 rewrite <-(DescriptorStream.present t n off flags cx MODEL). change (body (src++[bv_unsigned(Z_to_bv 8 cx)]) m1).
 eapply (StructuredStateA.append F K SPE R st LB live m0 sav fk loc sp CTX BK SAV) with (n:=18);[exact B3|exact MU|exact GR|exact MI1|regions|apart|apart|reflexivity|lia|exact HD|exact LN].
Qed.
End Tail.
