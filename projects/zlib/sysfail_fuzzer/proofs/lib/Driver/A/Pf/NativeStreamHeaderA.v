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
Section Header.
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
Variables (df:bool)(p b n:Z)(pv mp:Z)(z:zstrm)(fr:bvmap 5 word)(fc:bv 32)(gp t6_ s8 s9:word).
Let stage bs m:=StreamStageA.stage F R st LB live m0 sav fk loc sp df bs p b n m.
Let cpu:=StreamFieldA.cpu fr fc (wz sp) gp (wz RATP_A) (wz(ac_sp F)) (wz rsp) (wz fk) t6_ s8 s9 (wz q) (wz loc) (wz S) pv.
Let atpc:=StreamFoldA.at_pc fr fc (wz sp) gp (wz RATP_A) (wz(ac_sp F)) (wz rsp) (wz fk) t6_ s8 s9 (wz q) (wz loc) (wz S) pv stage.
Hypotheses (GLOB:GlobShzA.glob_shz_tabA m0)(MSG:StreamMessageA.message (zs_msg z) mp).
Hypotheses (SRC:StreamSourceA.fields m0 pv z mp)(OBJ:StreamViewA.obj_block LB pv)(POS:0<pv)(AL:pv mod 8=0).
Lemma aligned ret : ret mod 2=0 -> bv_unsigned(wz ret) mod 2=0.
Proof. intro E. change ((ret mod 2^64) mod 2=0). Z.div_mod_to_equations;lia. Qed.
Lemma even_pc ret : bv_unsigned(wz ret) mod 2=0 -> ret_pc (wz ret)=wz ret.
Proof. intro EV. rewrite <- (StreamSourceA.word_mod ret). apply ret_pc_even;[apply Z.mod_pos_bound;lia|exact EV]. Qed.
Lemma word bs m ret v saved t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
 stage bs m -> ret mod 2=0 ->
 evtF psegsAS R (atpc ret saved (bs++ser_u32 v)) (cpu (wz AddrAS.f_dsl_ser_u32)(wz ret) t0 t1 t2 (wz S)(wz v) a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Proof.
 intros ST EV. apply aligned in EV. unfold cpu,StreamFieldA.cpu.
 eapply (StreamStageA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV GE H0 RT);[exact ST|exact EV|].
 intros until y28;intro C. rewrite even_pc by exact EV. apply evtF_done;unfold atpc,StreamFoldA.at_pc;do 17 eexists;split;[reflexivity|exact C].
Qed.
Lemma message bs m ret saved t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
 stage bs m -> ret mod 2=0 ->
 evtF psegsAS R (atpc ret saved (bs++DslZlib.ser_msg z)) (cpu (wz AddrAS.f_dsl_ser_str)(wz ret) t0 t1 t2 (wz S)(wz mp) a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Proof.
 intros ST EV;apply aligned in EV. unfold cpu,StreamFieldA.cpu. destruct MSG as [[NULL ->]|[NON LIT]].
 - unfold DslZlib.ser_msg;rewrite NULL,Z.eqb_refl.
   eapply (StreamStageA.null F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV GE H0 RT);[exact ST|exact EV|].
   intros until y31;intro C. rewrite even_pc by exact EV;apply evtF_done;unfold atpc,StreamFoldA.at_pc;do 17 eexists;split;[reflexivity|exact C].
 - pose proof ST as [B0 _]. pose proof B0 as [[_ _ _ _ MI _ _ _ _ _ _ _] _ _ _].
   pose proof (ObjectMemoryA.globals F K SPE R st LB live m0 sav fk loc sp CTX bs m GLOB B0) as GS. pose proof (proj1 CTX) as (_ & LOW & _).
   destruct (StreamMessageA.decode _ _ LIT) as (P0 & RO & ROW & NR & HI & BND).
   destruct (@StringCharactersA.static rc F R m mp _ FP ltac:(lia) MI GS RO ROW NR HI BND) as (pad & CH & END).
   eapply (StreamStageA.text F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV GE H0 RT) with (str:=GzStateP.zbytes (ZApiMisc.zmsg(zs_msg z)))(pad:=pad);
    [exact CH|unfold GzStateP.zbytes;rewrite length_map;exact END|exact ST|exact EV|].
   intros until y31;intro C. rewrite even_pc by exact EV. apply evtF_done;unfold atpc,StreamFoldA.at_pc;do 17 eexists;split;[reflexivity|].
   unfold DslZlib.ser_msg;rewrite (proj2(Z.eqb_neq _ _) NON).
   rewrite ser_gz_siteSU_proof.zbytes_unsigned in C;[exact C|]. destruct(RoLitSA.ro_lit_of_b _ _ RO) as (_ & _ & BY).
   eapply Forall_impl;[|exact BY];cbn;intros;lia.
Qed.
Lemma view bs m : stage bs m -> mem_inv psegsAS m /\ shz0 psegsAS m pv 112 /\ StreamSourceA.fields m pv z mp.
Proof.
 intros [B0 _]. pose proof B0 as [[PL HA KP WM MI _ _ _ _ _ _ _] _ _ _].
 destruct OBJ as (id & a & k & IN & L0 & L1).
 pose proof (ObjectMemoryA.membership F R st LB live m0 sav fk loc sp bs m B0 _ IN) as IL.
 assert (OB:StreamViewA.obj_block live pv) by (exists id,a,k;split;[exact IL|lia]).
 destruct (StreamViewA.access (ac_L F) R st live m pv HA OB AL) as (_ & _ & _ & SH).
 split;[exact MI|]. split;[exact SH|]. eapply StreamSourceA.keep_fields;[exact SRC|exact KP|].
 intros x X. eapply (A_serKeptA.ser_kept_blk _ _ (ABase.HB id a k));[exact IN|cbn;lia].
Qed.
Lemma run bs m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 :
 stage bs m ->
 evtF psegsAS R (atpc (StreamFieldA.at_field df DataType 80) (wz(zs_data_type z))
  (bs++ser_u64(zs_total_in z)++ser_u64(zs_total_out z)++ser_u64(zs_adler z)++ser_i64(zs_data_type z)++DslZlib.ser_msg z))
 (cpu (wz(StreamFieldA.at_field df TotalIn 0)) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Proof.
 intro ST. pose proof ST as [B0 _]. pose proof B0 as [[PL HA _ _ _ _ _ _ _ _ _ _] _ _ _].
 assert (OB:StreamViewA.obj_block live pv).
 { destruct OBJ as (id & a & k & IN & LE & HI). exists id,a,k. split;[eapply ObjectMemoryA.membership;[exact B0|exact IN]|auto]. }
 destruct (StreamViewA.access (ac_L F) R st live m pv HA OB AL) as (HI & RTG & RSH & _).
 eapply StreamFoldA.fold with (msg:=wz mp);[apply word|tauto|apply view|apply message|exact ST].
Qed.
End Header.
