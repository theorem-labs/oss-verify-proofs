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
Section Presence.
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
Let stage:=DescriptorStageA.stage F R st LB live m0 sav fk loc sp.
Variables (n:Z)(fr:bvmap 5 word)(fc:bv 32).
Let fd:=ZSerS.zsers_i32 n. Let before:=[70]++ser_u32 fd.
Lemma emit (Q:machine_state->Prop) (opened:bool) info m (ra gp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s8 s9 t3 t4 t5 t6:word) :
 let rc:=if opened then 0 else -1 in let b:=if opened then 1 else 0 in let pc:=if opened then 0xa80 else 0xb1c in
 stage info before m ->
 (forall mt y0 y1 y2 y3 y4 y5 y6 y7,stage info (DescriptorStream.prefix n b) mt ->
 evtF psegsAS R Q (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 (wz rsp) y0 y1 y2 y3 y4 y5 y6 y7 s2 (wz S) (wz(S+8)) (wz(qs+1)) (wz rc) (wz SHB) s8 s9 (wz q) (wz loc) t3 t4 t5 t6) fr (wz(AddrAS.f_dsl_serialize+pc)) fc None mt (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 (wz rsp) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz S) (wz(S+8)) (wz(qs+1)) (wz rc) (wz SHB) s8 s9 (wz q) (wz loc) t3 t4 t5 t6) fr (wz(addr! (AddrAS.f_dsl_serialize+0x934))) fc None m (seg_rom psegsAS)).
Proof.
 intros rr b pc [B0 [DATA PRI]] CT. pose proof B0 as [[_ _ _ _ MI _ _ _ _ _ _ _] SC SH _].
 destruct (SerializerDigestA.view m S before 5 SC eq_refl ltac:(lia)) as (H & C & T).
 destruct (SerializerOutputA.location F K SPE CTX R FP) as (S8 & HI & S47 & SEP & _ & _ & RS0 & RQ0 & _).
 destruct opened;unfold rr,b,pc in *;cbn beta iota zeta in CT|-*.
 all: eapply evtF_cut;[first [eapply DescriptorInlineA.present with (hash:=fnv64 before)(QS:=qs)|eapply DescriptorInlineA.absent with (hash:=fnv64 before)(QS:=qs)];first [eassumption|apply H_serbytes.fnv64_range|reflexivity|number]|].
 all: intros ms (m1 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & -> & MU & GR & MI1 & HD & LN);apply CT;split.
 1,3: unfold DescriptorStream.prefix; eapply (StructuredStateA.append F K SPE R st LB live m0 sav fk loc sp CTX BK SAV) with (n:=5);[exact B0|exact MU|exact GR|exact MI1|regions|apart|apart|reflexivity|lia|exact HD|exact LN].
 all: split;[eapply DescriptorDataA.carry;[exact DATA|exact MU|apart|apart]|eapply ASpPresSA.rw_cells_munchD;[exact PRI|exact MU|apart]].
Qed.
End Presence.
