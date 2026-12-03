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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipObjectA GzipStageA GzipSerializerStepsA GzqLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzHandleSA GzqStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadA GzipBytesA.
Section Values.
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
Let stage:=GzipStageA.stage F R st LB live m0 sav fk loc sp.
Variables (g:gzst)(p ma:Z)(fr:bvmap 5 word)(fc:bv 32).
Let mode:=gz_mode g. Let past:=gz_past g. Let pos:=gz_pos g. Let skip:=gz_skip g. Let err:=gz_err g.
Let ptr:=gzerror_ret AddrAS.d_gzlib____str__1 AddrAS.d_gzlib____str__2 p mode err ma.
Hypotheses (PEND:p+248<=ac_lo F)(POS:0<p)(VAL:GzqS.gz_valid g=true).
Hypothesis VIEW:forall bs m,body bs m->GzipObjectA.view R m p g ma /\ (p+248<=loc+96 \/ loc+100<=p).
Variables (n:Z)(gp s8 s9 t4 t5 t6:word).
Let e:=gzeof_val p mode past. Let u:=gztell_val p mode past pos skip.
Let er:=bv_swrap 32 (bv_unsigned(wz err)).
Definition done (ms:machine_state) := exists ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 m,
 ms=MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz rsp) a0 a1 a2 a3 a4 a5 a6 a7 (wz fk) (wz S) (wz er) (wz ptr) (wz(loc+96)) (wz SHB) s8 s9 (wz q) (wz loc) t3 t4 t5 t6) fr (wz(addr!(AddrAS.f_dsl_serialize+0xa28))) fc None m (seg_rom psegsAS) /\ stage err (GzipBytesA.values n e u err) m.
Lemma run m (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3:word) :
 stage 0 (GzipBytesA.start n) m -> evtF psegsAS R done (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz rsp) a0 a1 a2 a3 a4 a5 a6 a7 (wz fk) (wz S) (wz p) (wz n) (wz(loc+96)) (wz SHB) s8 s9 (wz q) (wz loc) t3 t4 t5 t6) fr (wz(addr!(AddrAS.f_dsl_serialize+0x9b4))) fc None m (seg_rom psegsAS)).
Proof.
 intro ST0.
 eapply GzipReadA.eof with (F:=F)(K:=K)(SPE:=SPE)(st:=st)(LB:=LB)(live:=live)(m0:=m0)(sav:=sav)(g:=g)(ma:=ma);try eassumption.
 intros query0 z00 z01 z02 ST0q.
 eapply evtF_cut;[eapply GzipSerializerStepsA.eof_low|]. intros ms ->.
 eapply (GzipStageA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV GE H0 RT);[exact ST0q|vm_compute;easy|].
 intros q00_0 q00_1 q00_2 q00_3 q00_4 q00_5 q00_6 q00_7 q00_8 q00_9 q00_10 q00_11 q00_12 ST0a. rewrite ret_pc_even by (vm_compute;easy).
 eapply evtF_cut;[eapply GzipSerializerStepsA.eof_high|]. intros ms ->.
 eapply (GzipStageA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV GE H0 RT);[exact ST0a|vm_compute;easy|].
 intros q01_0 q01_1 q01_2 q01_3 q01_4 q01_5 q01_6 q01_7 q01_8 q01_9 q01_10 q01_11 q01_12 ST0b. rewrite ret_pc_even by (vm_compute;easy).
 eapply GzipReadA.tell with (F:=F)(K:=K)(SPE:=SPE)(st:=st)(LB:=LB)(live:=live)(m0:=m0)(sav:=sav)(g:=g)(ma:=ma);try eassumption.
 intros m1 z10 z11 z12 z13 ST1q.
 eapply evtF_cut;[eapply GzipSerializerStepsA.tell_low|]. intros ms ->.
 eapply (GzipStageA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV GE H0 RT);[exact ST1q|vm_compute;easy|].
 intros q10_0 q10_1 q10_2 q10_3 q10_4 q10_5 q10_6 q10_7 q10_8 q10_9 q10_10 q10_11 q10_12 ST1a. rewrite ret_pc_even by (vm_compute;easy).
 eapply evtF_cut;[eapply GzipSerializerStepsA.tell_high|]. intros ms ->.
 eapply (GzipStageA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV GE H0 RT);[exact ST1a|vm_compute;easy|].
 intros q11_0 q11_1 q11_2 q11_3 q11_4 q11_5 q11_6 q11_7 q11_8 q11_9 q11_10 q11_11 q11_12 ST1b. rewrite ret_pc_even by (vm_compute;easy).
 eapply GzipReadA.error with (F:=F)(K:=K)(SPE:=SPE)(st:=st)(LB:=LB)(live:=live)(m0:=m0)(sav:=sav)(g:=g)(ma:=ma);try eassumption.
 intros m2 z20 z21 z22 z23 z24 z25 ST2q.
 pose proof ST2q as [_ [_ SC]].
 eapply evtF_cut;[eapply GzipSerializerStepsA.error_low with (v:=err)(f:=loc);first[eassumption|number]|]. intros ms ->.
 eapply (GzipStageA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV GE H0 RT);[exact ST2q|vm_compute;easy|].
 intros q20_0 q20_1 q20_2 q20_3 q20_4 q20_5 q20_6 q20_7 q20_8 q20_9 q20_10 q20_11 q20_12 ST2a. rewrite ret_pc_even by (vm_compute;easy).
 eapply evtF_cut;[eapply GzipSerializerStepsA.error_high|]. intros ms ->.
 eapply (GzipStageA.put F K SPE R st LB live m0 sav fk loc sp CTX FP BK SAV GE H0 RT);[exact ST2a|vm_compute;easy|].
 intros q21_0 q21_1 q21_2 q21_3 q21_4 q21_5 q21_6 q21_7 q21_8 q21_9 q21_10 q21_11 q21_12 ST2b. rewrite ret_pc_even by (vm_compute;easy).
 apply evtF_done. unfold done;do 14 eexists;split;[reflexivity|exact ST2b].
Qed.
End Values.
