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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdPendingA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamLeafA StreamOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateApi2.
Section Pending.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(d:DS)(st:PStateA)(c:vmc)
 (LA LBL:list (AsanCtrl.aptr*Z*Z))(errv:word)(live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z)
 (FR:bvmap 5 word)(fc:bv 32)(ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word).
Let LB:=LBa F LA LBL. Let lm:=LibRepA.bmapA (d_blocks d) LBL.
Let stage:=StreamStageA.stage F R (psa_m st) LB live m0 sav fk loc sp.
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(MO:MemInvAo LR HP AI F R d st m0 c LA LBL errv).
Hypotheses (BK:EntryKitA.lb_ablk LB)(SAV:Z.of_nat(cells_size sav)=104)(GE:L.geometry F loc sp).
Hypotheses (H0:AMalloc_iface.AHEAP AI (ac_L F) R (psa_m st) LB m0)(RT:RtCellsA.rt_cellsA m0).
Hypotheses (RA:bv_unsigned ra mod 2=0)(FC:frm0 fc).
Variable (slot:N) (z:zstrm) (hn:Z).
Let pv:=nthN slot (pws c) 0.
Hypothesis HI:(slot<16)%N.
Let ret:=StreamLeafA.ret sp FR ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Local Ltac floor_bound := pose proof(proj1 CTX) as (_ & Q0 & _);pose proof(L.stack_limits _ _ _ GE) as (I0 & R0 & Hsp);lia.
Local Ltac start df acc m p b n NTH F0 :=
 pose proof F0 as [B0 [CLEAN CUR]];pose proof B0 as [[PL HEAP KP WM MI _ _ _ _ _ _ _] _ _ _];
 pose proof (StreamCleanA.library F K SPE R d st m0 c LA LBL errv CTX MO fk loc sp live m PL HEAP CLEAN KP WM) as LIB0;
 pose proof (ObjectMemoryA.membership F R (psa_m st) LB live m0 sav fk loc sp acc m B0) as INC;
 pose proof (StreamQueryStateA.pre F K SPE R (psa_m st) LB live m0 sav fk loc sp CTX FP H0 RT GE acc m 16 ra fc B0 ltac:(lia) RA FC) as [PRE0 FRAME].
Local Ltac geom := pose proof(L.stack_limits _ _ _ GE) as (? & ? & ?);pose proof (proj1 CTX) as (_ & ? & _ & ? & ? & _);pose proof(@ATOP_lo rc);try rewrite unsigned_lit by lia;L.numeric GE.
Local Ltac apart := cbn [app disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];repeat split;try exact I;geom.
Local Ltac regions := repeat (apply Forall_cons;[unfold W.region;cbn [fst snd];geom|]);apply Forall_nil.
Lemma pending ds acc m : nthN slot (d_h d) h_empty={|h_kind:=K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
 stage true acc 0 0 0 m -> let '(v,p,b):=DeflateApi2.deflatePending14_m ds in
 evtF psegsAS R (ret v (fun m'=> -2^31<=v<2^31 /\ 0<=p<2^32 /\ -2^31<=b<2^31 /\ stage true acc p b 0 m'))
 (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz(loc+32))(wz(loc+48)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAS.f_deflatePending) fc None m (seg_rom psegsAS)).
Proof.
 intros NTH F0. start true acc m 0 0 0 NTH F0.
 destruct (StreamObjectsA.deflate F m d (pws c) LA LBL slot z hn LIB0 HI ds NTH) as (ha & OBJ & REP & TR & NUL).
 pose proof FP as (_ & _ & RI & RS & _). destruct CUR as (P & BT & L0 & PTR & QS).
 pose proof (StreamOutputA.cell F K SPE R (psa_m st) LB live m0 sav fk loc sp acc m 4 0 CTX FP B0 ltac:(lia) P) as PS.
 pose proof (StreamOutputA.cell F K SPE R (psa_m st) LB live m0 sav fk loc sp acc m 6 0 CTX FP B0 ltac:(lia) BT) as BS.
 destruct P as [PD PH],BT as [BD BH]. destruct (G.geometry F K SPE LB live fk loc sp CTX PL) as (AL & POS & _).
 destruct (A.deflate F R (psa_m st) m live pv (sp-16) LA LBL (d_blocks d) INC HEAP OBJ ltac:(floor_bound) ds (wz sp) 16 RI RS FRAME) as [AP FPR].
 pose proof (ZdPendingA2.deflatePending_stmtA_ok R lm ha m FR fc ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
 (sp-16) pv (loc+32) (loc+48) z ds (wz 0) (wz 0) REP PRE0 AP FPR PD BD
 ltac:(clear -AL;Z.div_mod_to_equations;lia) ltac:(clear -AL;Z.div_mod_to_equations;lia)
 ltac:(geom) ltac:(geom) ltac:(geom) ltac:(geom) ltac:(left;lia)) as EX.
 specialize (EX ltac:(intros x H;apply (StreamOutputA.separated F K SPE R (psa_m st) LA LBL live m0 sav fk loc sp acc m pv (d_blocks d) _ CTX B0 OBJ);right;lia) PS BS).
 destruct (DeflateApi2.deflatePending14_m ds) as [[v p] b] eqn:EQ. eapply evtF_cut;[exact EX|].
 intros ms (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & FNEW & VB & MU & WM1 & MI1 & _ & _ & _ & _ & PB & BB & PNEW & BNEW).
 assert (OUT: (if v=?Z_STREAM_ERROR then wz 0 else wz p)=wz p /\ (if v=?Z_STREAM_ERROR then wz 0 else wz b)=wz b).
 { unfold DeflateApi2.deflatePending14_m in EQ. destruct (Deflate.deflateStateCheck ds);[|destruct (negb _)];injection EQ as <- <- <-;split;reflexivity. }
 destruct OUT as [VP VL]. rewrite VP in PNEW;rewrite VL in BNEW. rewrite unsigned_lit in MU by geom.
 apply evtF_done;unfold ret,StreamLeafA.ret;do 16 eexists;split;[reflexivity|];split;[exact FNEW|];split;[exact VB|];split;[exact PB|];split;[exact BB|];split.
 - eapply (StructuredStateA.same F K SPE R (psa_m st) LB live m0 sav fk loc sp CTX BK SAV);[exact B0|exact MU|exact WM1|exact MI1|regions|apart|apart].
 - split;[eapply StreamCleanA.after;[exact CLEAN|exact MU|apart]|].
   destruct L0 as [LD LH]. unfold StreamLocalsA.live,StreamLocalsA.cell4;cbn beta iota zeta.
   Ltac kept_cell H MU := eapply ASpPresSA.rw_cells_munchD;[exact H|exact MU|apart].
   split;[split;[exact PNEW|kept_cell PH MU]|]. split;[split;[exact BNEW|kept_cell BH MU]|].
   split;[split;[kept_cell LD MU|kept_cell LH MU]|]. split;[kept_cell PTR MU|kept_cell QS MU].
Qed.
End Pending.
