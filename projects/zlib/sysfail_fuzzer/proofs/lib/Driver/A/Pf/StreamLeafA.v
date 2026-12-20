(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBound Require ReadBoundAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require BitsAsan.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdStmtA A_dbStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
Module A:=StreamAccessA.
Section Leaf.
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
Definition ret (v:Z) (P:mem->Prop) (ms:machine_state):=
 exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fc' m',
 ms=MS (mkR ra (wz sp) gp (wz RATP_A) t0' t1' t2' s0 s1 (wz v) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR (ret_pc ra) fc' None m' (seg_rom psegsAS) /\ frm0 fc' /\ P m'.
Let initial addr m v1 :=
 MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) v1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz addr) fc None m (seg_rom psegsAS).
Local Ltac floor_bound := pose proof(proj1 CTX) as (_ & Q0 & _);pose proof(L.stack_limits _ _ _ GE) as (I0 & R0 & Hsp);lia.
Local Ltac start df acc m p b n NTH F0 :=
 pose proof F0 as [B0 [CLEAN CUR]];pose proof B0 as [[PL HEAP KP WM MI _ _ _ _ _ _ _] _ _ _];
 pose proof (StreamCleanA.library F K SPE R d st m0 c LA LBL errv CTX MO fk loc sp live m PL HEAP CLEAN KP WM) as LIB0;
 pose proof (ObjectMemoryA.membership F R (psa_m st) LB live m0 sav fk loc sp acc m B0) as INC;
 pose proof (StreamQueryStateA.pre F K SPE R (psa_m st) LB live m0 sav fk loc sp CTX FP H0 RT GE acc m 16 ra fc B0 ltac:(lia) RA FC) as [PRE0 FRAME].
Local Ltac finish MU FNEW :=
 intros;rewrite unsigned_lit in MU by (pose proof(@ATOP_lo rc);pose proof(proj1 CTX) as (_ & _ & _ & AB0 & AB & _);floor_bound);
 apply evtF_done;unfold ret;do 16 eexists;split;[reflexivity|];split;[exact FNEW|];split;[assumption|];
 eapply (StreamQueryStateA.leaf F K SPE R (psa_m st) LB live m0 sav fk loc sp CTX BK SAV GE);eassumption.
Lemma mark ist acc m : nthN slot (d_h d) h_empty={|h_kind:=K_INF;h_p:=Some (ZO_inf z ist);h_n:=hn|} ->
 stage false acc 0 0 0 m ->
 evtF psegsAS R (ret (InflateApi2.inflateMark_m ist) (fun m' => -2^63<=InflateApi2.inflateMark_m ist<2^63 /\ stage false acc 0 0 0 m'))
 (initial AddrAS.f_inflateMark m a1).
Proof.
 intros NTH F0. start false acc m 0 0 0 NTH F0.
 destruct (StreamObjectsA.inflate F m d (pws c) LA LBL slot z hn LIB0 HI ist NTH) as (ha & OBJ & REP & _).
 pose proof FP as (_ & _ & RI & RS & _).
 destruct (A.inflate F R (psa_m st) m live pv (sp-16) LA LBL (d_blocks d) INC HEAP OBJ ltac:(floor_bound) ist (wz sp) 16 RI RS FRAME) as [AP FPR].
 unfold initial. eapply evtF_cut.
 { eapply (BitsAsan.mark R m lm ha FR fc) with (lo:=sp-16)(z:=z)(ist:=ist);[exact REP|exact PRE0|exact AP|exact FPR]. }
 intros ms [BOUND POST]. destruct POST as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & FNEW & MU & WM1 & MI1 & _).
 finish MU FNEW.
Qed.
Lemma bound ds acc m p b n : nthN slot (d_h d) h_empty={|h_kind:=K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
 stage true acc p b n m -> let v:=A_dbStmt.dboundA (d_t d) ds 0 in
 evtF psegsAS R (ret v (fun m'=>0<=v<2^64 /\ stage true acc p b n m')) (initial AddrAS.f_deflateBound m (wz 0)).
Proof.
 intros NTH F0 v. start true acc m p b n NTH F0.
 destruct (StreamObjectsA.deflate F m d (pws c) LA LBL slot z hn LIB0 HI ds NTH) as (ha & OBJ & REP & TR & NUL).
 pose proof FP as (_ & _ & RI & RS & _).
 destruct (A.deflate F R (psa_m st) m live pv (sp-16) LA LBL (d_blocks d) INC HEAP OBJ ltac:(floor_bound) ds (wz sp) 16 RI RS FRAME) as [AP FPR].
 assert (LA_IN:forall blk,In blk LA -> In (to_ablock blk) live).
 { intros blk IN. eapply INC,A_minvA.In_LBa_l,in_or_app;right;apply in_or_app;left;exact IN. }
 unfold initial. eapply evtF_cut.
 { eapply (ReadBoundAsan.lower R lm ha LA (d_t d) m FR fc) with (lo:=sp-16)(z:=z)(ds:=ds);
   [exact REP|exact TR|exact NUL|exact PRE0|exact AP|exact FPR| | |lia].
   - intros blk IN. exact (A.slicing F R (psa_m st) m live HEAP blk (LA_IN blk IN)).
   - intros blk IN. left. exact (A.below F R (psa_m st) m live (sp-16) HEAP ltac:(floor_bound) blk (LA_IN blk IN)). }
 intros ms (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & FNEW & BND & MU & WM1 & MI1 & _).
 finish MU FNEW.
Qed.
End Leaf.
