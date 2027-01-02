(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require DictAsan.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_igdwStmt A_igdwStmtGD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdGetDictA2 ZdStmt2GDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_aefXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerRestoreA.
Local Notation win:=AddrAS.d_ser_win.
Section Dictionary.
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
Local Ltac start df acc m p b n sz NTH F0 :=
 pose proof F0 as [B0 [CLEAN CUR]];pose proof B0 as [[PL HEAP KP WM MI _ _ _ _ _ _ _] _ _ _];
 pose proof (StreamCleanA.library F K SPE R d st m0 c LA LBL errv CTX MO fk loc sp live m PL HEAP CLEAN KP WM) as LIB0;
 pose proof (ObjectMemoryA.membership F R (psa_m st) LB live m0 sav fk loc sp acc m B0) as INC;
 pose proof (StreamQueryStateA.pre F K SPE R (psa_m st) LB live m0 sav fk loc sp CTX FP H0 RT GE acc m sz ra fc B0 ltac:(lia) RA FC) as [PRE0 FRAME].
Local Ltac geom := pose proof(L.stack_limits _ _ _ GE) as (? & ? & ?);pose proof (proj1 CTX) as (_ & ? & _ & ? & ? & _);pose proof(@ATOP_lo rc);try rewrite unsigned_lit by lia;L.numeric GE.
Local Ltac apart := cbn [app disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];repeat split;try exact I;geom.
Local Ltac regions := repeat (apply Forall_cons;[unfold W.region;cbn [fst snd];geom|]);apply Forall_nil.
Let domain k N:=[(win,win+32768);(loc+k,loc+k+4);(sp-N,sp)].
Hypothesis GS0:GlobShzA.glob_shz_tabA m0.
Lemma buffer_state acc m : B.state F R (psa_m st) LB live m0 sav fk loc sp acc m ->
 SerializerRestoreA.dictionary_storage m /\ A_irwStmt.slice_okIA R m win 32768.
Proof.
 intro B0. pose proof B0 as [_ _ _ BU]. split;[exact BU|].
 pose proof (ObjectMemoryA.globals F K SPE R (psa_m st) LB live m0 sav fk loc sp CTX acc m GS0 B0) as GS.
 pose proof FP as (_ & _ & RI & RS & _). exact (StreamOutputA.dictionary_slice R m GS RI RS).
Qed.
Definition result (k N:Z) (acc:list Z) (m m':mem) (v:Z) (bs:list Z) :=
 -2^31<=v<2^31 /\ 0<=zlength bs<=32768 /\ Forall (fun b=>0<=b<256) bs /\
 rw_cells psegsAS m' (loc+k) [C4 (if v=?Z_OK then wz(zlength bs) else wz 0)] /\
 bytes_at psegsAS m' win (Stdio.to_bytes bs) /\ SerializerRestoreA.dictionary_storage m' /\
 munch (domain k N) m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m'.
Lemma stored bs junk (m':mem) : 0<=zlength bs<=32768 ->
 rw_cells psegsAS m' win [CB (length bs) (Stdio.to_bytes bs);CB (Z.to_nat(32768-zlength bs)) junk] ->
 bytes_at psegsAS m' win (Stdio.to_bytes bs) /\ SerializerRestoreA.dictionary_storage m'.
Proof.
 intros BS CEL. split.
 - pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegsAS m' win [CB (length bs) (Stdio.to_bytes bs)] [CB (Z.to_nat(32768-zlength bs)) junk]) CEL)) as BC.
   pose proof (SysStep.rw_cells_bytes_at _ _ _ _ BC) as BY. cbn [cells_bytes cbytes] in BY;rewrite app_nil_r in BY;exact BY.
 - unfold zlength in *. rewrite Z2Nat.inj_sub, Nat2Z.id in CEL by lia.
   exists (Stdio.to_bytes bs++junk);exact (A_aefXF.aefx_cb_join m' win 32768 (length bs) (Stdio.to_bytes bs) junk CEL ltac:(apply Nat2Z.inj_le;change (Z.of_nat(length bs)<=32768);lia)).
Qed.
Lemma inflate ist acc m pp bb : nthN slot (d_h d) h_empty={|h_kind:=K_INF;h_p:=Some (ZO_inf z ist);h_n:=hn|} ->
 stage false acc pp bb 0 m ->
 let '(v,bs):=InflateApi2.inflateGetDictionary_m ist in evtF psegsAS R (ret v (fun m'=>result 80 4160 acc m m' v bs))
 (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz win) (wz(loc+80)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAS.f_inflateGetDictionary) fc None m (seg_rom psegsAS)).
Proof.
 intros NTH F0. start false acc m pp bb 0 4160 NTH F0.
  destruct (StreamObjectsA.inflate F m d (pws c) LA LBL slot z hn LIB0 HI ist NTH) as (ha & O0 & REP & CAR).
 pose proof FP as (_ & _ & RI & RS & _).
 pose proof CUR as LEN.
 pose proof (StreamOutputA.cell F K SPE R (psa_m st) LB live m0 sav fk loc sp acc m 10 0 CTX FP B0 ltac:(lia) LEN) as LS.
 destruct LEN as [LD LH]. destruct (buffer_state _ _ B0) as [(junk & BUF) WS].
 destruct (G.geometry F K SPE LB live fk loc sp CTX PL) as (AL & _).
 destruct (A.inflate F R (psa_m st) m live pv (sp-4160) LA LBL (d_blocks d) INC HEAP O0 ltac:(floor_bound) ist (wz sp) 4160 RI RS FRAME) as [AP FPR].
 pose proof (DictAsan.dictionary2 AsanCalleeR6a.asan_memcpy_run6aR_ok R m lm ha FR fc ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (sp-4160) pv win (loc+80) 32768 z ist junk (wz 0) REP PRE0 AP FPR CAR BUF ltac:(lia) ltac:(lia) LD ltac:(right;split;lia) ltac:(geom) ltac:(geom) ltac:(geom)) as EX.
 specialize (EX ltac:(intros x H;apply (StreamOutputA.separated F K SPE R (psa_m st) LA LBL live m0 sav fk loc sp acc m pv (d_blocks d) _ CTX B0 O0);lia) ltac:(geom) WS LS).
 destruct (InflateApi2.inflateGetDictionary_m ist) as [v bs] eqn:EQ. eapply evtF_cut;[exact EX|].
 intros ms (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & FNEW & VB & MU & WM1 & MI1 & _ & _ & _ & _ & LN & SZ & FB & junk' & BY).
 assert (SEM:0<=zlength bs<=32768) by (unfold zlength in *;lia).
 destruct (stored bs junk' _ SEM BY) as [BS BUF']. rewrite unsigned_lit in MU by geom.
 apply evtF_done;unfold ret,StreamLeafA.ret;do 16 eexists;split;[reflexivity|];split;[exact FNEW|].
 unfold result;repeat (split;[assumption|]);assumption.
Qed.
Lemma deflate ds acc m pp bb : nthN slot (d_h d) h_empty={|h_kind:=K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
 stage true acc pp bb 0 m ->
 let '(v,bs):=DeflateApi2.deflateGetDictionary_m ds in evtF psegsAS R (ret v (fun m'=>result 64 4128 acc m m' v bs))
 (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz win) (wz(loc+64)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAS.f_deflateGetDictionary) fc None m (seg_rom psegsAS)).
Proof.
 intros NTH F0. start true acc m pp bb 0 4128 NTH F0.
  destruct (StreamObjectsA.deflate F m d (pws c) LA LBL slot z hn LIB0 HI ds NTH) as (ha & O0 & REP & TR & NUL).
 pose proof FP as (_ & _ & RI & RS & _).
 destruct CUR as (_ & _ & LEN & _).
 pose proof (StreamOutputA.cell F K SPE R (psa_m st) LB live m0 sav fk loc sp acc m 8 0 CTX FP B0 ltac:(lia) LEN) as LS.
 destruct LEN as [LD LH]. destruct (buffer_state _ _ B0) as [(junk & BUF) WS].
 destruct (G.geometry F K SPE LB live fk loc sp CTX PL) as (AL & _).
 destruct (A.deflate F R (psa_m st) m live pv (sp-4128) LA LBL (d_blocks d) INC HEAP O0 ltac:(floor_bound) ds (wz sp) 4128 RI RS FRAME) as [AP FPR].
 pose proof (ZdGetDictA2.deflateGetDictionary_stmtA2_ok R lm ha m FR fc ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (sp-4128) pv win (loc+64) 32768 z ds junk (wz 0) REP PRE0 AP FPR BUF ltac:(lia) ltac:(lia) LD ltac:(clear -AL;Z.div_mod_to_equations;lia) ltac:(right;split;lia) ltac:(geom) ltac:(geom) ltac:(geom)) as EX.
 specialize (EX ltac:(intros x H;apply (StreamOutputA.separated F K SPE R (psa_m st) LA LBL live m0 sav fk loc sp acc m pv (d_blocks d) _ CTX B0 O0);lia) ltac:(geom) WS LS).
 pose proof REP as (actual & _ & _ & _ & _ & _ & RDI). destruct (ZdNoGuardU.rdi_window_facts _ _ RDI) as (_ & _ & _ & GD). specialize (EX GD).
 destruct (DeflateApi2.deflateGetDictionary_m ds) as [v bs] eqn:EQ. eapply evtF_cut;[exact EX|].
 intros ms (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & FNEW & VB & MU & WM1 & MI1 & _ & _ & _ & _ & LN & SZ & FB & junk' & BY).
 assert (SEM:0<=zlength bs<=32768) by (unfold zlength in *;lia).
 destruct (stored bs junk' _ SEM BY) as [BS BUF']. rewrite unsigned_lit in MU by geom.
 apply evtF_done;unfold ret,StreamLeafA.ret;do 16 eexists;split;[reflexivity|];split;[exact FNEW|].
 unfold result;repeat (split;[assumption|]);assumption.
Qed.
End Dictionary.
