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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamOutputA StreamWindowDefsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_serbytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamWindowPreA StreamWindowEmitDA StreamWindowEmitIA StreamReleaseA StreamDictionaryA.
Section Window.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(st:AsanCtrl.astate)(LB live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z).
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(BK:EntryKitA.lb_ablk LB)(SAV:Z.of_nat(cells_size sav)=104).
Hypotheses (H0:AMalloc_iface.AHEAP AI (ac_L F) R st LB m0)(RT:RtCellsA.rt_cellsA m0).
Let body:=B.state F R st LB live m0 sav fk loc sp.
Let S:=G.slot F. Let q:=shadow_of loc. Let qs:=shadow_of S. Let rsp:=ac_sp F-160.
Hypothesis GE:L.geometry F loc sp.
Local Ltac number:=unfold qs,q,rsp,S in *;L.numeric GE.
Local Ltac apart:=cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];repeat split;try exact I;number.
Local Notation win:=AddrAS.d_ser_win.
Hypothesis GS0:GlobShzA.glob_shz_tabA m0.
Variables (FR:bvmap 5 word)(gp:word).
Definition finish acc (ms:machine_state) :=
 exists ra sp' t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 fc m,
 ms=MS (mkR ra sp' gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz fk) s3 s4 s5 s6 s7 s8 s9 (wz q) (wz loc) t3 t4 t5 t6)
 FR (wz A_SER_REL) fc None m (seg_rom psegsAS) /\ frm0 fc /\ body acc m.
Hypotheses (RF:rng R loc 192)(RQ:rng R q 24)(RR:rng R rsp 160).
Local Ltac regions := repeat (apply Forall_cons;[unfold W.region;cbn [fst snd];number|]);apply Forall_nil.
Local Notation win_result:= (StreamDictionaryA.result loc sp).
Lemma returned acc m m' k N v bytes : body acc m -> win_result k N acc m m' v bytes ->
 24<=k -> k+4<=192 -> 0<=N<=8192 -> body acc m'.
Proof.
 intros B0 (_ & _ & _ & _ & _ & BUF & MU & WM & MI) K0 KH NZ.
 pose proof B0 as [_ SC _ _]. eapply (B.raw F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B0|exact MU|exact WM|exact MI| | |exact BUF].
 - regions.
 - eapply ASpPresSA.rw_cells_munchD;[exact SC|exact MU|change(disjoint_from([(win,win+32768);(loc+k,loc+k+4);(sp-N,sp)]) S 20);apart].
Qed.
Variables (fc:bv 32)(ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s8 s9 t3 t4 t5 t6:word).
Hypothesis FC:frm0 fc.
Let stage:=StreamStageA.stage F R st LB live m0 sav fk loc sp.
Local Ltac close_return MU GR MI SC :=
 apply evtF_done;unfold finish;do 26 eexists;split;[reflexivity|];split;[exact FC|assumption].
Lemma inflate acc m m' v bytes : body acc m -> win_result 80 4160 acc m m' v bytes ->
 evtF psegsAS R (finish(acc++DslZlib.ser_window(v,bytes)))
 (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz rsp) (wz v) a1 a2 a3 a4 a5 a6 a7 (wz fk) (wz S) s4 (wz win)(wz(S+8))(wz SHB)(wz(loc+80))(wz(qs+1))(wz q)(wz loc)t3 t4 t5 t6)
 FR (wz StreamWindowDefsA.A_WIN_I) fc None m' (seg_rom psegsAS)).
Proof.
 intros B0 RESULT. pose proof (returned _ _ _ _ _ _ _ B0 RESULT ltac:(lia) ltac:(lia) ltac:(lia)) as B1.
 destruct RESULT as (VR & BN & BY & LEN & WIN & BUF & MU0 & GR0 & MI0).
 eapply (StreamWindowEmitIA.ser_winIA _ R S qs sp (ac_lo F) win (loc+80) v bytes (wz 0) acc).
 - eapply (StreamWindowPreA.pre F K SPE R st LB live m0 sav fk loc sp CTX FP H0 RT GE GS0);[exact B1|lia|lia|exact VR|exact BN|exact BY|exact LEN|exact WIN].
 - intros until y28;intros MU GR MI ST SC.
   assert (B2:body(acc++DslZlib.ser_window(v,bytes)) m'0) by
    (eapply (StreamWindowPreA.after F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B1|exact MU|exact GR|exact MI|regions|apart|exact SC]).
   eapply (StreamReleaseA.inflate F K SPE R st LB live m0 sav fk loc sp CTX BK SAV GE RQ);[exact B2|].
   intros m2 H2. close_return MU GR MI SC.
Qed.
Lemma deflate acc m m' v bytes p b : stage true acc p b 0 m -> win_result 64 4128 acc m m' v bytes ->
 evtF psegsAS R (finish(acc++DslZlib.ser_window(v,bytes)))
 (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz rsp) (wz v) a1 a2 a3 a4 a5 a6 a7 (wz fk) (wz S) (wz(loc+64)) (wz win)(wz(S+8))(wz SHB)s8 s9 (wz q)(wz loc)t3 t4 t5 t6)
 FR (wz StreamWindowDefsA.A_WIN_D) fc None m' (seg_rom psegsAS)).
Proof.
 intros [B0 [_ (_ & _ & _ & _ & QS)]] RESULT. pose proof (returned _ _ _ _ _ _ _ B0 RESULT ltac:(lia) ltac:(lia) ltac:(lia)) as B1.
 destruct RESULT as (VR & BN & BY & LEN & WIN & BUF & MU0 & GR0 & MI0).
 eapply (StreamWindowEmitDA.ser_winDA _ R S qs sp (ac_lo F) win (loc+64) v rsp bytes (wz 0) acc).
 - eapply (StreamWindowPreA.pre F K SPE R st LB live m0 sav fk loc sp CTX FP H0 RT GE GS0);[exact B1|lia|lia|exact VR|exact BN|exact BY|exact LEN|exact WIN].
 - number.
 - pose proof(proj1 CTX) as (_ & _ & _ & AB & HI & _);unfold rsp;lia.
 - number.
 - eapply ASpPresSA.rw_cells_munchD;[exact QS|exact MU0|apart].
 - eapply rng_sub;[exact RR|lia|lia].
 - intros until y28;intros MU GR MI ST SC SL.
   assert (B2:body(acc++DslZlib.ser_window(v,bytes)) m'0) by
    (eapply (StreamWindowPreA.after F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B1|exact MU|exact GR|exact MI|regions|apart|exact SC]).
   eapply (StreamReleaseA.deflate F K SPE R st LB live m0 sav fk loc sp CTX BK SAV GE RQ);[exact B2|].
   intros m2 H2. close_return MU GR MI SC.
Qed.
End Window.
