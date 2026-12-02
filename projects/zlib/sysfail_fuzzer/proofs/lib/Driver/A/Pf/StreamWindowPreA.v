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
Lemma pre acc m lp v bytes : body acc m -> loc<=lp -> lp+4<=loc+192 ->
 -2^31<=v<2^31 -> 0<=zlength bytes<=32768 -> Forall(fun b=>0<=b<256) bytes ->
 rw_cells psegsAS m lp [C4(if v=?Z_OK then wz(zlength bytes) else wz 0)] ->
 bytes_at psegsAS m win (Stdio.to_bytes bytes) ->
 StreamWindowDefsA.win_preA R S qs sp (ac_lo F) win lp v bytes (wz 0) acc m.
Proof.
 intros B0 L0 L1 V BN BY LEN WIN. pose proof B0 as [[PL HA KP WM MI ST CZ UZ REC WR TA SV] SC SQ BF].
 destruct (SerializerOutputA.location F K SPE CTX R FP) as (S8 & HIGH & S47 & SEP & SLO & NN & RS & RQ & _).
 pose proof (G.geometry F K SPE LB live fk loc sp CTX PL) as (_ & SP32 & _ & _ & ROOM & TOP & _).
 pose proof (proj1 CTX) as (_ & LOW & _ & AB & MAX & _). pose proof(@ATOP_lo rc) as TL.
 pose proof FP as (RST & _ & RI & RSI & _). pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SE & _).
 pose proof (ASpKitFSA.al_top_speSA F K SPE CTX) as AH.
 pose proof (D.ranges F K SPE LB live fk loc sp CTX PL R FP) as (RF & _).
 destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STACK _].
 pose proof (B.runtime F R st LB live m0 sav fk loc sp m acc H0 RT B0) as [BASE _].
 pose proof (ObjectMemoryA.globals F K SPE R st LB live m0 sav fk loc sp CTX acc m GS0 B0) as GS.
 pose proof (StreamOutputA.dictionary_slice R m GS RI RSI) as SL.
 split;[exact S8|]. split;[exact HIGH|]. split;[exact S47|]. split;[reflexivity|]. split;[exact SEP|].
 split;[Z.div_mod_to_equations;lia|]. split;[unfold HIGHMEM_LO;lia|]. split;[lia|]. split;[lia|]. split;[right;number|].
 split;[exact MI|]. split;[exact STACK|]. split;[exact BASE|]. split;[exact SQ|]. split;[exact SC|].
 split;[lia|]. split;[exact(proj2 BN)|]. split;[exact BY|]. split;[exact LEN|]. split;[exact WIN|]. split;[lia|]. split;[change (win+zlength bytes<=AddrAS.img_hi);lia|].
 split;[change (0<zlength bytes -> shz psegsAS m win (zlength bytes));intro N;exact(proj1(SL win (zlength bytes) ltac:(lia) ltac:(lia) N))|]. split;[exact RS|]. split;[exact RQ|].
 split;[eapply rng_sub;[exact RST|lia|destruct SE;lia]|]. split;[exact RI|]. split;[eapply rng_sub;[exact RF|lia|lia]|].
 change (0<zlength bytes -> rng R (Z.shiftr win 3+SHB) (Z.of_nat(nshz win (zlength bytes)))). intro N;rewrite ShzArithA.nshz_val by lia. eapply rng_sub;[exact RSI| |];unfold shadow_of,SHB;rewrite !Z.shiftr_div_pow2 by lia;change(2^3) with 8;Z.div_mod_to_equations;lia.
Qed.
Lemma after acc m m' ef v bs : body acc m -> munch ef m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
 Forall (fun i:Z*Z=>W.region F loc sp (fst i)(snd i)) ef -> disjoint_from ef win 32768 ->
 A_serU32A.scellsA m' S (acc++DslZlib.ser_window(v,bs)) -> body (acc++DslZlib.ser_window(v,bs)) m'.
Proof. intros B0 MU WM MI AL DIS SC. eapply (B.raw F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B0|exact MU|exact WM|exact MI|exact AL|exact SC|eapply B.buffer_after;[exact B0|exact MU|exact DIS]]. Qed.
End Window.
