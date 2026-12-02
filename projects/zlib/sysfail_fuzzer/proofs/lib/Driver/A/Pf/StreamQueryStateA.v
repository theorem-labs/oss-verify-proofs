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
Section Query.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(st:AsanCtrl.astate)(LB live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z).
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(BK:EntryKitA.lb_ablk LB)(SAV:Z.of_nat(cells_size sav)=104).
Hypotheses (H0:AMalloc_iface.AHEAP AI (ac_L F) R st LB m0)(RT:RtCellsA.rt_cellsA m0).
Let body:=B.state F R st LB live m0 sav fk loc sp.
Let S:=G.slot F. Let q:=shadow_of loc. Let qs:=shadow_of S. Let rsp:=ac_sp F-160.
Hypothesis GE:L.geometry F loc sp.
Local Ltac number:=unfold qs,q,rsp,S in *;L.numeric GE.
Local Ltac apart:=cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];repeat split;try exact I;number.
Lemma pre bs m N ra fc : body bs m -> 0<N<=8192 -> bv_unsigned ra mod 2=0 -> frm0 fc ->
 A_irwStmt.zi_preA m (sp-N) (wz sp) ra fc N /\ rng R (bv_unsigned(wz sp)-N) N.
Proof.
 intros B0 BD RA FC. pose proof B0 as [[PL HA KP WM MI ST CZ UZ REC WR TA SV] _ _ _].
 pose proof (B.runtime F R st LB live m0 sav fk loc sp m bs H0 RT B0) as RT1.
 pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (_ & _ & DL & SP & WIN & _ & MAX & _).
 pose proof (G.geometry F K SPE LB live fk loc sp CTX PL) as (_ & AL & _ & _ & LOW & _).
 pose proof (proj1 CTX) as (_ & LOW0 & _). pose proof (@ATOP_lo rc) as AL0.
 pose proof FP as (RST & _). pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SE & _). pose proof (ASpKitFSA.al_top_speSA F K SPE CTX) as AH.
 unfold A_irwStmt.zi_preA. rewrite unsigned_lit by lia. split.
 - split;[exact MI|]. split;[exact RT1|]. split.
   + destruct ST as (ST0 & ST1 & BY);split;[lia|];split;[lia|intros a A;apply BY;lia].
   + split;[lia|]. split;[number|]. split;[unfold HIGHMEM_LO;lia|]. split;[lia|]. split;[Z.div_mod_to_equations;lia|]. split;[|auto].
     unfold stk_shz0 in *. eapply ShadowKitA.shz0_sub;[| | | | |exact CZ];lia.
 - eapply rng_sub;[exact RST|lia|destruct SE;lia].
Qed.
Lemma leaf df bs p b n m m' : StreamStageA.stage F R st LB live m0 sav fk loc sp df bs p b n m ->
 munch [(sp-16,sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
 StreamStageA.stage F R st LB live m0 sav fk loc sp df bs p b n m'.
Proof.
 intros [B0 [CL LC]] MU WM MI. split.
 - eapply (StructuredStateA.same F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B0|exact MU|exact WM|exact MI|constructor;[left;cbn;number|constructor]|apart|apart].
 - split;[eapply StreamCleanA.after;[exact CL|exact MU|apart]|]. eapply StreamLocalsA.carry;[exact LC|exact MU|unfold StreamLocalsA.untouched;repeat split;try exact I;number].
Qed.
End Query.
