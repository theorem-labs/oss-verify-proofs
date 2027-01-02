(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerBodyA SerializerRangesA SerializerRegionA SerializerWritesA StructuredLayoutA StructuredStateA MessageStringA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_strlenA A_zallocA EntryKitA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA GlobRelroHeapA Callee6a CalleeI6a CalleeF6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS RoLitSA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_gz_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Opaque Z.to_nat.
Module B:=SerializerBodyA.
Module D:=SerializerRangesA.
Module G:=SerializerRegionA.
Module W:=SerializerWritesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StringCharactersA.
Section Text.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(st:AsanCtrl.astate)(LB live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z).
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(BK:EntryKitA.lb_ablk LB)(SAV:Z.of_nat(cells_size sav)=104).
Hypotheses (H0:AMalloc_iface.AHEAP AI (ac_L F) R st LB m0)(RT:RtCellsA.rt_cellsA m0).
Let body:=B.state F R st LB live m0 sav fk loc sp.
Lemma ready s m p str pad : body s m -> StringCharactersA.chars R m p str pad ->
 p+Z.of_nat(length str)+1+Z.of_nat(length pad)<=ac_lo F ->
 (p+Z.of_nat(length str)+1+Z.of_nat(length pad)<=SHB \/ HIGHMEM_LO<=p) /\
 forall m',munch [(sp-48,sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
 stk psegsAS m' (ac_lo F) (sp-48) -> A_strlenA.strlen_okA R m' (sp-48) p str pad.
Proof.
 intros B0 (POS & BY & NN & SZ & PAD & SH & AW & RP & RS) END.
 pose proof B0 as [[PL HA KP WM MI ST CZ UZ REC WR TA SS] SC SQ DI].
 pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (_ & _ & LA & TS & DW & _ & HI & _).
 pose proof (StructuredLayoutA.locate F K SPE LB live fk loc sp CTX PL) as GE.
 pose proof (ASpKitFSA.al_top_speSA F K SPE CTX) as ALTOP. pose proof (proj1 CTX) as (_ & LOW & _);pose proof (@ATOP_lo rc) as AL. pose proof FP as (RSP & _ & RI & _).
 pose proof AW as [AM _];unfold amem_rng in AM. split;[destruct AM as [[_ L]|[L _]];[left|right];lia|].
 intros m' MU GR MI' ST'. assert (G0:ac_lo F+8192<=sp /\ sp<=ac_sp F) by (split;StructuredLayoutA.numeric GE).
 assert (SHL:forall a n,0<=a->0<n->a+n<=2^47->shadow_of a+Z.of_nat(nshz a n)<=sp-48).
 { intros. rewrite ShzArithA.nshz_val by lia. rewrite ShzArithA.shadow_of_div. unfold SHB. pose proof (ShzArithA.div8_bounds (a+n-1)). lia. }
 assert (B1:body s m').
 { eapply (StructuredStateA.same F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B0|exact MU|exact GR|exact MI'| | |].
   - constructor;[left;cbn;lia|constructor].
   - cbn [disjoint_from];split;[right;StructuredLayoutA.numeric GE|exact I].
   - cbn [disjoint_from];split;[left;StructuredLayoutA.numeric GE|exact I]. }
 pose proof B1 as [[_ HA1 _ _ _ _ Z1 _ _ _ _ _] _ _ _].
 assert (BY':bytes_at psegsAS m' p (str++Z_to_bv 8 0::pad)).
 { eapply bytes_at_transport;[exact BY|exact MU|]. cbn [disjoint_from]. rewrite length_app;cbn [length];split;[left;lia|exact I]. }
 unfold A_strlenA.strlen_okA. split.
 { pose proof (bytes_at_rdn psegsAS m' p _ 0 (length (str++Z_to_bv 8 0::pad)) BY' ltac:(lia)) as RD.
   rewrite Z.add_0_r in RD. cbn [skipn] in RD. rewrite firstn_all,length_app in RD;exact RD. }
 split;[exact NN|]. split;[rewrite Z.add_assoc in SZ;exact SZ|]. split;[lia|]. split;[lia|]. split.
 - eapply A_uwbodyFS.shz_munch;[lia|lia|exact SH|exact MU|]. cbn [disjoint_from];split;[left;apply SHL;lia|exact I].
 - split;[eapply A_uwbodyFS.asan_win_wmono;[exact AW|exact GR]|].
   split;[eapply B.runtime;[exact H0|exact RT|exact B1]|]. split;[eapply GlobRelroHeapA.rtsl_heapA;exact HA1|].
   split;[exact MI'|]. unfold Callee6a.AM_STK. split;[unfold HIGHMEM_LO;lia|]. split;[lia|]. split.
   + unfold stk_shz0 in *. eapply ShadowKitA.shz0_sub;[| | | | |exact Z1];lia.
   + split;[eapply A_zallocA.stk_mapped;[exact ST'|lia|lia|lia]|]. split;[left;lia|].
     split;[exact RI|]. split;[eapply rng_sub;[exact RSP|lia|pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SE & _);destruct SE;lia]|].
     split;[exact RP|exact RS].
Qed.
End Text.
