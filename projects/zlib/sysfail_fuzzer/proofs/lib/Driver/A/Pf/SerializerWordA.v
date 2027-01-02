(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerBodyA SerializerWritesA SerializerPreparedA SerializerOutputA SerializerRangesA SerializerRegionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serU32A EntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Opaque Z.to_nat.
Module B:=SerializerBodyA.
Module G:=SerializerRegionA.
Module D:=SerializerRangesA.
Module W:=SerializerWritesA.
Section Word.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(st:AsanCtrl.astate)(LB live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z).
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(BK:EntryKitA.lb_ablk LB)(SAV:Z.of_nat(cells_size sav)=104).
Hypotheses (H0:AMalloc_iface.AHEAP AI (ac_L F) R st LB m0)(RT:RtCellsA.rt_cellsA m0).
Let body:=B.state F R st LB live m0 sav fk loc sp.
Let S:=G.slot F.
Definition writes := [(sp-16,sp);(S,S+20)].
Lemma put (Q:machine_state->Prop) (v:Z) s m (r1 gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32) :
 body s m -> bv_unsigned r1 mod 2=0 ->
 (forall (m':mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28:word),
  munch writes m m' -> wmono psegsAS m m' -> body (s++ser_u32 v) m' ->
  evtF psegsAS R Q (MS (mkR r1 (wz sp) gp tp y5 y6 y7 s0 s1 y10 y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 t4 t5 t6) fr (ret_pc r1) fc None m' (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR r1 (wz sp) gp tp t0 t1 t2 s0 s1 (wz S)(wz v) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_dsl_ser_u32) fc None m (seg_rom psegsAS)).
Proof.
 intros B0 RA CT. pose proof B0 as [[PL HA KP WM MI ST CZ UZ REC WR TA SV] SC SQ BF].
 destruct (SerializerOutputA.location F K SPE CTX R FP) as (S8 & HIGH & S47 & SEP & SLO & NN & RS & RQ & _).
 pose proof (G.geometry F K SPE LB live fk loc sp CTX PL) as (_ & SP32 & _ & _ & ROOM & TOP & _).
 pose proof (proj1 CTX) as (_ & LOW & _ & AB & MAX & _). pose proof (@ATOP_lo rc) as TL.
 pose proof FP as (RST & _ & RI & _).
 pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SE & _).
 pose proof (ASpKitFSA.al_top_speSA F K SPE CTX) as AH.
 destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [ST' _].
 pose proof (B.runtime F R st LB live m0 sav fk loc sp m s H0 RT B0) as [SHB0 _].
 eapply (A_serU32A.ser_u32A Q R S (shadow_of S) v sp (ac_lo F) s m);
  [exact S8|exact HIGH|exact S47|reflexivity|exact SEP|Z.div_mod_to_equations;lia|unfold HIGHMEM_LO;lia|lia|lia|right;unfold S,G.slot,SA_TR_SER;lia|exact RA|exact MI|exact ST'|exact SHB0|exact SQ|exact SC|exact RS|exact RQ|eapply rng_sub;[exact RST|lia|destruct SE;lia]|exact RI|].
 intros until y28. intros MU GR NEW CH SC'. eapply CT;[exact MU|exact GR|].
 eapply (B.raw F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B0|exact MU|exact GR|exact NEW| |exact SC'|].
 - constructor;[left;cbn;lia|]. constructor;[do 4 right;left;cbn;unfold S;lia|constructor].
 - eapply B.buffer_after;[exact B0|exact MU|]. cbn [disjoint_from];unfold S,G.slot,SA_TR_SER;repeat split;try exact I;lia.
Qed.
End Word.
