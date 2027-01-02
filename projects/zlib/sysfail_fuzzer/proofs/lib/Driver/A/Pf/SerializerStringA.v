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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serStrA A_strlenA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdLiftKitA A_drk2FS.
Section String.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(st:AsanCtrl.astate)(LB live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z).
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(BK:EntryKitA.lb_ablk LB)(SAV:Z.of_nat(cells_size sav)=104).
Hypotheses (H0:AMalloc_iface.AHEAP AI (ac_L F) R st LB m0)(RT:RtCellsA.rt_cellsA m0).
Let body:=B.state F R st LB live m0 sav fk loc sp.
Let S:=G.slot F.
Definition writes := [(sp-4144,sp);(S,S+20)].
Lemma put (Q:machine_state->Prop) (p:Z) (str pad:list byte) s m (r1 gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32) :
 body s m -> bv_unsigned r1 mod 2=0 -> 0<=p<2^64 ->
 (p<>0 -> p+Z.of_nat(length str)+1+Z.of_nat(length pad)<=ac_lo F /\
   (p+Z.of_nat(length str)+1+Z.of_nat(length pad)<=SHB \/ HIGHMEM_LO<=p) /\
   bytes_at psegsAS m p (str++Z_to_bv 8 0::pad)) ->
 (p<>0 -> forall m',munch [(sp-48,sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
   stk psegsAS m' (ac_lo F) (sp-48) -> A_strlenA.strlen_okA R m' (sp-48) p str pad) ->
 (forall (m':mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31:word),
  munch writes m m' -> wmono psegsAS m m' -> body (s++ser_str (if p=?0 then None else Some(map bv_unsigned str))) m' ->
  evtF psegsAS R Q (MS (mkR r1 (wz sp) gp tp y5 y6 y7 s0 s1 y10 y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) fr (ret_pc r1) fc None m' (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR r1 (wz sp) gp tp t0 t1 t2 s0 s1 (wz S)(wz p) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_dsl_ser_str) fc None m (seg_rom psegsAS)).
Proof.
 intros B0 RA PTR CH SOK CT. pose proof B0 as [[PL HA KP WM MI ST CZ UZ REC WR TA SV] SC SQ BF].
 destruct (SerializerOutputA.location F K SPE CTX R FP) as (S8 & HIGH & S47 & SEP & SLO & NN & RS & RQ & _).
 pose proof (G.geometry F K SPE LB live fk loc sp CTX PL) as (_ & SP32 & _ & _ & ROOM & TOP & _).
 pose proof (proj1 CTX) as (_ & LOW & _ & AB & MAX & _). pose proof (@ATOP_lo rc) as TL.
 pose proof FP as (RST & _ & RI & _).
 pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SE & _).
 pose proof (ASpKitFSA.al_top_speSA F K SPE CTX) as AH.
 destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [ST' _].
 pose proof (B.runtime F R st LB live m0 sav fk loc sp m s H0 RT B0) as [SHB0 _].
 pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (_ & _ & FLO & _ & WIN & _ & _).
 eapply (A_serStrA.ser_strA Q R S (shadow_of S) p sp (ac_lo F) s str pad m);
  [exact S8|exact HIGH|exact S47|reflexivity|exact SEP|Z.div_mod_to_equations;lia|unfold HIGHMEM_LO;lia|lia|lia|right;unfold S,G.slot,SA_TR_SER;lia|exact RA|exact MI|exact ST'|exact SHB0|exact SQ|exact SC|exact PTR|exact RS|exact RQ|eapply rng_sub;[exact RST|lia|destruct SE;lia]|exact RI| |exact SOK|].
 - intros NE. destruct (CH NE) as (P0 & BAND & BY). split;[exact P0|]. split;[left;unfold S,G.slot,SA_TR_SER;lia|auto].
 - intros until y31. intros MU0 GR NEW ST2 CHILD SC'.
   assert (CS:stk_shz0 psegsAS m (sp-48) 4096).
   { unfold stk_shz0 in *. eapply ShadowKitA.shz0_sub;[| | | | |exact CZ];lia. }
   pose proof (CHILD CS) as CS'. destruct (A_drk2FS.win_nshz sp ltac:(Z.div_mod_to_equations;lia) ltac:(lia)) as [NW EW].
   assert (MU:munch writes m m').
   { eapply (ZdLiftKitA.munch_drop_shA writes m m' (sp-48-4096) 4096);[|exact CS|exact CS'|lia|lia|lia].
     eapply munch_weaken;[|exact MU0]. intros x O. unfold writes,ZdLiftKitA.sh_ivl in O. cbn [app outside] in O|-*.
     rewrite NW,<-EW in O. replace (sp-48-4096) with (sp-4144) in O by lia. tauto. }
   eapply CT;[exact MU|exact GR|].
 eapply (B.raw F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B0|exact MU|exact GR|exact NEW| |exact SC'|].
   + constructor;[left;cbn;lia|]. constructor;[do 4 right;left;cbn;unfold S;lia|constructor].
   + eapply B.buffer_after;[exact B0|exact MU|]. cbn [disjoint_from];unfold S,G.slot,SA_TR_SER;repeat split;try exact I;lia.
Qed.
End String.
