(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerContractA SerializerPreparedA SerializerJoinedA SerializerRangesA SerializerRegionA SerializerRestoreA SA_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serKeptA A_vnvA EntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module G:=SerializerRegionA.
Module P:=SerializerPreparedA.
Module D:=SerializerRangesA.
Definition writes F := [(G.slot F,G.slot F+20)].
Section Output.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z).
Hypothesis CTX:spctx_okSA F K SPE.
Local Ltac physical :=
  unfold G.base,A_vnvA.vnv_entW,G.slot,SA_TR_SER,D.window,writes in *;
  unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,AFake_iface.FAKESZ,ARM_STACK_A,SHB,HIGHMEM_LO in *;
  rewrite ?ShzArithA.shadow_of_div in *;unfold SHB in *;Z.div_mod_to_equations;lia.
Local Ltac bounds :=
  pose proof (proj1 CTX) as (M32 & LO & ROOM & AE & HI & _ & _ & _ & FK & _);
  pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SPE0 & _);
  pose proof (ASpKitFSA.spctx_speSA F K SPE CTX) as (_ & _ & SEHI);
  pose proof (ASpKitFSA.al_top_speSA F K SPE CTX) as TOP;
  pose proof (@ATOP_lo rc) as TL;pose proof (@ATOP_hi rc) as TH.
Lemma location R : fpA F R -> let s:=G.slot F in
 s mod 8=0 /\ HIGHMEM_LO<=s /\ s+20<=2^47 /\ shadow_of s+3<=s /\ ATOP+4096<=s /\
 nshz s 20=3%nat /\ rng R s 20 /\ rng R (shadow_of s) 3 /\
 disjoint_from (G.base F) s 20 /\ disjoint_from (G.base F) (shadow_of s) 3.
Proof.
 intros (RS & RQ & _) s. unfold s. bounds. destruct SPE0 as [SPE0|SPE0].
 all: repeat split;try exact I;try solve [physical | apply Nat2Z.inj;rewrite ShzArithA.nshz_val by physical;change (Z.of_nat 3) with 3;physical |
   eapply rng_sub;[exact RS|physical|physical] | eapply rng_sub;[exact RQ|physical|physical] ].
Qed.
 
Lemma initial R LB m0 md : fpA F R -> A_serKeptA.ser_keepA LB (G.base F) m0 md -> SA_ser_callS.PS_cells0SA m0 F ->
 shz0 psegsAS m0 (G.slot F) 20 ->
 SA_ser_callS.PS_cells0SA md F /\ bytes_at psegsAS md (shadow_of (G.slot F)) (repeat (Z_to_bv 8 0) 3).
Proof.
 intros FP KP PS Z0. destruct (location R FP) as (_ & _ & _ & _ & _ & N & _ & _ & C & Z).
 pose proof (A_serKeptA.ser_keep_munchA _ _ _ _ KP) as MU.
 split;[eapply ASpPresSA.rw_cells_munchD;[exact PS|exact MU|exact C]|].
 unfold shz0,u8ro in Z0. rewrite N in Z0. eapply bytes_at_transport;[exact Z0|exact MU|exact Z].
Qed.
Lemma dictionary m m' : SerializerRestoreA.dictionary_storage m -> munch (writes F) m m' -> SerializerRestoreA.dictionary_storage m'.
Proof.
 intros [bs B] MU. exists bs. eapply ASpPresSA.rw_cells_munchD;[exact B|exact MU|]. bounds.
 change (disjoint_from (writes F) AddrAS.d_ser_win 32768). unfold writes;cbn [disjoint_from];split;[physical|exact I].
Qed.
Lemma frame R st LB m0 sav fk loc sp live m m' :
 EntryKitA.lb_ablk LB -> Z.of_nat(cells_size sav)=104 -> P.frame F R st LB m0 sav fk loc sp live (G.base F) m ->
 munch (writes F) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> P.frame F R st LB m0 sav fk loc sp live (G.dict F) m'.
Proof.
 intros BK SVL [PL HA KP WM MI ST CZ UZ REC WR TA SV] MU W MI'.
 bounds. pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (GI & _ & LOW & SL & WD & _ & _ & LHI).
 assert (KE:A_serKeptA.ser_keepA LB (G.dict F) m0 m) by
  (intros x X Y;apply KP;[exact X|eapply A_serKeptA.ser_kept_sub;[apply SerializerContractA.scope_subset|exact Y]]).
 constructor;[exact PL| | |eapply wmono_trans;eassumption|exact MI'| | | | | | |].
 - eapply AMalloc_iface.AI_frame;[exact HA|exact MU|exact W|]. constructor;[left;left;cbn;physical|constructor].
 - eapply A_serKeptA.ser_keep_stepA;[exact KE|exact MU|]. intros x X Y. unfold writes;cbn [outside]. split;[|exact I].
   destruct Y as [O|[(b & B & Z)|(y & (cl & a & n & B & Z) & ->)]].
   + unfold G.dict,G.base,A_vnvA.vnv_entW in O;cbn [app outside] in O;tauto.
   + pose proof (BK _ B) as BD. physical.
   + pose proof (BK _ B) as BD. cbn [ABase.ab_addr ABase.ab_size] in BD. physical.
 - eapply A_vnvA.vnv_stk_wmono;[exact ST|exact W|physical].
 - eapply ASpPresSA.shz0_munchA;[exact CZ|exact MU|]. unfold writes;cbn [disjoint_from]. split;[|exact I].
   rewrite ShzArithA.nshz_val by physical. physical.
 - eapply ASpPresSA.shz0_munchA;[exact UZ|exact MU|]. unfold writes;cbn [disjoint_from]. split;[|exact I].
   rewrite ShzArithA.nshz_val by physical. physical.
 - eapply A_vnvA.vnv_stk_wmono;[exact REC|exact W|exact GI].
 - unfold shw in *. eapply wr_at_transport;[exact WR|exact W].
 - intro HFK. eapply ASpPresSA.rw_cells_munchD;[exact (TA HFK)|exact MU|]. change (disjoint_from (writes F) (loc+248) 8).
   destruct PL as [(E & _)|(E & POS & M & AA & _ )];[lia|]. unfold writes;cbn [disjoint_from]. split;[physical|exact I].
 - eapply ASpPresSA.rw_cells_munchD;[exact SV|exact MU|]. rewrite SVL. unfold writes;cbn [disjoint_from];split;[physical|exact I].
Qed.
End Output.
