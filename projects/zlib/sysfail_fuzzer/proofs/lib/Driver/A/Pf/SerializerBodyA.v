(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerRegionA SerializerPreparedA SerializerWritesA SerializerRangesA SerializerContractA SerializerOutputA SerializerRestoreA SA_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serKeptA A_vnvA A_serU32A EntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA RtCellsHeapA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Opaque Z.to_nat.
Module G:=SerializerRegionA.
Module P:=SerializerPreparedA.
Module D:=SerializerRangesA.
Module W:=SerializerWritesA.
Section Body.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(st:AsanCtrl.astate)(LB live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z).
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(BK:EntryKitA.lb_ablk LB)(SAV:Z.of_nat(cells_size sav)=104).
Definition frame := P.frame F R st LB m0 sav fk loc sp live (G.dict F).
Record state (s:list Z) (m:mem) : Prop := {
 native:frame m;
 output:A_serU32A.scellsA m (G.slot F) s;
 shadow:bytes_at psegsAS m (shadow_of(G.slot F)) (repeat (Z_to_bv 8 0) 3);
 buffer:SerializerRestoreA.dictionary_storage m
}.
Lemma start m : P.frame F R st LB m0 sav fk loc sp live (G.base F) m ->
 SA_ser_callS.PS_cells0SA m0 F -> shz0 psegsAS m0 (G.slot F) 20 -> SerializerRestoreA.dictionary_storage m -> state [] m.
Proof.
 intros PF PS Z0 BF. pose proof PF as [PL HA KP WM MI ST CZ UZ REC WR TA SV].
 destruct (SerializerOutputA.initial F K SPE CTX R _ _ _ FP KP PS Z0) as [SC SQ].
 constructor;[|unfold A_serU32A.scellsA;rewrite firstn_nil;exact SC|exact SQ|exact BF].
 constructor;try assumption. intros x X Y;apply KP;[exact X|eapply A_serKeptA.ser_kept_sub;[apply SerializerContractA.scope_subset|exact Y]].
Qed.
Lemma runtime m s : AMalloc_iface.AHEAP AI (ac_L F) R st LB m0 -> RtCellsA.rt_cellsA m0 -> state s m -> RtCellsA.rt_cellsA m.
Proof. intros H RT [[_ HM _ _ _ _ _ _ _ _ _ _] _ _ _]. eapply RtCellsHeapA.rt_cellsA_heap;[exact H|exact HM|exact RT]. Qed.
Lemma moved m m' s s' effects : state s m -> munch effects m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
 Forall (fun i:Z*Z=>W.allowed F loc sp (fst i)(snd i)) effects -> stk_shz0 psegsAS m' sp (D.window F sp) ->
 A_serU32A.scellsA m' (G.slot F) s' -> SerializerRestoreA.dictionary_storage m' -> state s' m'.
Proof.
 intros [[PL HA KP WM MI ST CZ UZ REC WR TA SV] _ SQ _] MU GR NEW EF CZ' SC DICT.
 assert (SEP:forall a n,(forall l h,W.allowed F loc sp l h -> a+n<=l \/ h<=a)->disjoint_from effects a n).
 { intros a n AP;clear MU;induction EF as [|[l h] rest OK _ IH];[exact I|split;[exact (AP l h OK)|exact IH]]. }
 pose proof (W.preserved F K SPE LB live fk loc sp CTX PL) as PRO.
 pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (GI & _ & _ & _ & _ & _ & _ & _).
 pose proof (proj1 CTX) as (_ & LO & _);pose proof (@ATOP_lo rc) as TL.
 constructor;[|exact SC| |exact DICT].
 - constructor;[exact PL| | |eapply wmono_trans;eassumption|exact NEW| |exact CZ'| | | | |].
   + eapply AMalloc_iface.AI_frame;[exact HA|exact MU|exact GR|]. eapply Forall_impl;[|exact EF]. intros [a b];apply(W.client F K SPE LB live fk loc sp CTX PL).
   + eapply A_serKeptA.ser_keep_stepA;[exact KP|exact MU|]. intros x X Y.
     clear MU SEP. induction EF as [|[a b] rest OK _ IH];[exact I|split;[eapply W.protect;eassumption|exact IH]].
   + eapply A_vnvA.vnv_stk_wmono;[exact ST|exact GR|lia].
   + eapply ASpPresSA.shz0_munchA;[exact UZ|exact MU|]. apply SEP;intros l h A;exact (proj1(proj2(proj2(PRO l h A)))).
   + eapply A_vnvA.vnv_stk_wmono;[exact REC|exact GR|exact GI].
   + unfold shw in *. eapply wr_at_transport;[exact WR|exact GR].
   + intro NE. eapply ASpPresSA.rw_cells_munchD;[exact(TA NE)|exact MU|]. change (disjoint_from effects (loc+248) 8). apply SEP; intros l h A;exact (proj1(proj2(PRO l h A)) NE).
   + eapply ASpPresSA.rw_cells_munchD;[exact SV|exact MU|]. rewrite SAV. apply SEP;intros l h A;exact(proj1(PRO l h A)).
 - eapply bytes_at_transport;[exact SQ|exact MU|]. change (disjoint_from effects (shadow_of(G.slot F)) 3). apply SEP;intros l h A;exact (proj2(proj2(proj2(PRO l h A)))).
Qed.
Lemma raw m m' s s' effects : state s m -> munch effects m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
 Forall (fun i:Z*Z=>W.region F loc sp (fst i)(snd i)) effects -> A_serU32A.scellsA m' (G.slot F) s' -> SerializerRestoreA.dictionary_storage m' -> state s' m'.
Proof.
 intros BODY MU GR MI EF SC BF. pose proof BODY as [[PL _ _ _ _ _ CZ _ _ _ _ _] _ _ _].
 eapply moved;[exact BODY|exact MU|exact GR|exact MI| | |exact SC|exact BF].
 - eapply Forall_impl;[|exact EF];intros [a b] H;left;exact H.
 - eapply ASpPresSA.shz0_munchA;[exact CZ|exact MU|]. clear MU. induction EF as [|[a b] l A _ IH];[exact I|split;[exact(W.child F K SPE LB live fk loc sp CTX PL a b A)|exact IH]].
Qed.
Lemma buffer_after m m' s effects : state s m -> munch effects m m' -> disjoint_from effects AddrAS.d_ser_win 32768 -> SerializerRestoreA.dictionary_storage m'.
Proof. intros [_ _ _ [bs BF]] MU DJ;exists bs;eapply ASpPresSA.rw_cells_munchD;[exact BF|exact MU|exact DJ]. Qed.
End Body.
