(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushSelectA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewSpillAU DriverAstrInflatePushInputAU.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushInputAU PushReadEntryA DriverAstrDeflateNewSpillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverDispatchA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import CellBridge.
Import ListNotations.
Open Scope Z_scope.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.
Module C := I.C.
Module Slots := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrDeflateNewSpillAU.
Definition flush_return := (addr! (AddrAUS.f_dsl_step+0x1e4c)).

Section Spill.
Context {rc : runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (c:vmc)
          (sv:list word) (hw:word) (input output:Z) (bytes:list Z).

Local Lemma save m off v :
  C.ctx23 resv F FB sv -> C.st23c LR HP AI F FB R d s m c sv hw ->
  I.buffers F m input output bytes -> 0<=off<=88 ->
  let a:=ac_s1 F+off in let mx:=write_to_mem m (wa a) (le8 v) in
  C.st23c LR HP AI F FB R d s mx c sv hw /\ I.buffers F mx input output bytes /\
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
  rw_cells psegsAUS mx a [C8 v] /\ munch [(a,a+8)] m mx /\ wmono psegsAUS m mx.
Proof.
  intros ctx (fp & inv & (frame & handle) & fake) buffers bound a mx.
  pose proof ctx as (ok & top & block & length & _).
  destruct (Slots.store F FB R d s m c sv off v (conj ok (conj top (conj block length)))
    (conj fp (conj inv (conj frame fake))) bound) as ((fp' & inv' & frame' & fake') & kept & cell & mu & wm).
  fold a in fp', inv', frame', fake', kept, cell, mu, wm. fold mx in fp', inv', frame', fake', kept, cell, mu, wm. pose proof ok as (_ & floor & depth & _).
  pose proof (@ATOP_lo rc). unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *. unfold a in *.
  assert (handle' : rw_cells psegsAUS mx (ac_s1 F+112) [C8 hw]).
  { eapply rw_cells_transport;[exact handle|exact mu|exact wm|].
    cbn [cells_size csize disjoint_from]. split;[right;lia|exact I]. }
  split;[exact (conj fp' (conj inv' (conj (conj frame' handle') fake')))|].
  split;[|exact (conj kept (conj cell (conj mu wm)))].
  destruct buffers as (ip & op & ilow & ihigh & apart & ci & co & size & br & contents).
  assert (static : forall a w, a+8<=AddrAUS.img_hi -> rw_cells psegsAUS m a [C8 w] -> rw_cells psegsAUS mx a [C8 w]).
  { intros x w high orig. eapply rw_cells_transport;[exact orig|exact mu|exact wm|].
    cbn [cells_size csize disjoint_from]. split;[left;lia|exact I]. }
  split;[exact ip|]. split;[exact op|]. split;[exact ilow|]. split;[exact ihigh|]. split;[exact apart|].
  split;[eapply static;[lia|exact ci]|]. split;[eapply static;[lia|exact co]|].
  split;[exact size|]. split;[exact br|]. eapply bytes_at_transport;[exact contents|exact mu|].
  cbn [disjoint_from]. unfold to_bytes;rewrite length_map. unfold zlength in size. split;[left;lia|exact I].
Qed.

Lemma enter m (Q:machine_state -> Prop) sz raw ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc :
  C.ctx23 resv F FB sv -> C.st23c LR HP AI F FB R d s m c sv hw -> I.buffers F m input output bytes ->
  (forall mx, C.st23c LR HP AI F FB R d s mx c sv hw -> I.buffers F mx input output bytes ->
     presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
     rw_cells psegsAUS mx (ac_s1 F+80) [C8 raw] ->
     rw_cells psegsAUS mx (ac_s1 F+88) [C8 (wz (V_A F))] ->
     evtFA psegsAUS R Q (MS (arm_regsSAU F FB sz (wz flush_return) (wz (ac_gp F)) (wz RATP_A)
       t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
       fr (wz AddrAUS.f_dsl_u8) fc None mx (seg_rom psegsAUS))) ->
  evtFA psegsAUS R Q (MS (arm_regsSAU F FB sz ra (wz (ac_gp F)) (wz RATP_A)
       t0 t1 t2 raw a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
       fr (wz PushReadEntryA.capacity_return) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx state buffers next. pose proof ctx as (ok & top & block & len & _).
  pose proof state as (fp & inv & (frame & handle) & fake).
  pose proof (conj ok (conj top (conj block len))) as context.
  destruct (Slots.cell F FB R d s m c sv 80 context (conj fp (conj inv (conj frame fake))) ltac:(lia))
    as (sr & align & mi & wr & r80 & old & cell80).
  set (m1:=write_to_mem m (wa (ac_s1 F+80)) (le8 raw)).
  destruct (save m 80 raw ctx state buffers ltac:(lia)) as (state1 & buffers1 & keep1 & cap & mu1 & wm1).
  fold m1 in state1,buffers1,keep1,cap,mu1,wm1. pose proof state1 as (fp1 & inv1 & (frame1 & handle1) & fake1).
  destruct (Slots.cell F FB R d s m1 c sv 88 context (conj fp1 (conj inv1 (conj frame1 fake1))) ltac:(lia))
    as (_ & _ & mi1 & wr1 & r88 & old1 & cell88).
  set (m2:=write_to_mem m1 (wa (ac_s1 F+88)) (le8 (wz (V_A F)))).
  destruct (save m1 88 (wz (V_A F)) ctx state1 buffers1 ltac:(lia)) as (state2 & buffers2 & keep2 & vm & mu2 & wm2).
  fold m2 in state2,buffers2,keep2,vm,mu2,wm2.
  assert (cap2 : rw_cells psegsAUS m2 (ac_s1 F+80) [C8 raw]).
  { eapply rw_cells_transport;[exact cap|exact mu2|exact wm2|]. cbn [cells_size csize disjoint_from]. split;[left;lia|exact I]. }
  assert (kept : presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m2)
    by (eapply C.presFA_trans23;[exact keep1|exact keep2]).
  specialize (next m2 state2 buffers2 kept cap2 vm).
  unfold arm_regsSAU, PushReadEntryA.capacity_return, flush_return in *.
  pose proof (wr_at_store_ok psegsAUS m (ac_s1 F+80) 8 0 8 wr ltac:(lia) ltac:(lia)) as write80.
  pose proof (wr_at_store_ok psegsAUS m1 (ac_s1 F+88) 8 0 8 wr1 ltac:(lia) ltac:(lia)) as write88.
  rewrite Z.add_0_r in write80, write88. clear -sr align mi mi1 write80 write88 r80 r88 next.
  zstep. change (write_to_mem m (wz (ac_s1 F+80)) (le8 raw)) with m1.
  zstep. do 2 zstep. exact next.
Qed.
End Spill.
