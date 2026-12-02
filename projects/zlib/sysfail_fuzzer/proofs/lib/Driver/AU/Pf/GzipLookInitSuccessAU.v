(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Frame Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzRepsCAU GzEntryKitAU GzMallocCalleeSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU LookBufferFlowAU GzipLookInitBuffersAU
  GzipLookInitCellsAU GzipLookInitOwnersAU GzipLookInitWritesAU GzipLookInitHandleAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module Flow:=LookBufferFlowAU.
Module Bank:=GzipLookInitBuffersAU. Module Cells:=GzipLookInitCellsAU. Module M:=GzMallocCalleeSAU.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).

Theorem returned {rc:runConstT} resv D T L R R1 R2 Rf st st1 st2 stf d d1 d2 done lb lib lib1 lib2 fresh fk lo B
    ra sp tp gp v fr fc f1 f2 ff m m1 mx m2 m3 mf state p g i o bi fi bo fo z ist nb :
  let q:=bv_unsigned sp-Bank.frame_size in let child:=wz q in let old:=bmapA (d_blocks d) lib in
  let tab:=bmapA (d_blocks done) (fresh++lib2) in let h:=Cells.state g bi fi bo fo (GzInf z ist) in
  Bank.frame_size<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  rep m old p g -> gz_in_heapA old g (lb++lib) -> GzReadM.gz_rhinv g -> gz_size g=0 ->
  M.malloc_resA (gz_want g) d lib (Some (bi,fi)) i d1 lib1 m1 ->
  F.post D sp tp L R lb lib fk (fun _=>False) lo m st1 d1 m1 lib1 f1 B R1 ->
  munch [(p+48,p+56)] m1 mx -> wmono image m1 mx ->
  M.malloc_resA (2*gz_want g) d1 lib1 (Some (bo,fo)) o d2 lib2 m2 ->
  F.post ABase.AMALLOC_STACK child tp L R1 lb lib1 fk (fun _=>False) lo mx st2 d2 m2 lib2 f2 B R2 ->
  rw_cells image m2 (p+48) [C8 (wz i)] -> Flow.destination true p g i o sp gp tp v fr fc m2 state m3 ->
  F.post (D-Bank.frame_size) child tp L R2 lb lib2 fk (fun a=>p+148<=a<p+248) lo m3 stf done mf (fresh++lib2) ff B Rf ->
  d_blocks done=nb++d_blocks d2 -> lbl_relA nb fresh -> Permutation (map fst nb) (LibRepA.inf_blksA ist) ->
  wr_at image mf (p+136) 112 -> GzRepsCAU.gz_infrepCA mf tab (p+136) z ist ->
  rep mf tab p h /\ gz_in_heapA tab h (fresh++lib2) /\ (forall id obj,old id=Some obj -> tab id=Some obj).
Proof.
  intros q child old tab h depth pre physical owned rh zero mi p1 store mono mo p2 input dst post added pairs perm wr stream.
  pose proof rh as (mode & _ & allocated & hv & cover & av & _).
  destruct allocated as [(_ & ei & eo)|(pos & _)];[|lia].
  assert (have:gz_have g=0).
  { destruct (Z_lt_ge_dec 0 (gz_have g)) as [some|];[destruct (cover some) as [start stop]|];lia. }
  assert (avail:gz_avail_in g=0) by lia.
  pose proof (GzReadM.gz_rhinv_nostrm g rh zero) as es. pose proof (proj1 (GzReadM.gz_rhinv_want g rh)) as want.
  pose proof pre as [(_ & oldrel & _ & _ & _ & sys & _ & _ & page & _) _].
  pose proof post as [(_ & _ & _ & _ & heap & _) (_ & ids & _)].
  destruct (GzipLookInitOwnersAU.extend L Rf (ModelA.psa_m stf) mf lb fk d d1 d2 done lib lib1 lib2 m1 m2 g
    bi fi bo fo ist z i o nb fresh heap mi mo added pairs oldrel ids perm owned ei eo es) as (grow & place_i & place_o & own).
  pose proof physical as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    (self & hit & start & length_) & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
  pose proof (bmapA_In _ _ _ _ hit) as listed.
  pose proof mi as (_ & efi & _ & _ & ki & _ & l1 & _).
  pose proof mo as (_ & efo & _ & _ & ko & _ & l2 & _).
  assert (grows:forall k,In k lib -> In k lib1 /\ In k lib2).
  { intros k member;rewrite l2,l1;cbn;tauto. }
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (ATOP+4096<=lo) in page. assert (floor:ATOP<=q-2224) by (unfold q;lia).
  destruct (GzipLookInitWritesAU.handle resv D T L R R1 R2 Rf st st1 st2 stf d d1 d2 done lb lib lib1 lib2 (fresh++lib2) fk lo B
    ra sp tp gp v fr fc f1 f2 ff m m1 mx m2 m3 mf state p g i o self pre floor listed start length_ grows apart p1 store mono p2 input dst post)
    as (fields & immutable & size & ci & co & next & count).
  split;[|exact (conj own grow)].
  eapply (GzipLookInitHandleAU.rebuild L Rf (ModelA.psa_m stf) m mf old (d_blocks done) lb (fresh++lib2) fk p g z ist bi fi bo fo i o).
  all: first [eassumption|exact (GzEntryKitAU.gz_in_heap_appA _ h lb (fresh++lib2) own)|rewrite efi;intros;unfold ZHooksD.G0;lia|rewrite efo;intros;unfold ZHooksD.G0;lia].
Qed.
