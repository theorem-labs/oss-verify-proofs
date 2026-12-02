(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipSkipGlobalsAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module G := GzipSkipGlobalsAU.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation pin := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Section Skip.
Context {rc:runConstT}.
Definition pre resv globals := @GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI)
  C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA globals
  atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv).
Definition post globals := @GzCallAU.gz_call_postA rc psegsAUS (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA globals.

Lemma input resv D T L R m st d lb lib fk ra sp tp fc lo B :
  pre resv G.globals D T L R m st d lb lib fk ra sp tp fc lo B ->
  pre resv C.gzc_glob_shzA D T L R m st d lb lib fk ra sp tp fc lo B /\ pin m tp.
Proof.
  intros [(a & b & c & h & e & f & j & i & k & l & rt & [glob pinned] & rest) machine].
  split;[|rewrite (proj1 machine);exact pinned].
  split;[|exact machine]. exact (conj a (conj b (conj c (conj h (conj e (conj f (conj j (conj i
      (conj k (conj l (conj rt (conj glob rest)))))))))))).
Qed.

Lemma output resv D T L R m st d lb lib fk ra sp tp fc lo B X sx dx mx libx fcx Rx :
  pre resv C.gzc_glob_shzA D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  (forall a,X a -> exists k, In k (lb++lib) /\ ab3_addr k<=a<ab3_addr k+ab3_size k) ->
  post C.gzc_glob_shzA D sp tp L R lb lib fk X lo m sx dx mx libx fcx B Rx ->
  post G.globals D sp tp L R lb lib fk X lo m sx dx mx libx fcx B Rx.
Proof.
  intros [(hp & _) machine] pinned effect [(a & b & c & h & e & f & kept & i & j & k & l & rt & glob & rest) meta].
  pose proof (proj1 machine) as thread. subst tp.
  assert (newpin:pin mx (wz C.gzc_RATPA)).
  { eapply G.across_call;[exact pinned|exact kept|]. intros x region touched.
    destruct (effect x touched) as (block & listed & band).
    eapply (G.excludes_heap L R _ _ m (GzCallAU.to_ablockS block) x hp);[|exact band|exact region].
    apply in_or_app;left;now apply in_map. }
  split;[|exact meta]. exact (conj a (conj b (conj c (conj h (conj e (conj f (conj kept (conj i
      (conj j (conj k (conj l (conj rt (conj (conj glob newpin) rest))))))))))))).
Qed.
End Skip.
