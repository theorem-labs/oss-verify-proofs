(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderRangesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Definition size (o:option(list Z)):=match o with Some l=>zlength l|None=>0 end.
Definition present (o:option(list Z)):=match o with Some _=>1|None=>0 end.
Section Fields.
Context {rc:runConstT}.
Variables (G:actxA)(R:footprint)(s:PStateA)(m:mem)(key:aptrA)(hb:Z)(pre la lb:list(aptrA*Z*Z)).
Let header:=(key,hb-16,96). Let allocated:=pre++[header].
Lemma fields ex nm cm ep np cp :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G (pre++header::la) lb) m ->
 HeaderRangesA.a8A_bufsA allocated header m ex nm cm ep np cp ->
 0<=size ex<=256 /\ 0<=np<2^47 /\ 0<=cp<2^47 /\ Z.b2z(0<?np)=present nm /\ Z.b2z(0<?cp)=present cm.
Proof.
 intros heap (qe & qn & qc & order & extra & name & comment).
 assert (flat:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G (allocated++la) lb) m)
   by (unfold allocated;rewrite <-app_assoc;exact heap).
 assert (one:forall q o ptr, incl q allocated -> HeaderRangesA.obufA q o ptr m ->
   0<=size o<=256 /\ 0<=ptr<2^47 /\ Z.b2z(0<?ptr)=present o).
 { intros q [bytes|] ptr scope buf.
   - destruct buf as (p & a & -> & -> & cell & byte_range & bound).
     pose proof (HeaderRangesA.bounds G R s allocated la lb m (p,a,16+zlength bytes) flat (scope _ (or_introl eq_refl))) as [lo hi].
     change (0<=a) in lo. change (a+(16+zlength bytes)<=ATOP) in hi. pose proof (@ATOP_hi rc).
     unfold size,present,zlength,ATOP_MAX in *;split;[lia|]. split;[lia|].
     rewrite (proj2 (Z.ltb_lt 0 (a+16)) ltac:(lia)). reflexivity.
   - destruct buf as (-> & ->);cbn [size present];split;[lia|]. split;[lia|reflexivity]. }
 assert (ie:incl qe allocated) by (rewrite order;intros b ok;apply in_or_app;right;apply in_or_app;right;apply in_or_app;now left).
 assert (inm:incl qn allocated) by (rewrite order;intros b ok;apply in_or_app;right;apply in_or_app;now left).
 assert (ic:incl qc allocated) by (rewrite order;intros b ok;apply in_or_app;now left).
 destruct (one _ _ _ ie extra) as [len _]. destruct (one _ _ _ inm name) as (_ & nr & nf).
 destruct (one _ _ _ ic comment) as (_ & cr & cf). exact (conj len (conj nr (conj cr (conj nf cf)))).
Qed.
End Fields.
