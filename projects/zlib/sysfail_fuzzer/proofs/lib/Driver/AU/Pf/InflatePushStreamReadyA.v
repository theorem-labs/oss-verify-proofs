(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetOpenA InflatePushHeaderReadyA InflatePushSeparateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA A_irwStmt A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations.
Local Open Scope Z_scope.

Section Stream.
Context {rc:runConstT} (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (la lbl:list (aptrA*Z*Z))
    (ha:Z->option Z) (slot:N) (z:zstrm) (ist:inflate_state) (hn pv inp len lo:Z) (sp:word).
Let bm:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) lbl.
Theorem from_driver :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa F la lbl) m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha m d (pws c) la lbl -> ATOP<=lo -> (slot<16)%N ->
  nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z ist);h_n:=hn|} ->
  nthN slot (pws c) 0=pv -> scratch_okA m d la ->
  rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz inp)] -> 0<=inp<2^64 -> len<=8192 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA m bm ha pv z ist /\ pv mod 8=0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA ((ac_lb F++la)++lbl) pv 112 /\
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_apartA bm pv ist lo sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_strm_fpA R m bm pv ist /\ InflateCarDef.CAR ist /\
  forall a,inp-4<=a<inp+len -> ~OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a /\ ~OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA bm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ist) a.
Proof.
  intros heap library floor small selected word scratch cell bounded size.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateResetOpenA.stream F R d s m c la lbl ha slot z ist hn pv lo sp heap library floor small selected word)
    as (stream & [car _] & (b & member & low & high) & stack & footprint).
  split;[exact stream|]. split.
  - destruct stream as (st & _ & p & w & h & zs & _).
    destruct zs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & aligned & _). exact aligned.
  - split;[exists b;split;[apply in_or_app;now left|exact (conj low high)]|].
    split;[exact stack|]. split;[exact footprint|]. split;[exact car|].
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderReadyA.input_tail F R (psa_m s) m la lbl heap d inp scratch cell bounded) as (ip & tail).
    set (ib:=(ip,inp-16,8208)). fold ib in tail.
    assert (owner:In ib la) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_scr_tailA;exact tail).
    pose proof library as (_ & [_ slots] & _).
    specialize (slots (N.to_nat slot) ltac:(lia)). rewrite <-!nthN_nth,selected,word in slots.
    destruct slots as (_ & _ & (record & arena & base & extent) & _).
    intros a hit. assert (in_scratch:ab3_addr ib<=a<ab3_addr ib+ab3_size ib) by
      (change (inp-16<=a<inp-16+8208);lia).
    split.
    + intro in_stream. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushSeparateA.distinct F la lbl (ac_L F) R (psa_m s) m heap record ib a).
      * now apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.pay_arenaA_sub.
      * apply in_or_app;now left.
      * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA in in_stream;lia.
      * exact in_scratch.
    + intros (id & allocation & _ & mapped & used).
      assert (owned:In allocation lbl) by (eapply LibBlkMapA.bmapA_In;exact mapped).
      assert (different:to_ablock ib<>to_ablock allocation).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.scr_neqA AI _ _ _ _ _ _ _ _ _ heap tail).
        apply in_or_app;left;apply in_map;apply in_or_app;right;apply in_or_app;now right. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_disjoint AI _ _ _ _ _ _ _ _ _ heap
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushSeparateA.listed F la lbl ib (in_or_app _ _ _ (or_introl owner)))
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushSeparateA.listed F la lbl allocation (in_or_app _ _ _ (or_intror owned))) different) as disjoint.
      destruct allocation as [[ap addr] bytes].
      change (inp-16+8208<=addr \/ addr+bytes<=inp-16) in disjoint.
      change (addr<=a<addr+bytes) in used;lia.
Qed.
End Stream.
