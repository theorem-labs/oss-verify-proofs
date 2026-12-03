(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateParamsNativeA DeflateParamsPreserveA DeflateParamsBufferA
  DeflateDictionaryCallPreA DeflateDictionaryCallA InflateResetPreserveA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA ZdParamsStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module FK:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module P:=ZdParamsStmtA.
Module K:=DeflateParamsPreserveA.
Module D:=DeflateDictionaryCallA.
Section After.
Context {rc:runConstT}.
Variables (F:actxA) (RNG:footprint) (d:DS) (s:PStateA) (m m':mem) (LA LBL:list (aptrA*Z*Z))
          (pv so oc sp:Z) (ds:deflate_state) (stream:aptrA*Z*Z) (op:aptrA).
Let L:=LibRepA.bmapA (d_blocks d) LBL.
Let X:=K.touched L pv ds so oc.
Definition writes := ((ZdStmtA.strm_ivlsA L pv ds++[(so,so+oc)])++P.fake_ivlsA (ac_L F))++[(ac_lo F,sp)].
Hypotheses (site:actx_siteA F) (heap:I.AHEAP AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m)
 (sin:In stream LA) (base:ab3_addr stream+16<=pv) (span:pv+112<=ab3_addr stream+ab3_size stream)
 (scratch:In (op,so-16,16400) (scr_tailA LA)) (cap:0<=oc<=16384) (stack:ac_lo F<=sp<=ac_sp F)
 (mu:munch writes m m') (mono:wmono psegsAUS m m')
 (post:I.AHEAP AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m')
 (fk:FrameA.fk_keep_out (P.strm_rngsA L pv ds++[(so,oc)]) (LBa F LA LBL) m m').
Lemma located a : X a ->
  (exists b, In b LA /\ ab3_addr b+16<=a<ab3_addr b+ab3_size b) \/
  (exists b, In b LBL /\ ab3_addr b<=a<ab3_addr b+ab3_size b).
Proof.
  intros [[zs|(i & b & ids & hit & r)]|out].
  - left;exists stream;split;[exact sin|]. unfold LibRepA.fp_strmA in zs;lia.
  - right;exists b;split;[eapply LibRepAP.bmapA_In;exact hit|exact r].
  - left;exists (op,so-16,16400);split;[apply In_scr_tailA;exact scratch|].
    change (so-16+16<=a<so-16+16400);lia.
Qed.
Lemma kept : forall a,0<=a<2^64 -> I.aclient_addr (I.aci AI) (LBa F LA LBL) sp a -> ~ X a ->
  m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None).
Proof.
  pose proof heap as concrete. rewrite AInstanceFSAU.AI_SA_E in concrete.
  eapply (K.preserve F RNG s LA LBL m m' X (ZdStmtA.strm_ivlsA L pv ds++[(so,so+oc)])
     (P.strm_rngsA L pv ds++[(so,oc)]) sp site heap (AInstanceFSAU.AHI_fake_geo _ _ _ _ _ concrete) mu mono).
  - apply Forall_app. split.
    + constructor;[intros a h;left;left;unfold LibRepA.fp_strmA;cbn [fst snd] in h;lia|].
      apply DeflateDictionaryCallPreA.blk_ivlsDS. intros i b hb found a ra. left;right;exists i,b;auto.
    + constructor;[intros a h;right;exact h|constructor].
  - exact stack.
  - exact fk.
  - apply K.in_ranges.
Qed.
Lemma frame : presFA AI F (winVA F) m m'.
Proof.
  eapply (InflateResetPreserveA.presFA_refileIFA F RNG s LA LBL LBL sp m m' (ac_L F) RNG (psa_m s) X site heap
    (proj1 stack) (proj2 stack) kept post).
  intros a hx;destruct (located a hx) as [(b & hb & r)|(b & hb & r)];exists b;split;try lia;apply in_or_app;auto.
Qed.
Lemma bands : Forall (fun iv:Z*Z=>AddrAUS.img_hi<=fst iv /\ snd iv<=sp) writes.
Proof.
  pose proof site as (_ & floor & _ & _ & _). pose proof (@ATOP_lo rc) as atop. pose proof (@ATOP_hi rc) as atop_hi.
  assert (blocks:forall b,In b (LA++LBL) -> AddrAUS.img_hi<=ab3_addr b /\ ab3_addr b+ab3_size b<=ATOP).
  { intros b hb. destruct (blkA_range AI _ _ _ F LA LBL m b heap (in_or_app _ _ _ (or_intror hb))) as (blk & _ & top).
    exact (conj (proj1 (B.ablk_lin _ _ blk)) top). }
  pose proof (blocks stream (in_or_app _ _ _ (or_introl sin))) as zs.
  pose proof (blocks (op,so-16,16400) (in_or_app _ _ _ (or_introl (In_scr_tailA _ _ scratch)))) as ss.
  change (AddrAUS.img_hi<=so-16 /\ so-16+16400<=ATOP) in ss.
  pose proof heap as concrete. rewrite AInstanceFSAU.AI_SA_E in concrete.
  destruct (AInstanceFSAU.AHI_fake_geo _ _ _ _ _ concrete) as (_ & fakeb & fakeend & _).
  pose proof (proj1 (B.ablk_lin _ _ fakeb)) as fakebase. unfold B.AIMG_HI in fakebase.
  unfold writes. repeat rewrite Forall_app. split;[split;[split|]|].
  - constructor;[cbn [fst snd];lia|]. apply DeflateDictionaryCallPreA.blk_ivlsDS.
    intros i b _ found. pose proof (blocks b (in_or_app _ _ _ (or_intror (LibRepAP.bmapA_In _ _ _ _ found)))).
    cbn [fst snd];lia.
  - constructor;[cbn [fst snd];lia|constructor].
  - unfold P.fake_ivlsA;constructor;[cbn [fst snd];lia|]. constructor;[|constructor].
    cbn [fst snd]. unfold shadow_of,SHB,FK.FAKESZ,ATOP_MIN,ATOP_MAX in *. rewrite Z.shiftr_div_pow2 by lia.
    change (2^3) with 8. clear - fakebase fakeend atop atop_hi floor stack. Z.div_mod_to_equations;lia.
  - constructor;[cbn [fst snd];lia|constructor].
Qed.
Lemma real_stack a : sp<=a<2^64 -> m' (Mem.wa a)=m (Mem.wa a).
Proof.
  intros r;apply mu. pose proof (@ATOP_lo rc);pose proof site as (_ & floor & _);rewrite Mem.wa_unsigned by lia.
  apply (D.outside_highDS writes sp);[eapply Forall_impl;[|exact bands];intuition|lia].
Qed.
Lemma image_cells a cs : a+Z.of_nat (cells_size cs)<=AddrAUS.img_hi ->
  rw_cells psegsAUS m a cs -> rw_cells psegsAUS m' a cs.
Proof.
  intros endp cells;eapply rw_cells_transport;[exact cells|exact mu|exact mono|].
  apply D.disj_ofDS. eapply Forall_impl;[|exact bands]. intros iv [lo hi];left;lia.
Qed.
Lemma stack_cells a cs : sp<=a ->
  rw_cells psegsAUS m a cs -> rw_cells psegsAUS m' a cs.
Proof.
  intros lo cells;eapply rw_cells_transport;[exact cells|exact mu|exact mono|].
  apply D.disj_ofDS. eapply Forall_impl;[|exact bands]. intros iv [_ hi];right;lia.
Qed.
End After.
