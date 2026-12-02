(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBoundA DeflateParamsOpenA DeflateParamsStreamA
  DeflateParamsBodyA DictionaryRegionA BufferSourceA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ASpKitSA ArmFrameKitSA A_hinsPfA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflatePending_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Native:=DeflateParamsBoundA.Native.
Module Heap:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Source:=BufferSourceA.
Section Memory.
Context {rc:runConstT}.
Definition preserved W pv so outl :=
  disjoint_from W pv 36 /\ disjoint_from W so (zlength (outl:list Z)) /\ disjoint_from W SA4_SCOUT 8.
Lemma fields W F m m' pv so oc outl w40 w56 :
  preserved W pv so outl -> munch W m m' -> wmono psegsAS m m' ->
  (forall x,ac_s1 F<=x<2^64 -> m' (Mem.wa x)=m (Mem.wa x)) ->
  rw_cells psegsAS m SA4_SCOUT [C8 (wz so)] ->
  Native.zs_cursorsA m pv 0 0 (so+zlength outl) (Z.of_N oc-zlength outl) ->
  rw_cells psegsAS m so [CB (length outl) (to_bytes outl)] ->
  rw_cells psegsAS m (ac_s1 F+40) (DeflateParamsOpenA.saved pv w40 (wz (Z.of_N oc)) w56 (wz (pv+32))) ->
  rw_cells psegsAS m' SA4_SCOUT [C8 (wz so)] /\
  Native.zs_cursorsA m' pv 0 0 (so+zlength outl) (Z.of_N oc-zlength outl) /\
  rw_cells psegsAS m' so [CB (length outl) (to_bytes outl)] /\
  rw_cells psegsAS m' (ac_s1 F+40) (DeflateParamsOpenA.saved pv w40 (wz (Z.of_N oc)) w56 (wz (pv+32))).
Proof.
  intros (stream & output & global) mu wm same gc (ni & ai & no & ao) bytes saved.
  split;[eapply rw_cells_transport;[exact gc|exact mu|exact wm|exact global]|].
  split.
  - split;[|split;[|split]].
    all: eapply rw_cells_transport;[first [exact ni|exact ai|exact no|exact ao]|exact mu|exact wm|].
    all: apply (ASpKitSA.disjoint_from_sub W pv 36);[exact stream|cbn;lia|cbn;lia].
  - split;[eapply rw_cells_transport;[exact bytes|exact mu|exact wm|change (disjoint_from W so (Z.of_nat (length outl+0)));rewrite Nat.add_0_r;exact output]|].
    eapply A_hinsPfA.rw_cells_agreeA;[exact saved|].
    pose proof (rw_cells_bound _ _ _ _ saved). intros a ha;apply same;lia.
Qed.
Definition pendingW F FB := [(FB+416,FB+420);(FB+432,FB+436);(ac_lo F+4096,ac_s1 F)].
Lemma pending_region resv F FB R d s m c sv slot z ds n pv so outl :
  DeflateParamsBodyA.ctx04 resv F FB sv -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
  DeflateParamsBodyA.held04 d slot z ds n -> nthN slot (pws c) 0=pv ->
  Source.located (Source.Output so) m -> 0<=zlength outl<=16384 ->
  preserved (pendingW F FB) pv so outl.
Proof.
  intros (ok & top & fake & len & reserve) inv (small & at_slot) ptr located size.
  destruct (DeflateParamsStreamA.stream (arm_ctxA F FB) R d s m c slot z ds n pv inv small at_slot ptr)
    as (la & lb & er & hs & hp & a & k & opened & hr & rep & inla & base & span & (block & _ & high & _) & dr & _).
  pose proof opened as (_ & _ & _ & _ & scratch & heap & _). pose proof (ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & _).
  pose proof (proj1 (ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c la lb er ok opened)) as ne.
  pose proof (deflatePending_siteSA_proof.fb_factsSA AI (arm_ctxA F FB) R (psa_m s) la lb m FB heap site (or_introl eq_refl) ne)
    as (_ & fbhi & img & _ & _ & apart).
  destruct (Source.find (arm_ctxA F FB) R s m la lb (Source.Output so) d located scratch heap) as (op & out_member).
  assert (sa:In (hp,a,k) (ac_lb (arm_ctxA F FB)++la++lb)) by (apply in_or_app;right;apply in_or_app;left;exact inla).
  assert (oa:In (op,so-16,16400) (ac_lb (arm_ctxA F FB)++la++lb)) by (apply in_or_app;right;apply in_or_app;left;exact out_member).
  pose proof (apart _ sa) as d1;pose proof (apart _ oa) as d2.
  pose proof (Heap.blkA_range AI _ _ _ _ _ _ _ _ heap oa) as (_ & _ & hi).
  unfold ab3_addr,ab3_size in d1,d2,hi. cbn [fst snd] in d1,d2,hi.
  pose proof ok as (_ & floor & depth & _). pose proof (@ATOP_lo rc).
  assert (address:SA4_SCOUT+8<=AddrAS.img_hi) by (vm_compute;easy).
  unfold preserved,pendingW;cbn [disjoint_from];repeat split;try exact I;lia.
Qed.
Lemma note_region resv F FB R d s m c sv slot z ds n pv so outl :
  DeflateParamsBodyA.ctx04 resv F FB sv -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
  DeflateParamsBodyA.held04 d slot z ds n -> nthN slot (pws c) 0=pv ->
  Source.located (Source.Output so) m -> 0<=zlength outl<=16384 ->
  preserved (A_nsiteS.noteWA (arm_ctxA F FB) (ac_s1 F)) pv so outl.
Proof.
  intros (ok & top & fake & len & reserve) inv (small & at_slot) ptr located size.
  destruct (DeflateParamsStreamA.stream (arm_ctxA F FB) R d s m c slot z ds n pv inv small at_slot ptr)
    as (la & lb & er & hs & hp & a & k & opened & hr & rep & inla & base & span & (block & _ & high & _) & dr & _).
  pose proof opened as (_ & _ & _ & _ & scratch & heap & _). pose proof (ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & _).
  assert (stack:ac_s1 F<=ac_sp (arm_ctxA F FB)) by (change (ac_s1 F<=ac_sp F);unfold SA_DS_FRAME in top;lia).
  assert (sa:In (hp,a,k) (ac_lb (arm_ctxA F FB)++la++lb)) by (apply in_or_app;right;apply in_or_app;left;exact inla).
  pose proof (Heap.In_LBa_l _ _ _ _ sa) as hb.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AHI_hb_fake _ _ _ _ _ hp a k heap hb) as sep.
  pose proof (Heap.V_apart_blk AI (arm_ctxA F FB) 0 R s la lb m heap site _ sa) as vsep.
  change (a+k<=V_A (arm_ctxA F FB) \/ V_A (arm_ctxA F FB)+SA_V_SIZE<=a) in vsep.
  pose proof (DictionaryRegionA.shadow_span (arm_ctxA F FB) (ac_s1 F) site stack) as (sp0 & sp1 & fk0 & fk1).
  pose proof (DeflateParamsStreamA.Base.ablk_lin _ _ block) as (img & _).
  change (AddrAS.img_hi<=a) in img. pose proof site as (_ & floor & _).
  assert (shsep:a+k<=SHB \/ 2^47/8+SHB<=a) by (destruct block as [[_ h]|[h _]];[left;change (a+k<=2147446784) in h;unfold SHB;lia|right;exact h]).
  assert (of1:RSTDOUT+232<=AddrAS.img_hi) by (apply Z.leb_le;vm_compute;reflexivity).
  assert (of2:RSTDOUT_BUF+1024<=AddrAS.img_hi) by (apply Z.leb_le;vm_compute;reflexivity).
  split.
  - unfold A_nsiteS.noteWA. unfold SA_V_SIZE in vsep. cbn [disjoint_from fst snd]; repeat split;try exact I;lia.
  - split;[exact (DictionaryRegionA.heap_area (arm_ctxA F FB) (ac_s1 F) site stack Source.ScratchOutput R d s m c so (zlength outl) inv located size)|].
    apply (DictionaryRegionA.static_scratch (arm_ctxA F FB) (ac_s1 F) site stack). right;left;reflexivity.
Qed.
End Memory.
