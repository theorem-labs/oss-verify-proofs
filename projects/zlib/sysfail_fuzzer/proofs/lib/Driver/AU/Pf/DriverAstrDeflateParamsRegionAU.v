(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryRegionA BufferSourceAU DeflateParamsStreamA
  DriverAstrDeflateParamsScopeAU DeflateParamsSlotAU DeflatePrimeBodyA DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_minvA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflatePending_siteOSAU_proof.
Import ListNotations. Local Open Scope Z_scope.
Module Heap:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Note:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Q:=DeflatePrimeBodyA.
Definition pending_writes F FB:=[(FB+416,FB+420);(FB+432,FB+436);(ac_lo F,ac_s1 F)].
Section Regions.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem stream F FB R d s m c sv slot z ds n pv :
  Q.ctx09 resv F FB sv -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
  DeflateParamsSlotAU.held04 d slot z ds n -> nthN slot (pws c) 0=pv ->
  disjoint_from (pending_writes F FB) pv 36 /\ disjoint_from (Note.noteWA (arm_ctxA F FB) (ac_s1 F)) pv 36.
Proof.
  intros (ok & top & fake & len & reserve) inv (small & selected) ptr.
  pose proof (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) inv)) as ordinary.
  destruct (DeflateParamsStreamA.stream (arm_ctxA F FB) R d s m c slot z ds n pv ordinary small selected ptr)
    as (la & lb & er & ha & bp & a & k & opened & _ & rep & member & base & span & (block & pos & upper & _) & _).
  pose proof opened as (_ & _ & _ & _ & _ & heap & _).
  pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
  pose proof (proj1 (ArmFrameKitSA.arm_fb_apartSA _ HP AI F FB R d s m c la lb er ok opened)) as ne.
  pose proof (deflatePending_siteOSAU_proof.fb_factsSAU AI (arm_ctxA F FB) R (psa_m s) la lb m FB heap site (or_introl eq_refl) ne)
    as (fbbase & fbtop & img & _ & _ & _).
  assert (sa:In (bp,a,k) (ac_lb (arm_ctxA F FB)++la++lb)) by (apply in_or_app;right;apply in_or_app;now left).
  pose proof (Heap.In_LBa_l _ _ _ _ sa) as live.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AHI_hb_fake _ _ _ _ _ bp a k heap live) as fake_sep.
  pose proof ok as (_ & floor & _). pose proof (@ATOP_lo rc). split.
  - cbn [pending_writes disjoint_from];repeat split;try exact I;lia.
  - assert (stack:ac_s1 F<=ac_sp (arm_ctxA F FB)) by (change (ac_s1 F<=ac_sp F);unfold SAU_DS_FRAME in top;lia).
    pose proof (Heap.V_apart_blk AI _ 0 R s la lb m heap site _ sa) as vm_sep.
    change (a+k<=V_A (arm_ctxA F FB) \/ V_A (arm_ctxA F FB)+SAU_V_SIZE<=a) in vm_sep.
    pose proof (DictionaryRegionA.shadow_span (arm_ctxA F FB) (ac_s1 F) site stack) as (sh & sp_hi & sf & fk_hi).
    pose proof (DeflateParamsStreamA.Base.ablk_lin _ _ block) as (image & _).
    change (AddrAUS.img_hi<=a) in image. pose proof site as (_ & stacklo & _).
    assert (shsep:a+k<=SHB \/ 2^47/8+SHB<=a) by (destruct block as [[_ h]|[h _]];
      [left;change (a+k<=2147446784) in h;unfold SHB;lia|right;exact h]).
    assert (of1:RSTDOUT+232<=AddrAUS.img_hi) by (apply Z.leb_le;vm_compute;reflexivity).
    assert (of2:RSTDOUT_BUF+1024<=AddrAUS.img_hi) by (apply Z.leb_le;vm_compute;reflexivity).
    unfold Note.noteWA. unfold SAU_V_SIZE in vm_sep. cbn [disjoint_from fst snd];repeat split;try exact I;lia.
Qed.
Theorem global F FB sv :
  Q.ctx09 resv F FB sv -> disjoint_from (pending_writes F FB) AddrAUS.d_sc_out 8.
Proof.
  intros (ok & top & fake & _). pose proof (DeflateParamsStreamA.Base.ablk_lin _ _ fake) as (image & _).
  change (AddrAUS.img_hi<=FB) in image. pose proof ok as (_ & floor & _). pose proof (@ATOP_lo rc).
  assert (hi:AddrAUS.d_sc_out+8<=AddrAUS.img_hi) by (vm_compute;easy).
  assert (below:AddrAUS.d_sc_out+8<=ATOP_MIN) by (vm_compute;easy).
  cbn [pending_writes disjoint_from];repeat split;try exact I;left;lia.
Qed.
Theorem output F FB R d s m c sv so total :
  Q.ctx09 resv F FB sv -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
  0<so<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] -> 0<=total<=16384 ->
  disjoint_from (pending_writes F FB) so total /\ disjoint_from (Note.noteWA (arm_ctxA F FB) (ac_s1 F)) so total.
Proof.
  intros (ok & top & fake & len & reserve) inv positive cell size.
  pose proof (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) inv)) as ordinary.
  pose proof ordinary as (la & lb & er & opened). pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
  pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
  pose proof (proj1 (ArmFrameKitSA.arm_fb_apartSA _ HP AI F FB R d s m c la lb er ok opened)) as ne.
  pose proof (deflatePending_siteOSAU_proof.fb_factsSAU AI (arm_ctxA F FB) R (psa_m s) la lb m FB heap site (or_introl eq_refl) ne)
    as (fbbase & fbtop & img & _ & _ & _).
  pose proof (BufferSourceAU.find (arm_ctxA F FB) R s m la lb (BufferSourceAU.Output so) d (conj positive cell) scratch heap) as (op & listed).
  assert (member:In (op,so-16,16400) (ac_lb (arm_ctxA F FB)++la++lb)) by (apply in_or_app;right;apply in_or_app;now left).
  pose proof (Heap.In_LBa_l _ _ _ _ member) as inside.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AHI_hb_fake _ _ _ _ _ op (so-16) 16400 heap inside) as apart.
  pose proof (Heap.blkA_range AI _ _ _ _ _ _ _ _ heap member) as (_ & _ & hi). cbn [ab3_addr ab3_size fst snd] in hi.
  pose proof ok as (_ & floor & _). split.
  - cbn [pending_writes disjoint_from];repeat split;try exact I;lia.
  - assert (stack:ac_s1 F<=ac_sp (arm_ctxA F FB)) by (change (ac_s1 F<=ac_sp F);unfold SAU_DS_FRAME in top;lia).
    exact (DictionaryRegionA.heap_area (arm_ctxA F FB) (ac_s1 F) site stack BufferSourceAU.ScratchOutput R d s m c so total ordinary (conj positive cell) size).
Qed.
End Regions.
