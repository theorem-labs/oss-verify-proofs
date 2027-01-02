(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Frame Cells Mem AddrEval MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzRepsCAU GzWriteSAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FakeHeapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU DriverCloseDepthA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AFpZone AInstanceFSAU AMalloc_iface ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeStartAU CharNativeEntryAU CharNativeSpaceAU CharPrivateFrameAU CharCalleePreAU
  CharNativeRetireAU CharNativeReleaseAU CharNativeCleanupAU CharNativeMemoryAU CharNativeRepresentationAU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z:=(Z_to_bv 64 z).
Local Notation pc ofs:=(wz (addr! (AddrAUS.f_gzputc+ofs))).
Local Notation top:=CharNativeStartAU.aligned.
Local Notation base:=CharNativeStartAU.local_base.
Local Notation localsp:=CharNativeStartAU.local_sp.
Local Notation nest:=CharCalleePreAU.nested_fake.
Local Notation blocks:=GzCallAU.gz_blocksA.
Local Notation live f bs:=(if f=?0 then bs else ABase.mkABlock (ABase.ABFake 0) f 64::bs).
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation handle:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Definition preserved top0 fake FK a :=
  CharPrivateFrameAU.protected (nest fake FK) (localsp top0 fake) a /\ a<>base top0 fake+32.
Section Return.
  Context {rc:runConstT}.
  Local Notation AI:=(@AInstanceFSAU.AI_SA rc).
  Local Notation heap:=(AMalloc_iface.AHEAP AI).
  Lemma coarsen L R st blocks0 m mf lo sp top0 fake :
    ATOP+4096<=lo -> lo+4096<=top0 -> top0<=sp-96 ->
    heap L R st (live fake blocks0) m -> munch (CharNativeCleanupAU.writes L top0 fake) m mf ->
    munch (CharNativeMemoryAU.windows (ABase.al_fake L) lo sp top0) m mf.
  Proof.
    intros LOW ROOM TOP HE MU x OUT. apply MU.
    unfold CharNativeCleanupAU.writes,CharNativeMemoryAU.windows,CharNativeMemoryAU.ranges in *. destruct (fake=?0).
    - cbn [outside app fst snd] in *;intuition lia.
    - pose proof HE as (_ & _ & _ & HA). pose proof (AFake_iface.afake_lb L _ m 0 fake 64 HA (or_introl eq_refl))
        as (_ & _ & _ & _ & BEG & END & _ & _ & pos & _ & _ & _ & FLAG).
      cbn [outside app fst snd] in *. unfold shadow_of,AFake_iface.FAKESZ in *. rewrite !Z.shiftr_div_pow2 in * by lia.
      Z.div_mod_to_equations;intuition lia.
  Qed.
  Lemma restore resv ticks L R R' m st d LB bs FK lo B sp tp fc p g fake mm m1 st1 d1 bs1 g1
    x1 x8 x9 x18 x19 x20 x21 x22 x23 F1 fc1 x1' x2' x3 x5 x6 x7 x9' x10 x11 x12 x13 x14 x15 x16 x17 x19' x20' x23'
    x24 x25 x26 x27 x28 x29 x30 x31 (from_write:bool) Q :
    let t:=top sp in let b:=base t fake in let sh:=shadow_of b in
    0<=sp<2^64 ->
    write_prekit44 AI resv DriverCloseDepthA.depth ticks L R m st d LB bs FK x1 (wz sp) tp fc lo B ->
    CharNativeStartAU.frame R m x1 x8 x9 x18 x19 x20 x21 x22 x23 L st d LB bs FK lo sp p g fake mm ->
    AFpZone.fpk L R R' -> heap L R' (psa_m st1) (blocks LB bs1 (nest fake FK)) m1 ->
    mem_inv psegsAUS m1 -> handle m1 d1 bs1 p g1 ->
    DrvAgree.magree psegsAUS (preserved t fake FK) mm m1 ->
    (forall mf v,mem_inv psegsAUS mf -> wmono psegsAUS m1 mf -> munch (CharNativeCleanupAU.writes L t fake) m1 mf ->
      rw_cells psegsAUS mf sh (repeat (C1 (Z_to_bv 8 (if fake=?0 then 0 else 245))) 8) ->
      heap L R' (psa_m st1) (blocks LB bs1 FK) mf -> handle mf d1 bs1 p g1 ->
      evtF psegsAUS R' Q (MS (mkR x1 (wz sp) x3 tp x5 x6 x7 x8 x9 x10 v x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
        x24 x25 x26 x27 x28 x29 x30 x31) F1 (ret_pc x1) fc1 None mf (seg_rom psegsAUS))) ->
    evtF psegsAUS R' Q (MS (mkR x1' x2' x3 tp x5 x6 x7 (wz sp) x9' x10 x11 x12 x13 x14 x15 x16 x17
      (wz fake) x19' x20' (wz b) (wz sh) x23' x24 x25 x26 x27 x28 x29 x30 x31) F1 (if from_write then pc 0x340 else pc 0x2d0)
      fc1 None m1 (seg_rom psegsAUS)).
  Proof.
    intros t b sh SP PRE FR PK HE MI H MG K.
    pose proof (CharNativeEntryAU.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
    assert (U:bv_unsigned (wz sp)=sp) by (rewrite Z_to_bv_unsigned;change (sp mod (2^64)=sp);now apply Z.mod_small).
    cbv zeta in EF. rewrite U in EF. fold (top sp) in EF. fold t in EF.
    destruct EF as (_ & _ & _ & _ & _ & LOW & ROOM & S47 & _ & AL & RI & RS & _ & SR & _).
    assert (AB:sp-127<=t<=sp-96 /\ t mod 32=0).
    { unfold t,top. change (2^64-32) with 18446744073709551584. rewrite ShadowKitA.land_m32 by lia. Z.div_mod_to_equations;lia. }
    assert (T8:t mod 8=0) by (clear -AB;Z.div_mod_to_equations;lia).
    pose proof (@RunDraw.atop_range rc) as ATR.
    assert (HA:heap L R' (psa_m st1) (live fake (blocks LB bs1 FK)) m1).
    { unfold nest,blocks in HE |- *. destruct (fake=?0);[exact HE|].
      eapply AMalloc_iface.AI_perm;[apply Permutation_sym,Permutation_middle|exact HE]. }
    assert (RI':rng R' AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)) by
      (eapply AFpZone.rng_fpk;[exact PK|exact RI|apply AFpZone.zapart_img;change (AddrAUS.img_lo+(AddrAUS.img_hi-AddrAUS.img_lo)<=AddrAUS.img_hi);lia]).
    assert (RS':rng R' lo (sp-lo)) by (eapply AFpZone.rng_fpk;[exact PK|exact RS|apply AFpZone.zapart_atop;lia]).
    assert (SR':rng R' (shadow_of (t-64)) 8).
    { eapply AFpZone.rng_fpk;[exact PK|exact SR|]. apply AFpZone.zapart_hi.
      rewrite GzDpostSeqAU.shad_shadow_ofA. apply GzDpostSeqAU.shadow_of_monoA;lia. }
    destruct (CharNativeSpaceAU.physical L R' (psa_m st1) (blocks LB bs1 FK) m1 fake lo sp t HA LOW
      ltac:(lia) (proj1 AB) S47 RS' SR') as (F0 & FBMAX & S0 & S1 & SEP & E & RS2 & RF & RH).
    fold b in F0,FBMAX,S0,S1,SEP,E,RF,RH. fold sh in S0,S1,SEP,RH.
    change (0<=b) in F0. change (b+64<=sp-72) in FBMAX.
    change (0<=sh) in S0. change (sh+8<=sp-72) in S1. change (b+64<=sh \/ sh+8<=b) in SEP.
    change (fake=0 \/ fake=b /\ 0<b) in E. change (rng R' b 64) in RF. change (rng R' sh 8) in RH.
    assert (BA:b mod 8=0).
    { unfold b,base. destruct (fake=?0) eqn:N;[Z.div_mod_to_equations;lia|].
      try rewrite N in HA. pose proof HA as (_ & _ & _ & HA').
      pose proof (AFake_iface.afake_lb L _ m1 0 fake 64 HA' (or_introl eq_refl)) as (_ & _ & _ & FF & _).
      Z.div_mod_to_equations;lia. }
    destruct FR as [_ _ _ _ _ _ _ _ HEADER SHADOW SAVE FLAG]. fold t in HEADER,SHADOW,FLAG. fold b in HEADER,SHADOW,FLAG. fold sh in SHADOW,FLAG.
    pose proof (proj1 (proj1 (ABytes.rw_cells_app _ mm b [C8 (wz 0x41b58ab3)] _) HEADER)) as HD.
    eapply CharNativeRetireAU.close_frame with (flag:=AFake_iface.fflag L 0 fake);
      try solve [eassumption|lia].
    - eapply DrvAgree.rw_cells_magree;[exact MG|exact SAVE|]. intros a A. unfold preserved. cbn [cells_size csize] in A.
      split;[left;left;unfold localsp,base;destruct (fake=?0);lia|fold b;lia].
    - eapply DrvAgree.rw_cells_magree;[exact MG|exact HD|]. intros a A. unfold preserved. cbn [cells_size csize] in A.
      split;[left;apply CharPrivateFrameAU.local_bytes;fold b;lia|fold b;lia].
    - eapply DrvAgree.rw_cells_magree;[exact MG|exact SHADOW|]. intros a A. unfold preserved. cbn [map cells_size csize] in A.
      split;[apply CharPrivateFrameAU.shadow_bytes;fold b;fold sh;lia|fold b;lia].
    - intro NZ. destruct (FLAG NZ) as (RANGE & FS & OLD & PTR & _).
      assert (N:(fake=?0)=false) by (apply Z.eqb_neq;exact NZ). assert (EB:b=fake) by (unfold b,base;now rewrite N).
      try rewrite N in HA. pose proof HA as (_ & _ & _ & HA').
      pose proof (AFake_iface.afake_flag L _ m1 0 fake 64 HA' (or_introl eq_refl)) as SCORE.
      split;[lia|]. split;[exact FS|]. split.
      + exact (proj1 (proj2 (FakeHeapAU.gzv_fake_flag_SA _ _ _ _ _ 0 fake 64 HA (or_introl eq_refl)))).
      + split;[|eexists;exact SCORE]. rewrite EB. eapply DrvAgree.rw_cells_magree;[exact MG|exact PTR|].
        intros a A. unfold preserved. cbn [cells_size csize] in A. split;[left;apply CharPrivateFrameAU.local_bytes;fold b;lia|fold b;lia].
    - intros mf v IMF WM MU _ SF DONE.
      change (munch (CharNativeCleanupAU.writes L t fake) m1 mf) in MU.
      assert (OUT:heap L R' (psa_m st1) (blocks LB bs1 FK) mf).
      { unfold CharNativeCleanupAU.writes in MU. destruct (Z.eq_dec fake 0) as [->|N].
        - rewrite Z.eqb_refl in HA,MU. eapply (CharNativeReleaseAU.real L R' (psa_m st1) _ m1 mf (t-64));try solve [eassumption|lia|Z.div_mod_to_equations;lia].
        - assert (E':(fake=?0)=false) by (apply Z.eqb_neq;exact N). rewrite E' in MU,HA.
          eapply (CharNativeReleaseAU.grant L R' (psa_m st1) _ m1 mf fake);try solve [eassumption|exact (DONE N)]. }
      apply K;try assumption.
      eapply (CharNativeRepresentationAU.handle_kept m1 mf d1 LB bs1 FK p g1);[exact H|exact WM|].
      pose proof (coarsen L R' (psa_m st1) (blocks LB bs1 FK) m1 mf lo sp t fake LOW ltac:(lia) ltac:(lia) HA MU) as WIN.
      intros id a n I. apply (CharNativeMemoryAU.allocated_bytes L R' (psa_m st1) _ m1 mf lo sp t HA LOW ltac:(lia) ltac:(lia) S47 T8 WIN id a n).
      destruct (fake=?0);simpl;auto.
  Qed.
End Return.
