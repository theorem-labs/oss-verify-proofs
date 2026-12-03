(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Frame Cells Mem Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA GzDpostSeqAU GzCallAU GzCallInstSAU GzCallInstFkSAU
  GzRepsCAU GzWriteSAU AFakeOkAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseDepthA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharPrivateFrameAU CharLiveReturnAU CharCalleePreAU CharNativeStartAU CharNativeEntryAU
  WriterDirectCellsAU WriterHandleAU CharNativeSpaceAU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z:=(Z_to_bv 64 z).
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation whandle:=(GzWriteSAU.gz_whandleAU gd gi).
Local Notation mapping d bs:=(bmapA (DState.d_blocks d) bs).
Local Notation base:=CharNativeStartAU.local_base.
Local Notation q:=CharNativeStartAU.local_sp.
Local Notation nest:=CharCalleePreAU.nested_fake.
Local Notation blocks:=GzCallAU.gz_blocksA.
Definition window b:=64*((b+32)/64).
Definition mark:=map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;1;243;243;243].
Lemma byte_input m b c : rw_cells psegsAUS m (b+32) [C1 (Z_to_bv 8 c)] ->
  bytes_at psegsAUS m (b+32) (GzStateP.zbytes [c mod 256]).
Proof.
  intros [[_ BY] _]. change (bytes_at psegsAUS m (b+32) [Z_to_bv 8 (c mod 256)]).
  replace (Z_to_bv 8 (c mod 256)) with (Z_to_bv 8 c) by (apply bv_eq;change (c mod 256=(c mod 256) mod 256);rewrite Z.mod_mod by lia;reflexivity).
  exact BY.
Qed.
Lemma asan m R b :
  0<=b -> b mod 8=0 -> amem_rng (b+32) 9 ->
  rw_cells psegsAUS m (shadow_of b) mark ->
  wr_at psegsAUS m (shadow_of (window b)) 8 -> rng R (shadow_of (window b)) 8 -> rng R (b+32) 1 ->
  TrampSysStmt2SAU.buf_asanA m R (b+32) 1.
Proof.
  intros B AL AREA SH WR SR BUF. set (h:=window b) in *.
  assert (HA:h mod 64=0 /\ h<=b+32<h+64) by (unfold h,window;Z.div_mod_to_equations;lia).
  assert (NS:nshz h 64=8%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. apply Nat2Z.inj. rewrite Z2Nat.id;Z.div_mod_to_equations;lia. }
  assert (SH32:shadow_of (b+32)=shadow_of b+4) by (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  right;split.
  - exists 1. split.
    + right. unfold shz_last_ok. Z.div_mod_to_equations;lia.
    + unfold shz_bytes. replace (nshz (b+32) 1) with 1%nat by
        (unfold nshz;replace (b+32+1-1) with (b+32) by lia;rewrite Z.sub_diag;reflexivity).
      rewrite SH32. exact (proj2 (proj1 (WriterDirectCellsAU.rw_cells_nthR m (shadow_of b) mark 4%nat _ SH eq_refl))).
  - split.
    + split;[exact AREA|]. split;[lia|]. exists h,(h+64). split;[exact (proj1 HA)|]. split;[Z.div_mod_to_equations;lia|].
      split;[lia|]. split;[lia|]. unfold ShadowWrA.shw. replace (h+64-h) with 64 by lia. now rewrite NS.
    + split;[|exact BUF]. unfold CalleeF6a.win_shad_rng. fold (window b). fold h.
      replace (64*((b+32+1+63)/64)) with (h+64) by (unfold h,window;Z.div_mod_to_equations;lia).
      change (rng R (AsanEmbed.shad h) (AsanEmbed.shad (h+64)-AsanEmbed.shad h)).
      rewrite !GzDpostSeqAU.shad_shadow_ofA. replace (shadow_of (h+64)-shadow_of h) with 8 by
        (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia). exact SR.
Qed.
Section Origin.
 Context {rc:runConstT}.
 Local Notation AI:=(@AInstanceFSAU.AI_SA rc).
 Local Notation kept:=(GzCallAU.gz_str_keptA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    (GzCallInstSAU.gzc_aclientA AI)).
 Lemma survives L R st m d LB bs FK tp t fake p g :
   let b:=base t fake in let qs:=q t fake in let fs:=nest fake FK in
   ATOP+4096<=qs -> qs<=b \/ fake<>0 -> 0<=qs<2^47 -> 0<=b -> b+64<2^47 -> tp=wz ABase.ATP ->
   AMalloc_iface.AHEAP AI L R st (blocks LB bs fs) m -> whandle m d bs p g ->
   kept (blocks LB bs fs) (wz qs) tp (b+32) 1 /\
   (forall a,b+32<=a<b+32+1 -> ~GzStateBlkA.gzfpA (mapping d bs) p g a).
 Proof.
   intros b qs fs LOW ORDER QR B CAP -> HE H. pose proof H as (_ & REP & _ & _ & IH).
   assert (SU:bv_unsigned (wz qs)=qs) by (apply wa_unsigned;lia).
   assert (ALT:qs<=b \/ (fake<>0 /\ b=fake /\ In (ABase.mkABlock (ABase.ABFake 0) b 64) fs)).
   { destruct (Z.eq_dec fake 0) as [E|NZ];[left;tauto|]. right. unfold b,fs,base,nest. rewrite (proj2 (Z.eqb_neq fake 0) NZ);split;[exact NZ|split;[reflexivity|left;reflexivity]]. }
   split.
   - intros a IN. rewrite SU. split.
     + destruct ALT as [Q0|(_ & _ & FKI)];[left;lia|].
       right;right;left. exists (ABase.mkABlock (ABase.ABFake 0) b 64);split;[unfold blocks;apply in_or_app;right;exact FKI|exact ltac:(cbn;lia)].
     + intro XS. destruct ALT as [Q0|(_ & _ & FKI)];[pose proof (GzCallInstSAU.gzc_xsys_belowA a XS);lia|].
       apply (GzCallInstSAU.gzc_aheap_off_xsysA AI L R st _ m (ABase.mkABlock (ABase.ABFake 0) b 64) a HE);[|cbn;lia|exact XS].
       unfold blocks. apply in_or_app;right;exact FKI.
   - intros a A X. destruct (WriterHandleAU.hnd_fp_blkA gd gi _ p g bs m a REP IH X) as (k & IN & MEM).
     destruct ALT as [Q0|(_ & _ & FKI)].
     + assert (IB:In (GzCallAU.to_ablockS k) (blocks LB bs fs)).
       { unfold blocks. apply in_or_app;left;apply in_map;apply in_or_app;right;exact IN. }
       destruct (GzCallInstSAU.gzc_aheap_below_lawA AI L R st _ m _ HE IB) as (_ & _ & TOP).
       change (LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) in TOP;lia.
     + eapply (GzCallInstFkSAU.gzc_aheap_fk_apartA AI L R st LB bs fs m k a HE);[apply in_or_app;right;exact IN|exact MEM|].
       exists (ABase.mkABlock (ABase.ABFake 0) b 64);split;[exact FKI|cbn;lia].
 Qed.
End Origin.

Section Physical.
 Context {rc:runConstT}.
 Local Notation AI:=(@AInstanceFSAU.AI_SA rc).
 Local Notation heap:=(AMalloc_iface.AHEAP AI).
 Lemma input resv ticks L R R' m st d LB bs FK lo B sp tp fc p g fake mm m1 st1 bs1
    x1 x8 x9 x18 x19 x20 x21 x22 x23 :
    let t:=CharNativeStartAU.aligned sp in let b:=base t fake in
    0<=sp<2^64 ->
    write_prekit44 AI resv DriverCloseDepthA.depth ticks L R m st d LB bs FK x1 (wz sp) tp fc lo B ->
    CharNativeStartAU.frame R m x1 x8 x9 x18 x19 x20 x21 x22 x23 L st d LB bs FK lo sp p g fake mm ->
    AFpZone.fpk L R R' -> heap L R' st1 (blocks LB bs1 (nest fake FK)) m1 ->
    DrvAgree.magree psegsAUS (CharLiveReturnAU.preserved t fake FK) mm m1 ->
    AddrAUS.img_hi<=b+32 /\ 0<b+32<2^47 /\ TrampSysStmt2SAU.buf_asanA m1 R' (b+32) 1.
 Proof.
    intros t b SP PRE FR FPK HE MG.
    pose proof (CharNativeEntryAU.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
    assert (U:bv_unsigned (wz sp)=sp) by (apply wa_unsigned;lia).
    cbv zeta in EF. rewrite U in EF. fold (CharNativeStartAU.aligned sp) in EF. fold t in EF.
    destruct EF as (_ & _ & _ & _ & _ & LOW & ROOM & S47 & TOP & AL & _ & RS & _ & SR & _).
    assert (AB:sp-127<=t<=sp-96 /\ t mod 32=0).
    { unfold t,CharNativeStartAU.aligned. change (2^64-32) with 18446744073709551584.
      rewrite ShadowKitA.land_m32 by lia. Z.div_mod_to_equations;lia. }
    pose proof (@RunDraw.atop_range rc) as ATR.
    pose proof PRE as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZERO & SW & (_ & RSO & _) & _) _].
    rewrite U in ZERO,SW. destruct FR as [HE0 _ _ WM _ _ _ _ _ SH _ _].
    change (rw_cells psegsAUS mm (shadow_of b) mark) in SH.
    assert (HA:heap L R' st1 (if fake=?0 then blocks LB bs1 FK else ABase.mkABlock (ABase.ABFake 0) fake 64::blocks LB bs1 FK) m1).
    { unfold nest,blocks in HE |- *. destruct (fake=?0);[exact HE|].
      eapply AMalloc_iface.AI_perm;[apply Permutation_sym,Permutation_middle|exact HE]. }
    assert (RS':rng R' lo (sp-lo)) by (eapply AFpZone.rng_fpk;[exact FPK|exact RS|apply AFpZone.zapart_atop;lia]).
    assert (SR':rng R' (shadow_of (t-64)) 8).
    { eapply AFpZone.rng_fpk;[exact FPK|exact SR|]. apply AFpZone.zapart_hi.
      rewrite GzDpostSeqAU.shad_shadow_ofA. apply GzDpostSeqAU.shadow_of_monoA;lia. }
    destruct (CharNativeSpaceAU.physical L R' st1 (blocks LB bs1 FK) m1 fake lo sp t HA LOW ltac:(lia) (proj1 AB) S47 RS' SR')
      as (B0 & BS & SH0 & SHE & SEP & CH & _ & RF & RSH).
    change (0<=b) in B0. change (b+64<=sp-72) in BS. change (b+64<=shadow_of b \/ shadow_of b+8<=b) in SEP.
    change (rng R' b 64) in RF. change (rng R' (shadow_of b) 8) in RSH.
    assert (PLACE:(fake=0 /\ b=t-64) \/ (fake<>0 /\ b=fake /\ b mod 64=0 /\ amem_rng b 64 /\ AddrAUS.img_hi<=b)).
    { destruct (Z.eq_dec fake 0) as [->|NZ];[left;split;[reflexivity|unfold b,base;now rewrite Z.eqb_refl]|].
      assert (N:(fake=?0)=false) by (apply Z.eqb_neq;exact NZ). assert (EB:b=fake) by (unfold b,base;now rewrite N).
      rewrite N in HA. pose proof HA as (_ & _ & _ & FA).
      pose proof (AFake_iface.afake_lb L _ m1 0 fake 64 FA (or_introl eq_refl)) as (_ & _ & _ & ALIGN & BEG & END & BLK & _).
      pose proof (ABase.ablk_lin _ _ BLK) as (HI & _). change (AddrAUS.img_hi<=fake) in HI.
      destruct (AFakeOkAU.afake_factsAU _ _ _ _ _ _ HA) as (_ & AM & _).
      right;split;[exact NZ|]. split;[exact EB|]. rewrite EB;split;[exact ALIGN|]. split;[|exact HI].
      unfold amem_rng,AFake_iface.FAKESZ in *;intuition lia. }
    assert (ALIGN:b mod 8=0) by (destruct PLACE as [[_ ->]|[_ [_ [N _]]]];Z.div_mod_to_equations;lia).
    assert (NEW:rw_cells psegsAUS m1 (shadow_of b) mark).
    { eapply DrvAgree.rw_cells_magree;[exact MG|exact SH|]. intros a A. change (shadow_of b<=a<shadow_of b+8) in A.
      split;[apply CharPrivateFrameAU.shadow_bytes;fold b;lia|fold b;lia]. }
    split;[destruct PLACE as [[_ ->]|[_ [_ [_ [_ HI]]]]];lia|]. split;[lia|]. apply asan;try assumption.
    - unfold amem_rng,HIGHMEM_LO,SHB. destruct PLACE as [[_ ->]|[_ [_ [_ [AM _]]]]];[right;lia|].
      unfold amem_rng,HIGHMEM_LO,SHB in AM;intuition lia.
    - destruct PLACE as [[-> EB]|[_ [_ [F64 _]]]].
      + set (h:=window b). assert (H:b<=h<=b+32 /\ h mod 64=0) by (unfold h,window;rewrite EB;Z.div_mod_to_equations;lia).
        assert (N:nshz h 64=8%nat) by (unfold nshz;rewrite !Z.shiftr_div_pow2 by lia;apply Nat2Z.inj;rewrite Z2Nat.id;Z.div_mod_to_equations;lia).
        assert (WW:ShadowWrA.shw psegsAUS m h 64).
        { assert (OK:GzDpostSeqAU.shok psegsAUS m h 64).
          { eapply (GzDpostSeqAU.shok_sub psegsAUS m (sp-DriverCloseDepthA.depth) DriverCloseDepthA.depth h 64 (conj ZERO SW));
              change DriverCloseDepthA.depth with 49152 in *;Z.div_mod_to_equations;lia. }
          exact (proj2 OK). }
        unfold ShadowWrA.shw in WW. rewrite N in WW.
        eapply DrvAgree.wr_at_magree;[exact MG|exact (Frame.wr_at_transport psegsAUS m mm _ _ WW WM)|].
        intros a A. unfold CharLiveReturnAU.preserved. split.
        * right;exists (8*(a-SHB)). split;[left;unfold q,base;rewrite Z.eqb_refl|].
          all: unfold shadow_of in *;rewrite ?Z.shiftr_div_pow2 in * by lia;Z.div_mod_to_equations;lia.
        * fold b. unfold shadow_of,SHB in A;rewrite Z.shiftr_div_pow2 in A by lia;Z.div_mod_to_equations;lia.
      + assert (E:window b=b) by (unfold window;Z.div_mod_to_equations;lia). rewrite E. exact (proj2 NEW).
    - destruct PLACE as [[-> EB]|[_ [_ [F64 _]]]].
      + set (h:=window b). assert (H:b<=h<=b+32 /\ h mod 64=0) by (unfold h,window;rewrite EB;Z.div_mod_to_equations;lia).
        eapply AFpZone.rng_fpk;[exact FPK| |apply AFpZone.zapart_hi;rewrite GzDpostSeqAU.shad_shadow_ofA;apply GzDpostSeqAU.shadow_of_monoA;lia].
        eapply rng_sub;[exact RSO| |];unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia.
      + assert (E:window b=b) by (unfold window;Z.div_mod_to_equations;lia). now rewrite E.
    - eapply rng_sub;[exact RF|lia|lia].
 Qed.
End Physical.
