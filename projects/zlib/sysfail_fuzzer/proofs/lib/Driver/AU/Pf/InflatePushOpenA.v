(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflatePushResult LibBlkMapA GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_infpush_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ZtLawsPfA ZtSyncPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU RTlsA ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ZtRepA ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AFpZone
  AciCellsStatSAU AciCellsSAU AciLocaleSAU AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_hsiteS A_hinsPfA LibRepA LibRepAP ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushSeparateA
  CallerHeapFrameA ZlibCallerInvariantA ZlibCallerBytesA DeflateParamsScratchA InflateDictionaryPreserveA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation in_payload b a := (ab3_addr b+16<=a<ab3_addr b+ab3_size b).

Local Lemma header_payload m la ha e r a :
  ZtRepA.head_repA m la ha e -> In r (ZtRepA.head_rangesA ha e) -> fst r<=a<fst r+snd r ->
  exists b, In b la /\ in_payload b a.
Proof.
  assert (entry:forall p n,LibRepA.in_lib_arenaA la p n -> p<=a<p+n -> exists b, In b la /\ in_payload b a).
  { intros p n (b & member & addr & size) hit. exists b;split;[|lia].
    apply A_minvA.In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact member. }
  assert (buffer:forall key opt,ZtRepA.obuf_cellsA m la ha key opt -> In r (ZtRepA.obuf_rangeA ha key opt) ->
    fst r<=a<fst r+snd r -> exists b, In b la /\ in_payload b a).
  { intros key [bytes|] rep ranges hit;[|contradiction]. destruct rep as (p & address & storage & _).
    unfold ZtRepA.obuf_rangeA in ranges;rewrite address in ranges;destruct ranges as [<-|[]].
    exact (entry p _ storage hit). }
  destruct e as [id g]. intros (_ & (p & address & storage & _) & extra & name & comment) ranges hit.
  unfold ZtRepA.head_rangesA in ranges;rewrite address in ranges.
  apply in_app_or in ranges as [[<-|[]]|ranges];[exact (entry p _ storage hit)|].
  apply in_app_or in ranges as [one|ranges];[exact (buffer _ _ extra one hit)|].
  apply in_app_or in ranges as [two|three];[exact (buffer _ _ name two hit)|exact (buffer _ _ comment three hit)].
Qed.

Local Lemma filed_vm d (c:vmc) pay cfg slot z ist zr ist' hd' nb tick :
  vm_rel HP pay cfg d c -> (N.to_nat slot < length (d_h d))%nat ->
  let old:=nthN slot (d_h d) h_empty in h_kind old=DslZlib.K_INF -> h_p old=Some (ZO_inf z ist) ->
  vm_rel HP pay cfg (InflatePushResult.file (sd_alloc_n (sd_blocks d (nb++d_blocks d)) tick)
    slot (h_n old) (zr_strm zr) ist' (is_head ist) hd') c.
Proof.
  intros rel room old kind payload.
  destruct rel as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14
    & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & handles & r28 & r29).
  assert (room':(N.to_nat slot < length (mv_h c))%nat) by (rewrite <- (hs_rel_length _ _ _ handles);exact room).
  assert (before:=hs_rel_nth HP _ _ (N.to_nat slot) h_empty hzero handles room).
  set (v:=nth (N.to_nat slot) (mv_h c) hzero) in *.
  assert (stay:set_nth (N.to_nat slot) (mv_h c) v=mv_h c) by
    (apply A_hinsPfA.set_nth_nth_errorA;apply nth_error_nth';exact room').
  rewrite <-nthN_nth in before;fold old in before. destruct v as [[k p] n].
  unfold h_rel in before;rewrite kind,payload in before.
  assert (updated:hs_rel HP (set_nth (N.to_nat slot) (d_h d)
      {|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf (zr_strm zr) ist');h_n:=h_n old|}) (mv_h c)).
  { rewrite <-stay. eapply A_hinsPfA.hs_rel_putA;[exact handles|exact room'|exact before]. }
  unfold InflatePushResult.file,InflatePushResult.synchronize,vm_rel;destruct (is_head ist=?0);
    cbn -[set_nthN zlength hs_rel h_n old];rewrite set_nthN_set_nth;
    repeat (split;[assumption|]);assumption.
Qed.

Definition image_kept {rc:runConstT} m mx :=
  forall x, ABase.in_ranges (AMalloc_iface.aci AI) x -> ~A_hookStmt.hook_XA x -> ZlibCallerBytesA.kept m mx x.

Theorem from_post_with_frame {rc:runConstT} F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    R d s la lbl nl ha c slot z pv inp outp cap hp input ist m er ist' zr hd' d' s' R' ms' :
  let hd:=DslZlib.hd_lookup (zt_heads (d_t d)) (is_head ist) in
  let old:=nthN slot (d_h d) h_empty in
  let final:=InflatePushResult.file d' slot (h_n old) (zr_strm zr) ist' (is_head ist) hd' in
  A_infwStmt.infw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (ac_L F) R d s (ac_lb F++la) lbl (ac_fk F) ha (ac_lo F) pv inp outp cap hp input ist hd m
    (((ist',zr),hd'),d') s' R' ms' ->
  actx_siteA F -> ac_lo F<=bv_unsigned sp<=ac_sp F ->
  A_minvA.MemInvAo LR HP AI F R d s m c la lbl er ->
  LibRepFullA.librepFullAH ha m d (pws c) la lbl -> (slot<16)%N -> h_p old=Some (ZO_inf z ist) ->
  nth (N.to_nat slot) (pws c) 0=pv ->
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (Z_to_bv 64 outp)] ->
  0<=outp<2^64 -> cap<=16384 -> A_infwStmt.head_atA ha ist hp ->
  AMalloc_iface.AHEAP AI (ac_L F) R' (ModelA.psa_m s') (A_minvA.LBa F la (nl++lbl)) (ms_mem ms') ->
  LibRepFullA.librepFullAH ha (ms_mem ms') final (pws c) la (nl++lbl) -> ArmSpecSA.dinv final ->
  (A_minvA.MemInvAo LR HP AI F R' final s' (ms_mem ms') c la (nl++lbl) er /\ image_kept m (ms_mem ms')) /\
  presFA AI F (winVA F) m (ms_mem ms').
Proof.
  intros hd old final native site stack opened library small selected word output bound capacity pointer heap' rep' driver'.
  pose proof opened as (_ & old_vm & _ & _ & scratch & heap & _).
  pose proof library as (_ & [table slots] & _ & _ & _ & _ & count & _ & _ & ztinv & _).
  pose proof (slots (N.to_nat slot) ltac:(lia)) as (kind & _ & object).
  rewrite <- nthN_nth in kind,object. fold old in kind,object;rewrite selected in kind,object.
  rewrite word in object. destruct object as [(bi & member_i & addr_i & size_i) _].
  assert (room:(N.to_nat slot < length (d_h d))%nat) by (rewrite count;lia).
  destruct native as (grow & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
    & fr & fc & mx & nb & grant & state & _ & allocation & _ & _ & _ & _ & _ & stdout & aef & mem_ok &
    runtime & returned_stack & _ & frame & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & kept).
  assert (memory:ms_mem ms'=mx) by now rewrite state.
  rewrite memory in heap',rep' |- *.
  set (bm:=LibRepA.bmapA (d_blocks d) lbl).
  set (X:=fun x=>LibRepA.fp_strmA pv x \/ LibRepA.fp_blksA bm (LibRepA.inf_blksA ist) x \/
    outp<=x<outp+cap \/ (hp<>0 /\ A_infwStmt.hfpA ha (is_head ist) hd' x)).
  assert (located:forall x,X x -> (exists b, In b la /\ in_payload b x) \/
    exists b, In b lbl /\ ab3_addr b<=x<ab3_addr b+ab3_size b).
  { intros x [strm|[(id & b & _ & lookup & hit)|[out_hit|[nonnull (r & listed & hit)]]]].
    - left;exists bi;split;[apply A_minvA.In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact member_i|].
      unfold LibRepA.fp_strmA in strm;lia.
    - right;exists b;exact (conj (LibBlkMapA.bmapA_In _ _ _ _ lookup) hit).
    - destruct (InflatePushSeparateA.output_payload F la lbl (ac_L F) R _ m heap d outp cap scratch output bound capacity)
        as (b & tail & range). left;exists b;exact (conj (A_minvA.In_scr_tailA _ _ tail) (range x out_hit)).
    - destruct ztinv as (_ & _ & _ & heads & _).
      assert (in_old:In old (d_h d)) by (unfold old;rewrite nthN_nth;apply nth_In;exact room).
      destruct (heads old z ist in_old selected) as [zero|present].
      { unfold A_infwStmt.head_atA in pointer;rewrite zero,Z.eqb_refl in pointer;contradiction. }
      pose proof (P_infpush_lib.hd_lookup_In20 _ _ present) as entry;fold hd in entry.
      pose proof (ZtLawsPfA.sublA_incl _ _ r (ZtSyncPfA.head_ranges_keptSA ha _ hd hd' kept) listed) as prior.
      destruct table as (_ & _ & records & _). left.
      exact (header_payload _ _ _ _ r x (proj1 (Forall_forall _ _) records _ entry) prior hit). }
  set (unchanged:=fun x=> ~A_hookStmt.hook_XA x -> ZlibCallerBytesA.kept m mx x).
  assert (outside:forall x,0<=x<2^64 ->
    AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (A_minvA.LBa F la lbl) (bv_unsigned sp) x ->
    ~X x -> unchanged x).
  { intros x bounds client no_heap no_hook. apply frame;[exact bounds|now rewrite <- app_assoc|].
    intro changed;destruct changed as [stream|[blocks|[out_hit|[field|hook]]]];
      first [apply no_heap;unfold X;tauto|exact (no_hook hook)]. }
  destruct (CallerHeapFrameA.regions_of F R s m la lbl (bv_unsigned sp) X unchanged site (proj1 stack)
    heap located outside) as (stack_keep & _ & shadow_keep & vm_keep & buffer_keep & header_keep).
  pose proof (CallerHeapFrameA.image_of F R s m la lbl (bv_unsigned sp) X unchanged heap located outside) as all_image.
  split.
  2: { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateDictionaryPreserveA.presFA_refileIGA
         F R s la lbl (nl++lbl) (bv_unsigned sp) m mx (ac_L F) R' (ModelA.psa_m s') X A_hookStmt.hook_XA);
         [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateDictionaryPreserveA.yok_hookA
         |exact site|exact heap|exact (proj1 stack)|exact (proj2 stack)| |exact heap'|].
       - intros x bounds client safe. apply outside;[exact bounds|exact client| |];tauto.
       - intros x hit. destruct (located x hit) as [(b & member & range)|(b & member & range)];
           exists b;split;[apply in_or_app;now left|lia|apply in_or_app;now right|exact range]. }
  split;[|exact all_image].
  pose proof site as (_ & floor & _ & _ & _ & _ & buf & _ & _ & _ & (cl & fr_in & fr_room) & _).
  assert (heap_low:forall b,In b (ac_lb F++la++lbl) -> ABase.AIMG_HI<=ab3_addr b).
  { intros b member. destruct (A_minvA.blkA_range AI _ _ _ F la lbl m b heap member) as [bl _].
    exact (proj1 (ABase.ablk_lin _ _ bl)). }
  assert (vm_low:ABase.AIMG_HI<=ac_fr F).
  { pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap (A_minvA.In_LBa_fk F la lbl _ fr_in)) as [low _].
    exact low. }
  assert (high_hook:forall x,ABase.AIMG_HI<=x -> ~A_hookStmt.hook_XA x) by
    (intros x high;apply InflatePushSeparateA.hook_outside;now right).
  assert (img_range:forall x,LibRepA.statics_rngA x -> ABase.in_ranges (AMalloc_iface.aci AI) x).
  { intros x within. destruct AciCellsStatSAU.cell_dslcSAU as (iv & member & low & high).
    exists iv;split;[rewrite AInstanceFSAU.AI_SA_aci;apply in_or_app;left;exact (AciLocaleSAU.drv_img_rangesL_incl iv member)|].
    unfold A_DSLC_LO,A_DSLC_HI,LibRepA.statics_rngA in *;intuition lia. }
  assert (scratch':scratch_okA mx final la).
  { eapply (DeflateParamsScratchA.scratch_with_flags F R' s' m mx d final la (nl++lbl));
      [exact heap'|exact scratch| |].
    - destruct scratch as (fi & fo & fd & fw & _).
      unfold final,InflatePushResult.file,InflatePushResult.synchronize;rewrite allocation;destruct (is_head ist=?0);
        exact (conj fi (conj fo (conj fd fw))).
    - intros a w member cell. eapply LibRepAP.rw_cells_keepA;[exact cell|]. intros x _ hit.
      change (a<=x<a+8) in hit.
      assert (static:LibRepA.statics_rngA x).
      { destruct member as [<-|[<-|[<-|[<-|[]]]]];unfold LibRepA.statics_rngA;tauto. }
      apply all_image;[exact (img_range x static)|].
      unfold LibRepA.statics_rngA,A_hookStmt.hook_XA,PAEF_BLOCK in *;intuition lia. }
  assert (gz_run:forall j g,(j<16)%N -> h_p (nthN j (d_h final) h_empty)=Some (ZO_gz g) ->
    GzBoundS.gz_runU (d_steps final) g).
  { pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & tail).
    first [destruct tail as [prior _]|rename tail into prior].
    assert (before:d_h d'=d_h d) by exact (f_equal (@d_h _ _ _) allocation).
    destruct (InflatePushResult.filed_handles d' slot (h_n old) (zr_strm zr) ist' (is_head ist) hd'
      ltac:(rewrite before;exact room)) as (filed & others & _). fold final in filed,others.
    assert (steps:d_steps final=d_steps d).
    { unfold final,InflatePushResult.file,InflatePushResult.synchronize;rewrite allocation;destruct (is_head ist=?0);reflexivity. }
    intros j g within present;rewrite steps;apply (prior j g within). destruct (N.eq_dec j slot) as [->|different].
    - rewrite filed in present;discriminate.
    - now rewrite (others j different),before in present. }
  eapply (ZlibCallerInvariantA.opened_with_blocks F R R' d final s s' m mx c la lbl (nl++lbl) er er (bv_unsigned sp));
    first [exact site|exact opened|exact (proj1 stack)|exact (proj2 stack)|exact (AFpZone.fpk_of_le _ _ _ grow)|
      exact heap'|exact stdout|exact mem_ok|exact runtime|exact returned_stack|exact (ArmSpecSA.di_wf _ driver')|
      exact gz_run|exact scratch'|solve [exists ha;exact rep']|
      solve [unfold final,InflatePushResult.file,InflatePushResult.synchronize;rewrite allocation;
        destruct (is_head ist=?0);reflexivity]|idtac].
  - intros x range;apply stack_keep;[exact range|]. apply high_hook;pose proof (@ATOP_lo rc);
      unfold ATOP_MIN,ABase.AIMG_HI in *;lia.
  - intros x member no_hook _;exact (all_image x member no_hook).
  - intros x region;apply shadow_keep;[exact region|].
    assert (nonnegative:0<=x).
    { destruct region as [atop|[(iv & member & loc)|(k & y & n & member & loc)]].
      - pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia.
      - pose proof (AMalloc_iface.AI_aci_lo AI iv member);lia.
      - pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap member) as [low _].
        cbn [ABase.ab_addr] in low;unfold ABase.AIMG_HI in low;lia. }
    apply high_hook;rewrite ShzArithA.shadow_of_div;unfold SHB,ABase.AIMG_HI;Z.div_mod_to_equations;lia.
  - intros x range;apply vm_keep;[exact range|]. apply high_hook. unfold V_A,SAU_V_OFF in range;lia.
  - intros x range;apply buffer_keep;[exact range|]. apply high_hook;
      pose proof (heap_low (ac_buf F) (in_or_app _ _ _ (or_introl buf)));lia.
  - intros b x member size range;apply (header_keep b x member size range),high_hook.
    pose proof (heap_low b (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl member)))));lia.
  - unfold final,InflatePushResult.file,InflatePushResult.synchronize;destruct (is_head ist=?0);exact aef.
  - unfold final;rewrite allocation. exact (filed_vm _ c _ _ slot z ist zr ist' hd' nb _ old_vm room kind selected).
  - pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & cell & _).
    eapply LibRepAP.rw_cells_keepA;[exact cell|]. intros x _ hit.
    change (RERRNO_A<=x<RERRNO_A+4) in hit. apply all_image.
    + destruct AciCellsSAU.cell_errnoSAU as (iv & member & low & high);exists iv;split;[|lia].
      rewrite AInstanceFSAU.AI_SA_aci;apply in_or_app;left;exact (AciLocaleSAU.drv_img_rangesL_incl iv member).
    + unfold A_hookStmt.hook_XA,RERRNO_A,PAEF_BLOCK in *;lia.
  - pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & errno & _).
    unfold final,InflatePushResult.file,InflatePushResult.synchronize;rewrite allocation;destruct (is_head ist=?0);exact errno.
Qed.

Definition from_post_with_image {rc:runConstT} F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    R d s la lbl nl ha c slot z pv inp outp cap hp input ist m er ist' zr hd' d' s' R' ms'
    native site stack opened library small selected word output bound capacity pointer heap' rep' driver' :=
  proj1 (@from_post_with_frame rc F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    R d s la lbl nl ha c slot z pv inp outp cap hp input ist m er ist' zr hd' d' s' R' ms'
    native site stack opened library small selected word output bound capacity pointer heap' rep' driver').

Definition from_post {rc:runConstT} F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    R d s la lbl nl ha c slot z pv inp outp cap hp input ist m er ist' zr hd' d' s' R' ms'
    native site stack opened library small selected word output bound capacity pointer heap' rep' driver' :=
  proj1 (@from_post_with_image rc F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    R d s la lbl nl ha c slot z pv inp outp cap hp input ist m er ist' zr hd' d' s' R' ms'
    native site stack opened library small selected word output bound capacity pointer heap' rep' driver').
