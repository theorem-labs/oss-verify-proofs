(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializationFrameAU GzArmCallFsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK.
From Stdlib Require Import ZArith NArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS LibRepAP AcquireCloseA AcquireHeadA AcquireMemoryA PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InitBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_copyCS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcMidC ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A12_keepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AcquireReturnA A_hinsPfA StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.
Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_copyCS.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
#[local] Abbreviation fixed := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Outcome.
Context {rc:runConstT}.
Variables (F:actxA) (p:AsanCtrl.aptr) (A:Z) (HA:Z->option Z) (R:ExecF.footprint) (s:PStateA) (m:mem) (d0 d:DS) (c:vmc).
Variables (LA LBL:list (AsanCtrl.aptr*Z*Z)) (er:word) (sp n:Z)(z:zstrm)(source:deflate_state).
Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
#[local] Abbreviation head := ((p,A,128)::LA).
#[local] Abbreviation q := (A+16).
#[local] Abbreviation actual := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA).
#[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).

Definition above (m2 : mem) := forall B cs, sp<=B -> B+Z.of_nat (cells_size cs)<=2^47 ->
  rw_cells psegsAUS m B cs -> rw_cells psegsAUS m2 B cs.
Definition result os rcv d' s' R' ms' :=
  let m' := ms_mem ms' in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ dinv d' /\ mfSA 5 d d' /\ above m' /\ presFA AI F (fun _ => False) m m' /\
  match os with
  | None => rcv<>Z_OK /\ MemInvAo actual hpA AI F R' d' s' m' c head LBL er
  | Some ds => rcv=Z_OK /\ exists nb NL,
      MemInvAo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.pending (ZO_def z ds) q n nb) hpA AI F R' d' s' m' c head (NL++LBL) er
  end.
Theorem close os rcv d' s' R' ms' : zt_slot_okA (d_t d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.hput_eA DslZlib.K_DEF (ZO_def z source) n) -> actx_siteA F -> MemInvAo actual hpA AI F R d s m c head LBL er ->
  actual m d0 (pws c) LA LBL -> d_arena d=(p,128)::d_arena d0 -> d_h d=d_h d0 -> d_t d=d_t d0 -> d_blocks d=d_blocks d0 ->
  ac_lo F<=sp<=ac_sp F -> dinv d -> d_alloc_n d+5<2^31 ->
  Native.copy_postA AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA def_blksA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A12_keepA.keep_def12A 5 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcMidC.DC_STACK_C ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (ac_L F) R d s (ac_lb F++head) LBL (ac_fk F) HA (ac_lo F) q z source m ((os,rcv),d') s' R' ms' ->
  result os rcv d' s' R' ms'.
Proof.
  intros requested site inv origin arena oldh oldt oldb scan di room post.
  apply DriverAstrSerializationFrameAU.opened in inv as [inv valid].
  destruct origin as [origin _]. cbn [Native.copy_postA] in post.
  destruct post as (fp & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & m' & nb & NL & -> & fc0 & form & ticks & ids & nd & labels & heap & so & effect & mi & rt & stack & shadow & kept & rc_range & branch).
  unfold result. cbn [ms_mem MS]. pose proof inv as (_ & rel & _ & _ & _ & heap0 & _). pose proof origin as (_ & _ & _ & _ & _ & len & _).
  pose proof site as (_ & lo & _ & height & ceiling & _). pose proof (@ATOP_lo rc) as atop.
  assert (buffer : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KeepDefsSAU.astr_okSAU m').
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_fr_RK.astr_ok_keepSAU;[|exact valid].
    intros x in_buffer. apply kept.
    - change (AddrAUS.d_sc_astr<=x<AddrAUS.d_sc_astr+40001) in in_buffer. lia.
    - assert (aci : exists iv, In iv CI /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell.
      destruct aci as (iv & listed & low & high). right;left;exists iv;split;[exact listed|].
      pose proof (GzArmCallFsAU.dslcb_ok AddrAUS.d_sc_astr 40001 x eq_refl in_buffer). lia.
    - intros [written|hook]; change (AddrAUS.d_sc_astr<=x<AddrAUS.d_sc_astr+40001) in in_buffer.
      + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.geometry F R s m p A LA LBL heap0) as (_ & _ & _ & _ & image & _).
        unfold fp_strmA in written. lia.
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in hook. lia. }
  assert (word_sp : bv_unsigned (wz sp)=sp) by (change (sp mod (2^64)=sp);apply Z.mod_small;lia).
  rewrite word_sp in stack,kept. rewrite <- app_assoc in heap,kept.
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R' (psa_m s') (LBa F head (NL++LBL)) m') in heap.
  pose proof (InitBlocks.valid d d' nb 5 di room form ticks ids nd) as inv'.
  pose proof (InitBlocks.frame d d' nb 5 di form ticks) as budget.
  pose proof (InitBlocks.relation d d' nb form hpA (ac_pay F) (ac_cfg F) c rel) as rel'.
  assert (old : d_arena d'=d_arena d /\ d_t d'=d_t d /\ d_prog d'=d_prog d /\ d_cfg d'=d_cfg d /\ d_h d'=d_h d /\ d_steps d'=d_steps d) by (rewrite form;repeat split;reflexivity).
  assert (blocks : d_blocks d'=nb++d_blocks d) by (rewrite form;reflexivity).
  assert (lib_head : In (p,A,128) (lib_arenaA head)).
  { unfold lib_arenaA. cbn [length]. replace (S (length LA)-3)%nat with (S (length LA-3)) by lia. now left. }
  split;[exact fp|]. split;[exact inv'|]. split;[exact budget|]. split.
  - intros B cs low high initial_cells. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact initial_cells|].
    intros x bounds. assert (inside : sp<=x<2^47) by lia. assert (address : 0<=x<2^64) by lia.
    assert (outside : ~ Native.copyX q x). { intros [stream|hook].
    + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.geometry F R s m p A LA LBL heap0) as (_ & _ & _ & _ & _ & limit & _). unfold fp_strmA in stream;lia.
    + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA in hook.
      assert (ef0:PAEF_BLOCK+24<ATOP) by (unfold PAEF_BLOCK;lia).
      assert (fa:AddrAUS.d_fa_n+4<ATOP) by lia. lia. }
    exact (proj1 (kept x address (or_introl inside) outside)).
  - split.
    + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireMemoryA.presSA_call_heap AI F R s head LBL (fp_strmA q) sp m m' R' s' head (NL++LBL) heap0 site heap);[lia| |exact kept].
      intros x inside. right;exists (p,A,128);split;[exact lib_head|change (A<=x<A+128);unfold fp_strmA in inside;lia].
    + destruct os as [ds|].
      * destruct branch as (ok & perm & stream & gh & status & wrap & idx). split;[exact ok|]. exists nb,NL.
      apply DriverAstrSerializationFrameAU.opened. split;[|exact buffer].
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireReturnA.succeeded F p A HA R R' s s' m m' d0 d d' c LA LBL NL er sp) with (nb:=nb);
        first [exact site|exact inv|exact origin|exact arena|exact oldh|exact oldt|exact oldb|exact len|exact scan|exact fp|exact kept|exact heap|exact so|exact effect|exact mi|exact rt|exact stack
          |exact rel'|exact (di_wf _ inv')|exact old|exact labels|exact blocks|reflexivity|exact perm|exact (InitBlocks.disjoint d d' nb di ids)|exact stream|idtac].
      cbn [zt_slot_okA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.hput_eA h_p h_n] in requested |- *. rewrite (proj1 (proj2 old)).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.def_hdr_ok,DeflateHdrpDef.HDRP in requested |- *. rewrite gh,status,wrap,idx. exact requested.
      * destruct branch as (bad & no_nb & no_nl). split;[exact bad|]. subst nb NL.
      apply DriverAstrSerializationFrameAU.opened. split;[|exact buffer].
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireReturnA.failed F p A HA R R' s s' m m' d0 d d' c LA LBL [] er sp);
        first [exact site|exact inv|exact origin|exact arena|exact oldh|exact oldt|exact oldb|exact len|exact scan|exact fp|exact kept|exact heap|exact so|exact effect|exact mi|exact rt|exact stack
          |exact rel'|exact (di_wf _ inv')|exact old|reflexivity|exact blocks].
Qed.
End Outcome.
