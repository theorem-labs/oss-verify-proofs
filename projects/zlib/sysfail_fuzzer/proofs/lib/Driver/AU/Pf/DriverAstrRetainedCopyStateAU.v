(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedOriginAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA LocalCursorA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AcquireCloseA AcquireMemoryA StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferOriginAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU.
Section Copy.
Context {rc : runConstT}.
Variables (F : actxA) (R : ExecF.footprint) (s : PStateA) (d before : DS) (m m' : mem) (c : vmc).
Variables (p : AsanCtrl.aptr) (A n sp : Z) (LA LBL : list (AsanCtrl.aptr*Z*Z)) (er : word) (HA : Z->option Z).
#[local] Abbreviation fixed := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA).
#[local] Abbreviation head := ((p,A,16+n)::LA).
#[local] Abbreviation q := (A+16).
#[local] Abbreviation target := (fun a:Z => q<=a<q+n).
Lemma keep : 0<n -> actx_siteA F -> ac_lo F+4096<=sp -> sp<=ac_sp F -> MemInvAo fixed HP AI F R d s m c head LBL er -> fixed m before (pws c) LA LBL ->
  d_arena d = (p,16+n)::d_arena before -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
  munch [(q,q+n);(sp-4096,sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  fixed m' before (pws c) LA LBL /\ MemInvAo fixed HP AI F R d s m' c head LBL er /\ presFA AI F (fun _ => False) m m'.
Proof.
  intros positive site clear top inv origin grow dh dt db mu mono mi.
  pose proof inv as (_ & rel & wf & chain & _ & hp & _ & ef & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _ & rt & _).
  pose proof (proj1 origin) as (_ & _ & _ & _ & _ & len & _).
  pose proof (arena_chain_blocks_ofA m _ _ _ chain) as mapping. unfold arena_blocks_ofA in mapping. rewrite grow in mapping. cbn [map fst] in mapping. injection mapping as rest.
  assert (origin' : fixed m' before (pws c) LA LBL).
  { eapply (DriverAstrRetainedOriginAU.keep F R s m m' p A n LA LBL HA before _ positive site hp rest origin);[|exact mono].
    intros a out;apply mu. cbn [DriverAstrRetainedOriginAU.writes outside] in out |- *;intuition lia. }
  assert (rep : fixed m' d (pws c) head LBL).
  { eapply (DriverAstrStreamLawsAU.fixed_arena HA);eassumption. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.payload_geometry F R s m p A LA LBL n positive hp) as (_ & _ & _ & _ & img & below & _).
  assert (member : In (to_ablock (p,A,16+n)) (LBa F head LBL)) by (apply In_LBa_l;apply in_or_app;right;now left).
  assert (lib : In (p,A,16+n) (lib_arenaA head)).
  { unfold lib_arenaA. cbn [length]. replace (S (length LA)-3)%nat with (S (length LA-3)) by lia. now left. }
  assert (charged : forall x, target x -> exists b, In b (lib_arenaA head) /\ ab3_addr b+16<=x<ab3_addr b+ab3_size b).
  { intros x writes. exists (p,A,16+n);split;[exact lib|change (A+16<=x<A+(16+n));lia]. }
  pose proof site as (_ & lo & depth & height & ceiling & _). unfold ARM_STACK_A in depth.
  assert (hp' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F head LBL) m').
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame;[exact hp|exact mu|exact mono|]. constructor.
    - right;left;exists (to_ablock (p,A,16+n));split;[exact member|cbn;lia].
    - constructor;[left;left;cbn;lia|constructor]. }
  assert (clean : forall x, 0<=x<2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) (LBa F head LBL) sp x -> ~target x -> m' (Mem.wa x)=m (Mem.wa x) /\ (wview psegsAUS m (Mem.wa x)<>None -> wview psegsAUS m' (Mem.wa x)<>None)).
  { intros x bound client apart.
    assert (off : ~(ac_lo F<=x<sp)).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_client_off_stack AI);[lia| |exact client].
      intros b here;exact (proj2 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ hp here))). }
    split;[apply mu;rewrite Mem.wa_unsigned by lia;cbn [outside];intuition lia|apply mono]. }

  split;[exact origin'|]. split.
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireCloseA.close fixed fixed F R R d d s s m m' c head LBL [] er sp target);
      first [exact site|exact inv|exact hp'|exact mi|exact rel|exact wf|exact rep|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|reflexivity|lia|idtac].
    + intros x bound client apart;now apply clean.
    + intros x xin;left;exact (charged x xin).
    + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wKitA.aef_cells_munchA _ _ _ _ ef mu mono). intros x k rngs.
      assert (b: PAEF_BLOCK+24<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi) by (vm_compute;discriminate).
      assert (e: PAEF_EXT+4096<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi) by (vm_compute;discriminate).
      cbn [disjoint_from]. pose proof (@ATOP_lo rc). repeat split;lia.
    + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ m _ _ _ _ m' hp hp' rt).
    + apply (proj1 (stk_split psegsAUS m' (ac_lo F) sp (ac_sp F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA _ _ _ _ stack ltac:(pose proof (@ATOP_lo rc);lia) mono) ltac:(lia))).
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireMemoryA.presSA_call_heap AI F R s head LBL target sp m m' R s head LBL hp site hp');[lia| |].
    + intros x xin;right;destruct (charged x xin) as (b & member' & inside);exists b;split;[exact member'|lia].
    + intros x bound client out. apply clean;[exact bound|exact client|tauto].
Qed.
End Copy.
