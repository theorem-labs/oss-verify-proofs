(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA SASpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zsiteSA A_zallocA ZGrantKitSA NewGlobalKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmFrameKitSA LocalCursorA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AcquireCloseA AcquireMemoryA StreamOriginA StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdHeapKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.

Section Hooks.
Context {rc : runConstT}.
Variables (F : actxA) (R : ExecF.footprint) (s : PStateA) (d before : DS) (m m' : mem) (c : vmc).
Variables (p : AsanCtrl.aptr) (A : Z) (LA LBL : list (AsanCtrl.aptr*Z*Z)) (er : word) (HA : Z->option Z).
#[local] Abbreviation fixed := (LibRepFullA.librepFullAH HA).
#[local] Abbreviation head := ((p,A,128)::LA).
#[local] Abbreviation q := (A+16).
#[local] Abbreviation target := (fun a:Z => q+64<=a<q+88).
Lemma keep : actx_siteA F -> MemInvAo fixed HP AI F R d s m c head LBL er -> fixed m before (pws c) LA LBL ->
  d_arena d = (p,128)::d_arena before -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
  munch [(q+64,q+88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
  fixed m' before (pws c) LA LBL /\ MemInvAo fixed HP AI F R d s m' c head LBL er /\ presFA AI F (fun _ => False) m m'.
Proof.
  intros site inv origin grow dh dt db mu mono mi.
  pose proof inv as (_ & rel & wf & chain & _ & hp & _ & ef & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _ & rt & _).
  pose proof origin as (_ & _ & _ & _ & _ & len & _).
  pose proof (arena_chain_blocks_ofA m _ _ _ chain) as mapping. unfold arena_blocks_ofA in mapping. rewrite grow in mapping. cbn [map fst] in mapping. injection mapping as rest.
  assert (origin' : fixed m' before (pws c) LA LBL).
  { eapply (StreamOriginA.keep F R s m m' p A LA LBL HA before _ site hp rest origin);[|exact mono].
    intros a out;apply mu. cbn [StreamOriginA.writes outside] in out |- *;tauto. }
  assert (rep : fixed m' d (pws c) head LBL).
  { eapply (LibRepA.ll_arenaA _ _ (LibRepFullA.lib_lawsAH_full HA));eassumption. }
  pose proof (StreamAreaA.geometry F R s m p A LA LBL hp) as (_ & _ & _ & _ & img & below & _).
  assert (member : In (to_ablock (p,A,128)) (LBa F head LBL)) by (apply In_LBa_l;apply in_or_app;right;now left).
  assert (lib : In (p,A,128) (lib_arenaA head)).
  { unfold lib_arenaA. cbn [length]. replace (S (length LA)-3)%nat with (S (length LA-3)) by lia. now left. }
  assert (charged : forall x, target x -> exists b, In b (lib_arenaA head) /\ ab3_addr b+16<=x<ab3_addr b+ab3_size b).
  { intros x writes. exists (p,A,128);split;[exact lib|change (A+16<=x<A+128);lia]. }
  assert (hp' : AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F head LBL) m').
  { eapply AMalloc_iface.AI_frame;[exact hp|exact mu|exact mono|]. constructor;[|constructor].
    right;left;exists (to_ablock (p,A,128));split;[exact member|cbn;lia]. }
  assert (clean : forall x, 0<=x<2^64 -> ~target x -> m' (Mem.wa x)=m (Mem.wa x) /\ (wview psegsAS m (Mem.wa x)<>None -> wview psegsAS m' (Mem.wa x)<>None)).
  { intros x bound apart. split;[apply mu;rewrite Mem.wa_unsigned by lia;now split|apply mono]. }
  pose proof site as (_ & lo & depth & _). unfold ARM_STACK_A in depth.
  split;[exact origin'|]. split.
  - eapply (AcquireCloseA.close fixed fixed F R R d d s s m m' c head LBL [] er (ac_sp F) target);
      first [exact site|exact inv|exact hp'|exact mi|exact rel|exact wf|exact rep|apply AFpZone.fpk_refl|reflexivity|lia|idtac].
    + intros x bound _ apart;now apply clean.
    + intros x xin;left;exact (charged x xin).
    + eapply (ZdHeapKitA.aef_cells_munchI _ _ _ _ ef mu mono). intros x n rngs.
      assert (b: PAEF_BLOCK+24<=AddrAS.img_hi) by (vm_compute;discriminate).
      assert (e: PAEF_EXT+4096<=AddrAS.img_hi) by (vm_compute;discriminate).
      cbn [disjoint_from];split;[lia|exact I].
    + exact (RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ m _ _ _ _ m' hp hp' rt).
    + eapply A_dkitF.stk_wmonoA;[exact stack|lia|exact mono].
  - eapply (AcquireMemoryA.presSA_call_heap AI F R s head LBL target (ac_sp F) m m' R s head LBL hp site hp');[lia| |].
    + intros x xin;right;destruct (charged x xin) as (b & member' & inside);exists b;split;[exact member'|lia].
    + intros x bound _ out. apply clean;[exact bound|tauto].
Qed.
End Hooks.
