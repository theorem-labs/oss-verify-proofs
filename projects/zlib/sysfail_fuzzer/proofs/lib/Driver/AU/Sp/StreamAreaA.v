(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShzHeapA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU KillKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA LocalCursorA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Size.
Context {rc : runConstT}.
Variables (F : actxA) (R : ExecF.footprint) (s : PStateA) (m : mem) (p : AsanCtrl.aptr) (A : Z) (LA LBL : list (AsanCtrl.aptr*Z*Z)).
#[local] Abbreviation ptr := (A+16).
Lemma payload_geometry n : 0<n -> AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F ((p,A,(16+n))::LA) LBL) m ->
  ((AddrAUS.img_hi <= ptr /\ ptr+n <= 2147446784) \/ (17594333495296 <= ptr /\ ptr+n <= ATOP)) /\
  0 < ptr < 2^64 /\ ptr mod 8 = 0 /\ amem_rng ptr n /\ AddrAUS.img_hi <= ptr /\ ptr+n <= ATOP /\
  ExecF.rng R ptr n /\ ExecF.rng R (shadow_of ptr) (Z.of_nat (nshz ptr n)) /\ shz psegsAUS m ptr n.
Proof.
  intros positive heap. assert (member : In (ABase.mkABlock (ABase.ABHeap p) A (16+n)) (LBa F ((p,A,(16+n))::LA) LBL)).
  { apply In_LBa_l with (b:=(p,A,(16+n))). apply in_or_app;right;now left. }
  pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ p A (16+n) heap member) as (_ & (bounds & _ & limit & align) & data & shadows & ash & _).
  pose proof (@ATOP_hi rc) as ah. pose proof (@ATOP_lo rc) as al. unfold ABase.ablk,ABase.KLS,ABase.AIMG_HI in bounds.
  assert (ranges : (AddrAUS.img_hi <= ptr /\ ptr+n <= 2147446784) \/ (17594333495296 <= ptr /\ ptr+n <= ATOP)) by lia.
  split;[exact ranges|]. split;[lia|]. split;[Z.div_mod_to_equations;lia|]. split;[unfold amem_rng,HIGHMEM_LO,SHB;lia|].
  split;[lia|]. split;[lia|]. split;[eapply ExecF.rng_sub';[exact data|lia]|]. split.
  - eapply ExecF.rng_sub';[exact shadows|]. rewrite KillKitSA.shad_shadow_of,!shadow_of_div. rewrite nshz_val by lia. unfold AsanEmbed.shlen; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8. Z.div_mod_to_equations;lia.
  - eapply ShzHeapA.shz_of_ablock_any;[exact ash|lia|lia|Z.div_mod_to_equations;lia|lia|lia|lia].
Qed.
Lemma geometry : AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F ((p,A,128)::LA) LBL) m ->
  ((AddrAUS.img_hi <= ptr /\ ptr+112 <= 2147446784) \/ (17594333495296 <= ptr /\ ptr+112 <= ATOP)) /\
  0 < ptr < 2^64 /\ ptr mod 8 = 0 /\ amem_rng ptr 112 /\ AddrAUS.img_hi <= ptr /\ ptr+112 <= ATOP /\
  ExecF.rng R ptr 112 /\ ExecF.rng R (shadow_of ptr) 14 /\ shz0 psegsAUS m ptr 112.
Proof.
  intros heap. destruct (payload_geometry 112 ltac:(lia) heap) as (ranges & ptr_ok & align & area & lim & bound & data & shadow & v & last & read).
  assert (bytes : nshz ptr 112 = 14%nat) by (apply Nat2Z.inj;rewrite nshz_val by lia;Z.div_mod_to_equations;lia).
  unfold shz_last_ok in last. replace ((ptr+112-1) mod 8) with 7 in last by (Z.div_mod_to_equations;lia). assert (v=0) by lia. subst v.
  rewrite bytes in shadow. repeat first [split;[assumption|] | idtac;fail].
  unfold shz0,shz_bytes in *. now rewrite bytes in *.
Qed.
End Size.
