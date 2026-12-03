(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import OwnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapSitesSA RunDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Import StartRanges StartLedger.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require StartModel.
Import ListNotations.
Local Open Scope Z_scope.

Definition project (e : lentry) : list (ledger_base * Z) :=
  match e with
  | LMap (ZLit a) n _ => [(Literal a,n)]
  | LMap (ZMul (ZLit a) (ZV k)) n _ => if a =? 4096 then [(Page k,n)] else []
  | _ => []
  end.
Definition rows := Eval vm_compute in flat_map project asan_ledger.
Definition last := Eval vm_compute in
  (match asan_ledger with LMap (ZMul _ (ZV k)) _ _ :: _ => k | _ => 0%nat end).
Definition ranges V := resv V ABase.AIMG_LO ABase.AIMG_HI last.
Definition variables := Eval vm_compute in pvranges asan_pure_facts.

Lemma mapped V maps : ledger_den V asan_ledger maps -> incl (map (resolve V) rows) maps.
Proof.
  apply (row_projection project (resolve V) (ledger_den V)).
  head_projection project ledger_den zv.
Qed.

Lemma owned {rc : runConstT} en inp mo V :
  (forall n, 0 <= V n < two64) -> Forall (pfact_ok V) asan_pure_facts ->
  MainEntry.amodel V (en_sp en) (in_fs inp) (in_cwd inp) (in_channel_reader inp) mo ->
  ATOP = bv_unsigned (en_sp en) - stack_max_size -> valid_input_either inp ->
  OWN_A (ranges V) PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A []
    (StartModel.start_state (space_beg V) (ptr_array V)) (StartModel.demat mo).
Proof.
  intros HV PF AM AT VI.
  assert (VR : forall k, fst (vr_lookup variables k) <= V k <= snd (vr_lookup variables k)).
  { intro k. apply vr_lookup_sound. exact (pvranges_sound V _ HV PF). }
  assert (AD : 0 < space_beg V /\ space_beg V + 33 * AsanCtrl.K_REGION < AsanCtrl.TWO64 - 4096 /\
    0 < ptr_array V /\ ptr_array V + AsanCtrl.K_PTRARR_RESERVE < AsanCtrl.TWO64 - 4096 /\
    ptr_array V mod AsanCtrl.PG = 0) by (address_bounds (vr_lookup variables) VR).
  destruct AD as (S1 & S2 & P1 & P2 & P3).
  apply StartModel.initial_owner; try assumption.
  - destruct (MainEntry.am_reserved _ _ _ _ AM) as (rx & E & _).
    eapply (allocator_maps V _ _ last mo rows _ (en_sp en)).
    + exact AT.
    + destruct (MainEntry.am_usp _ _ _ _ AM) as (L & _).
      eapply Z.le_trans; [|exact L]. vm_compute; discriminate.
    + exact (MainEntry.am_top _ _ _ _ AM).
    + rewrite E. apply incl_appl, incl_refl.
    + apply mapped. exact (MainEntry.am_maps _ _ _ _ AM).
    + vm_compute; reflexivity.
    + vm_compute; reflexivity.
    + vm_compute; reflexivity.
    + vm_compute; reflexivity.
    + eapply variable_bounds; [exact VR|vm_compute; reflexivity].
    + exact (MainEntry.am_sep _ _ _ _ AM).
    + eapply Forall_impl; [|exact (MainEntry.am_bounds _ _ _ _ AM)]. intros iv [H _]. exact H.
  - apply (StartModel.stripped_minv _ inp VI (MainEntry.am_fds _ _ _ _ AM) (MainEntry.am_fs _ _ _ _ AM)
      (MainEntry.am_cwd _ _ _ _ AM) (MainEntry.am_chan _ _ _ _ AM)).
  - exact (MainEntry.am_halted _ _ _ _ AM).
Qed.
