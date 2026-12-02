(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PendingPrefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ZtRepA ZtRepLawsA kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS A_hinsPfA PendingLawsA PendingVictimA KillKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import PendingFrameA PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU ArmStmtSAUx.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation blk := (AsanCtrl.aptr * Z * Z)%type.

Section Eviction.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.

  Lemma preserve hp F RNG RNG' s s' m m' c i victim (d dk : DS) LA LBL HA
      (o : zobj) pv n nb NL :
    MemInvKcA (LibRepFullA.librepFullAH HA) hp AI (pushlbA F NL) RNG i victim d s m c LA LBL ->
    MemInvAc (LibRepFullA.librepFullAH HA) hp AI (pushlbA F NL) RNG' dk s' m' c ->
    kill_frame_gz (hclr i d) dk ->
    presFA AI (pushlbA F NL) (fun _ => False) m m' -> presArA LA victim m m' ->
    (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb (pushlbA F NL) ++ LA) a -> wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None) ->
    PendingVictimA.location LA LBL victim -> h_p (nthN i (d_h d) h_empty) <> None ->
    lbl_relA nb NL -> lib_payload (Some o) = true -> Permutation (map fst nb) (obj_blksA (Some o)) ->
    (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
    in_lib_arenaA LA pv 112 -> 0 < pv < 2^64 ->
    srep_ofA m (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv o ->
    (forall a, fp_strmA pv a -> ZtRepA.tfpA (d_t d) LA HA a -> False) ->
    (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j (set_nthN i (pws c) victim) 0 <> pv) ->
    zt_slot_okA (d_t d) (A_hsiteS.hput_eA (kind_ofA (Some o)) o n) ->
    MemInvAc (librepPendA o pv n nb) hp AI F RNG' (PendingPrefix.addnb nb dk) s' m' c.
  Proof.
    intros (_ & _ & _ & _ & chain & _ & heap & lr & _) (la & lb & er & V & rel & wf & chain' & scratch & heap' & lr' & rest)
        frame keep arena writable loc occupied G payload perm fresh inside pos rep apart words slot.
    pose proof (kg_eq _ _ frame) as E. pose proof (f_equal d_arena E) as EA.
    change (d_arena dk = d_arena d) in EA. rewrite EA in chain'.
    pose proof (PendingVictimA.geometry AI (pushlbA F NL) RNG (psa_m s) m LA LBL victim heap loc) as [heads streams].
    assert (keep_chain : arena_chain psegsAUS m' (mv_arena c) (d_arena d) LA).
    { eapply A_hinsPfA.arena_chain_hdr_keepHA; [|exact chain].
      intros b a Hb sz addr. apply arena; [exists b; split; [exact Hb|lia]|exact (heads b a Hb sz addr)]. }
    assert (la = LA) by (eapply A_hinsPfA.arena_chain_uniqHA; [exact chain'|exact keep_chain]). subst la.
    pose proof lr as (_ & _ & _ & _ & _ & _ & hl & pl & _).
    rewrite nthN_nth in occupied. assert (idx : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16); [assumption|]. rewrite nth_overflow in occupied by lia. contradiction. }
    assert (diff : pv <> victim).
    { pose proof (words _ idx occupied) as ne. rewrite set_nthN_set_nth, nth_set_nth_same in ne; [congruence|].
      rewrite set_nthN_set_nth, length_set_nth in pl. lia. }
    assert (rep' : srep_ofA m' (bmapA (nb ++ d_blocks dk) (NL ++ lb)) HA pv o).
    { eapply srep_of_remapA; [exact G|exact perm|]. eapply srep_of_frameP; [exact rep|].
      eapply (pend_keep_killA AI (pushlbA F NL) RNG RNG' (psa_m s) (psa_m s') LA LBL lb m m' nb NL (d_blocks d) pv victim o heap heap');
        [intros b Hb; apply in_or_app; now right |exact keep|exact arena|exact writable|exact G|exact perm|exact inside|exact (streams _ inside diff)]. }
    assert (P : librepPendA o pv n nb m' (PendingPrefix.addnb nb dk) (pws c) LA (NL ++ lb)).
    { exists NL,lb,(d_blocks dk),HA. split; [reflexivity|]. split; [exact G|]. split; [reflexivity|].
      split; [replace (sd_blocks (PendingPrefix.addnb nb dk) (d_blocks dk)) with dk by (destruct dk; reflexivity); exact lr'|].
      split; [exact payload|]. split; [exact perm|]. split; [intros b x Hb Hx; exact (fresh b x Hb (kg_sub _ _ frame x Hx))|].
      split; [exact inside|]. split; [exact pos|]. split; [exact rep'|].
      pose proof (f_equal d_t E) as ET.
      change (d_t dk = zt_set_errno (zt_set_sys (d_t d) (zt_sys (d_t dk))) (zt_errno (d_t dk))) in ET.
      split.
      - intros a Ha Ht. apply (apart a Ha). eapply (ZtRepLawsA.tfpA_t (d_t d) (d_t dk)); [rewrite ET; reflexivity..|exact Ht].
      - split.
        + pose proof (f_equal d_h E) as EH. change (d_h dk = set_nthN i (d_h d) h_empty) in EH.
          intros j Hj H. change (h_p (nth j (d_h dk) h_empty) <> None) in H. rewrite EH, set_nthN_set_nth in H.
          destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE]; [exfalso; apply H, PendingLawsA.cleared_slot|].
          rewrite nth_set_nth_other in H by exact NE. specialize (words _ Hj H). rewrite set_nthN_set_nth, nth_set_nth_other in words by exact NE. exact words.
        + change (zt_slot_okA (d_t dk) (A_hsiteS.hput_eA (kind_ofA (Some o)) o n)). rewrite ET. destruct o; exact slot. }
    exists LA,(NL ++ lb), er. split; [exact V|]. split; [now apply KillKitSA.vm_rel_sd_blocksA|].
    split; [now apply KillKitSA.vm_wf_sd_blocksA|]. split; [rewrite <- EA in chain'; exact chain'|]. split; [exact scratch|].
    split; [eapply (AMalloc_iface.AI_perm AI); [apply Permutation_sym, lba_pushlb_permA|exact heap']|].
    split; [exact P|exact rest].
  Qed.
End Eviction.
