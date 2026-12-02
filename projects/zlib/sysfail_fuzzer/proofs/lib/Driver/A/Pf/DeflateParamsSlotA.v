(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflateParamsScopeA
  DeflateParamsFrameA CoreCallsA SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA ArmReadKitSA ArmHsetSA
  LibLawsSlotA LibLawsSlotSetA WantSlotA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require minvc_reframe_hSA_proof deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef ZArmsDef2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflateParamsBodyA.
Module HS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmHsetSA.
Module MemA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Section Handle.
Context {rc : runConstT}.
Variable resv : list (Z*Z).
Theorem set_used : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv : Z),
    (Q.ctx04 resv) F FB sv -> DeflateParamsScopeA.frame F FB RNG d s m c sv hw p q -> Q.src04 d c slot hnv z ds pv hw ->
    0 <= ac_s1 F /\ ac_s1 F + 224 <= 2 ^ 47 /\ mem_inv psegsAS m
    /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 (wz hnv)] /\ rng RNG (ac_s1 F + 112) 8
    /\ 0 <= Z.lor hnv 256 < 2 ^ 64
    /\ VAT psegsAS m (V_A F) c /\ vmc_wf c /\ V_A F mod 8 = 0 /\ amem_rng (V_A F) VSIZE /\ shz0 psegsAS m (V_A F) VSIZE
    /\ rng RNG (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
    /\ hset_findA (mv_h c) 0 16 pv = Some (Z.of_N slot)
    /\ (exists n0 : Z, nth_error (mv_h c) (Z.to_nat (Z.of_N slot)) = Some (3, pv, n0))
    /\ Q.held04 (Q.hsd04 slot z ds (Z.lor hnv 256) d) slot z ds (Z.lor hnv 256)
    /\ nthN slot (pws (Q.hsc04 slot pv (Z.lor hnv 256) c)) 0 = pv
    /\ (forall (d0 : DS) (k : Z), Q.room04 d0 k d -> Q.room04 d0 k (Q.hsd04 slot z ds (Z.lor hnv 256) d))
    /\ (dblk d -> dblk (Q.hsd04 slot z ds (Z.lor hnv 256) d))
    /\ forall m1 : mem,
         munch [(V_A F + 24 * Z.of_N slot + 208, V_A F + 24 * Z.of_N slot + 216)] m m1 -> wmono psegsAS m m1 ->
         mem_inv psegsAS m1 ->
         VAT psegsAS m1 (V_A F) (Q.hsc04 slot pv (Z.lor hnv 256) c) ->
         DeflateParamsScopeA.frame F FB RNG (Q.hsd04 slot z ds (Z.lor hnv 256) d) s m1 (Q.hsc04 slot pv (Z.lor hnv 256) c) sv hw p q
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1
         /\ (forall so : Z, rw_cells psegsAS m SA4_SCOUT [C8 (wz so)] -> rw_cells psegsAS m1 SA4_SCOUT [C8 (wz so)]).

Proof.
  intros F FB R d s m c sv hw p q slot n z ds pv ctx framed (pos & -> & small & nr & at_slot & <-).
  pose proof ctx as (ok & top & fake & length & reserve).
  pose proof framed as (fp & inv & ((lo & mid & df) & hncell) & _).
  pose proof (ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & _).
  pose proof (HS.hset_openSA LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
    ltac:(apply LibLawsSlotA.LR_WORDS_APART_lawA_ok) (arm_ctxA F FB) R d s m c slot z ds n site fp inv small at_slot)
    as (vat & machine_wf & vm_shadow & mi & vpos & vu & align & vm_addr & vr & vs & _ & _ & scan & physical).
  destruct (WantSlotA.cell F FB R d s m c lo mid sv ok top fp inv df) as (_ & _ & _ & _ & slab & _).
  pose proof ok as (_ & lower & depth & high & ceiling & _).
  pose proof (@ATOP_lo rc) as atop.
  assert (sp0 : 0 <= ac_s1 F) by (unfold SA_DS_FRAME, ARM_STACK_A in *; lia).
  split; [exact sp0 |]. split; [unfold SA_DS_FRAME in top; lia |].
  split; [exact mi |]. split; [exact hncell |]. split; [exact slab |].
  pose proof (ZArmsDef2S.lor_DEF_USED_u64 n nr) as used.
  split; [exact used |]. split; [exact vat |]. split; [exact machine_wf |]. split; [exact align |].
  split; [exact vm_addr |]. split; [exact vm_shadow |]. split; [exact vr |]. split; [exact vs |].
  split; [exact scan |]. split; [exists n; exact physical |].
  destruct (proj1 (MemA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (la & lb & err & _ & _ & wf & _).
  assert (idx : (N.to_nat slot < List.length (d_h d))%nat)
    by (rewrite (vw_h_len _ wf); lia).
  assert (now_slot : Q.held04 (Q.hsd04 slot z ds (Z.lor n 256) d) slot z ds (Z.lor n 256)).
  { split; [exact small |]. apply HS.nthN_setHS_same. exact idx. }
  split; [exact now_slot |]. split.
  { change (nthN slot (pws (HS.hsc_HS slot (nthN slot (pws c) 0) (Z.lor n 256) c)) 0 = nthN slot (pws c) 0).
    rewrite (HS.pws_hscHS c slot 3 _ n (Z.lor n 256) physical). reflexivity. }
  split.
  - intros d0 k (room & gzip & earlier & di). split; [exact room|]. split; [exact gzip|]. split.
    + apply SA_A05_proof_3.tune_mf_slot05. exact earlier.
    + apply deflateReset_siteSA_proof.dinv_set_hDR; [exact di | | | |].
      * cbn [Q.hsd04 sd_h d_h]. rewrite KitFacts.set_nthN_set_nth, KitFacts.length_set_nth. exact (vw_h_len _ wf).
      * cbn [Q.hsd04 sd_h d_h]. rewrite KitFacts.set_nthN_set_nth. apply HS.Forall_set_nthHS.
        -- apply (vw_h _ wf).
        -- split; [change (0 <= 3 <= 64); lia |exact used].
      * rewrite KitFacts.set_nthN_set_nth. apply HS.Forall_set_nthHS; [exact (di_h0 _ di)|cbn; discriminate].
      * rewrite KitFacts.set_nthN_set_nth. apply HS.Forall_set_nthHS; [exact (di_bytes _ di)|intros bs [e|e];discriminate].
  - split.
    + intros block i z' ds' hit. destruct (N.eq_dec i slot) as [->|other].
      * rewrite (proj2 now_slot) in hit. inversion hit; subst. apply (block slot z' ds').
        rewrite at_slot. reflexivity.
      * cbn [Q.hsd04 sd_h d_h] in hit. rewrite HS.nthN_setHS_other in hit by exact other.
        exact (block i z' ds' hit).
    + intros m1 mu mono mi1 vat1.
      destruct (HS.hset_set_closeSA LR HP AI
        ltac:(apply LibLawsSlotSetA.LR_DEF_HN_SET_lawA_ok; exact LibRepFullA.rep_lawsA_full)
        ltac:(apply minvc_reframe_hSA_proof.minvc_reframe_hSA_ok; CoreCallsA.operation_frame)
        (arm_ctxA F FB) R d s m c slot z ds n m1 site inv small at_slot used mu mono mi1 vat1) as [next kept].
      assert (same : forall a, ac_s1 F <= a < 2^64 -> m1 (Mem.wa a) = m (Mem.wa a)).
      { intros a ha. apply mu. cbn [outside fst snd]. unfold Mem.wa. rewrite unsigned_lit by lia.
        pose proof (ArmReadKitSA.v_belowA (arm_ctxA F FB) site) as bound.
        change (V_A F + SA_V_SIZE <= ac_lo F) in bound.
        unfold SA_V_SIZE, SA_DS_FRAME, ARM_STACK_A in *. split; [lia |exact I]. }
      split; [eapply (DeflateParamsFrameA.vm_after resv); eassumption |].
      split; [apply HS.presFA_winArmHS; exact kept |].
      intros ptr cell. eapply rw_cells_transport; [exact cell|exact mu|exact mono|].
      pose proof ok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & image & _).
      assert (endptr : SA4_SCOUT + 8 <= AddrAS.img_hi) by (vm_compute; easy).
      cbn [disjoint_from cells_size csize]. repeat split; try exact I; lia.
Qed.
End Handle.
