(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtVmEnd (unit-d,           ; LimMono route (a),           s1: unit-d's half). NEW.
    Every syscall keeps "every vm_maps entry ends at or below 2^64" ([vm_end_ok]),       's LM/LimInv [Inv]
    (maps_in_space at vm_maps): [syscall_spec_preserves_end] IS LimInv's Section hypothesis SI.
    The proof is lps's own vm_wf proof (Checks/VmMapsDisjoint: one *_preserves lemma per vm_maps-writing checker
    arm, lps's *_frame lemmas for every other arm, then the dispatcher and the relational spec), with the invariant
    swapped: the four helper lemmas below take EXACTLY the premise shapes of the vm_wf helpers they replace
    (maps_wf_cons_free / maps_wf_subtract / maps_wf_filter / maps_wf_cons_sub; the premises the end bound does not
    read are kept, unused, so lps's proof scripts run unchanged), and the one bullet that proved a nonzero size at
    a fresh grant now proves the end bound, from the same ceiling conjunct and alloc_top_lt.
    Sections 3-4 are generated from lps r30q2-rw's text by                           (renames only). *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase Fs State Monad Specs Run MemImageType StackLayout.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import Placement ExecutableSpecs VmMapsDisjoint.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.WalkLia.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(** * 1. The invariant *)

Definition maps_end_ok (maps : list (word * word)) : Prop :=
  forall a sz, In (a, sz) maps -> (bv_unsigned a + bv_unsigned sz <= two_pow_64)%Z.

Definition vm_end_ok (h : VmMaps) : Prop := maps_end_ok (vm_maps h).

(* ------------------------------------------------------------------------- *)
(** * 2. The helpers, at the vm_wf helpers' premise shapes *)

Lemma end_app : forall l1 l2, maps_end_ok l1 -> maps_end_ok l2 -> maps_end_ok (l1 ++ l2).
Proof.
  intros l1 l2 H1 H2 a sz Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (H1 a sz Hin)| exact (H2 a sz Hin)].
Qed.

(** maps_wf_cons_free's shape; the size and region_free premises are not read, the bound is *)
Lemma end_cons_free : forall maps a n,
  maps_end_ok maps -> (bv_unsigned a + bv_unsigned n <= 2 ^ 64)%Z ->
  region_free maps a n = true ->
  maps_end_ok ((a, n) :: maps).
Proof.
  intros maps a n H Hn _ b s [E|Hin].
  - injection E as <- <-. unfold two_pow_64. exact Hn.
  - exact (H b s Hin).
Qed.

Lemma end_filter : forall f maps, maps_end_ok maps -> maps_end_ok (List.filter f maps).
Proof. intros f maps H a sz Hin. apply filter_In in Hin as [Hin _]. exact (H a sz Hin). Qed.

Lemma end_iv_subtract : forall a sz lo hi, (0 <= lo)%Z -> (hi < 2 ^ 64)%Z ->
  (bv_unsigned a + bv_unsigned sz <= two_pow_64)%Z -> maps_end_ok (iv_subtract a sz lo hi).
Proof.
  intros a sz lo hi Hlo Hhi Hend. unfold iv_subtract. cbv zeta.
  pose proof (word_range a) as Ha. pose proof (word_range sz) as Hs. unfold two_pow_64 in *.
  apply end_app.
  - destruct (bv_unsigned a <? lo)%Z eqn:E; [| intros b s []].
    apply Z.ltb_lt in E. intros b s [Hb|[]]. injection Hb as <- <-. unfold two_pow_64.
    rewrite u64 by lia. lia.
  - destruct (hi <? bv_unsigned a + bv_unsigned sz)%Z eqn:E; [| intros b s []].
    apply Z.ltb_lt in E. intros b s [Hb|[]]. injection Hb as <- <-. unfold two_pow_64.
    rewrite !u64 by lia. lia.
Qed.

(** maps_wf_subtract's shape; lo <= hi is not read *)
Lemma end_subtract : forall maps lo hi,
  (0 <= lo)%Z -> (lo <= hi)%Z -> (hi < 2 ^ 64)%Z ->
  maps_end_ok maps -> maps_end_ok (maps_subtract maps lo hi).
Proof.
  induction maps as [|[a sz] r IH]; intros lo hi Hlo Hle Hhi H; cbn [maps_subtract].
  - intros b s [].
  - apply end_app.
    + apply end_iv_subtract; [exact Hlo| exact Hhi| apply H; left; reflexivity].
    + intros b s Hin. assert (Hr : maps_end_ok r) by (intros b' s' Hin'; apply H; right; exact Hin').
      revert b s Hin. apply (IH lo hi Hlo Hle Hhi Hr).
Qed.

(** maps_wf_cons_sub's shape; the size premise is not read *)
Lemma end_cons_sub : forall maps a n0 n,
  maps_end_ok maps -> bv_unsigned n <> 0%Z ->
  In (a, n0) maps -> (bv_unsigned n <= bv_unsigned n0)%Z ->
  maps_end_ok ((a, n) :: map_remove maps a).
Proof.
  intros maps a n0 n H _ Hin Hle b s [E|Hin'].
  - injection E as <- <-. pose proof (H a n0 Hin). lia.
  - unfold map_remove in Hin'. apply filter_In in Hin' as [Hin' _]. exact (H b s Hin').
Qed.

(**         (lps #2049): end_subtract without its unread lo <= hi premise (the #2049 brk shrink cuts
    [page_round_up r, min (page_round_up b) (2^64 - 1)), whose lo may pass its hi) *)
Lemma end_subtract' : forall maps lo hi,
  (0 <= lo)%Z -> (hi < 2 ^ 64)%Z ->
  maps_end_ok maps -> maps_end_ok (maps_subtract maps lo hi).
Proof.
  induction maps as [|[a sz] r IH]; intros lo hi Hlo Hhi H; cbn [maps_subtract].
  - intros b s [].
  - apply end_app.
    + apply end_iv_subtract; [exact Hlo| exact Hhi| apply H; left; reflexivity].
    + intros b s Hin. assert (Hr : maps_end_ok r) by (intros b' s' Hin'; apply H; right; exact Hin').
      revert b s Hin. apply (IH lo hi Hlo Hhi Hr).
Qed.

(** brk_model_next_wf's shape *)
Lemma end_brk_model_next : forall m req r,
  brk_r_ok m req r = true -> vm_end_ok (m_vmmaps m) ->
  vm_end_ok (brk_model_next (m_vmmaps m) req r).
Proof.
  intros m req r _ HI. set (h := m_vmmaps m) in *.
  unfold vm_end_ok, brk_model_next, brk_maps_next. cbn [vm_maps].
  pose proof (word_range r) as Hr. pose proof (word_range (vm_brk h)) as Hb.
  destruct (Z.ltb 0 (bv_unsigned (vm_brk h)) && Z.ltb (bv_unsigned r) (bv_unsigned (vm_brk h)))%Z eqn:Eshrink.
  - apply andb_true_iff in Eshrink as [_ Hlt]. apply Z.ltb_lt in Hlt.
    unfold brk_unmap_cut. cbv zeta.
    destruct (Z.ltb (page_round_up_Z (bv_unsigned r)) (page_round_up_Z (bv_unsigned (vm_brk h)))); [|exact HI].
    apply end_subtract'; [| unfold two_pow_64; lia | exact HI].
    unfold page_round_up_Z, page_size. apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia.
  - (*         (lps #2049): a grow records the page range [page_round_up b, page_round_up r) *)
    unfold brk_grants. destruct (brk_is_grow req r (vm_brk h)) eqn:Egrow; [| cbn [app]; exact HI].
    unfold brk_page_range.
    destruct (Z.ltb (page_round_up_Z (bv_unsigned (vm_brk h))) (page_round_up_Z (bv_unsigned r))) eqn:Elt;
      [| cbn [app]; exact HI].
    apply Z.ltb_lt in Elt. cbn [app]. intros b s [E|Hin]; [| exact (HI b s Hin)].
    injection E as <- <-.
    set (lo := page_round_up_Z (bv_unsigned (vm_brk h))) in *.
    set (hi := page_round_up_Z (bv_unsigned r)) in *.
    assert (Hlo : (0 <= lo)%Z).
    { unfold lo, page_round_up_Z, page_size. apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia. }
    assert (Hhi : (hi <= 2 ^ 64)%Z).
    { unfold hi, page_round_up_Z, page_size.
      assert (Hq : ((bv_unsigned r + 4096 - 1) / 4096 < 2 ^ 52 + 1)%Z) by (apply Z.div_lt_upper_bound; lia).
      lia. }
    rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64)%Z.
    rewrite (Z.mod_small lo) by lia.
    pose proof (Z.mod_le (hi - lo) (2 ^ 64) ltac:(lia) ltac:(lia)).
    unfold two_pow_64. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(** * 3. The vm_maps-writing checker arms (lps's proofs, renamed) *)

Definition arm_preserves_end (c : CheckedArm) : Prop :=
  forall i eff m m' evs,
    ca_check c i eff m = CheckOk m' evs ->
    vm_end_ok (m_vmmaps m) -> vm_end_ok (m_vmmaps m').

Lemma check_brk_end : forall req eff m m' evs,
  check_brk req eff m = CheckOk m' evs ->
  vm_end_ok (m_vmmaps m) -> vm_end_ok (m_vmmaps m').
Proof.
  intros req [ret ws zs us cs ci] m m' evs H Hwf.
  unfold check_brk in H.
  destruct ws as [|? ?]; [|discriminate].
  destruct cs as [|? ?]; [|discriminate].
  destruct ci as [|? ?]; [|discriminate].
  destruct (brk_r_ok m req ret
            && listNN_eqb zs (brk_zeros req ret (vm_brk (m_vmmaps m)))
            && listNN_eqb us (brk_unmaps ret (vm_brk (m_vmmaps m)))) eqn:E;
    [|discriminate].
  injection H as <- <-.
  apply andb_true_iff in E as [E _]. apply andb_true_iff in E as [E _].
  rewrite vmm_brk_next. now apply end_brk_model_next.
Qed.

Lemma check_munmap_end : forall addr len eff m m' evs,
  check_munmap addr len eff m = CheckOk m' evs ->
  vm_end_ok (m_vmmaps m) -> vm_end_ok (m_vmmaps m').
Proof.
  intros addr len [ret ws zs us cs ci] m m' evs H Hwf.
  unfold check_munmap in H. cbv zeta in H.
  (*         (lps #2049): the model's own check_munmap_preserves (Checks/VmMapsDisjoint) case split, at the end
     bound: a listed errno keeps the model; the cut is maps_subtract below TASK_SIZE *)
  dif H; [apply check_ret_only_model in H; subst m'; exact Hwf|].
  difn H Etask; [apply check_ret_only_model in H; subst m'; exact Hwf|].
  dif H.
  - destruct ws, zs, cs, ci; try discriminate.
    dif H.
    + destruct us; [|discriminate]. injection H as <- <-. exact Hwf.
    + dif H; [|discriminate]. injection H as <- <-.
      pose proof (word_range addr) as Har. pose proof (word_range len) as Hlr.
      apply Z.ltb_ge in Etask. unfold TASK_SIZE in Etask.
      pose proof (page_round_up_Z_ge (bv_unsigned len) ltac:(lia)) as HnZ.
      unfold vm_end_ok. rewrite vmm_mmap_destroyed. cbn [vm_maps].
      apply end_subtract'; try (rewrite u64 by lia); try lia.
      exact Hwf.
  - dif H; [apply check_ret_only_model in H; subst m'; exact Hwf|].
    dif H; [|discriminate].
    destruct ws, zs, cs, ci; try discriminate.
    dif H.
    + destruct us; [|discriminate]. injection H as <- <-. exact Hwf.
    + dif H; [|discriminate]. injection H as <- <-.
      apply Z.ltb_ge in Etask. unfold TASK_SIZE in Etask.
      pose proof (word_range addr) as Har. pose proof (word_range len) as Hlr.
      pose proof (page_round_up_Z_ge (bv_unsigned len) ltac:(lia)) as HnZ.
      unfold vm_end_ok. rewrite vmm_mmap_destroyed. cbn [vm_maps].
      apply end_subtract'; try (rewrite u64 by lia); try lia.
      exact Hwf.
Qed.

Lemma check_mprotect_end : forall addr len prot eff m m' evs,
  check_mprotect addr len prot eff m = CheckOk m' evs ->
  vm_end_ok (m_vmmaps m) -> vm_end_ok (m_vmmaps m').
Proof.
  intros addr len prot [ret ws zs us cs ci] m m' evs H Hwf.
  unfold check_mprotect in H. cbv zeta in H.
  dif H; [apply check_ret_only_model in H; subst m'; exact Hwf|].
  dif H; [apply check_ret_only_model in H; subst m'; exact Hwf|].
  dif H; [apply check_ret_only_model in H; subst m'; exact Hwf|].
  dif H; [apply check_ret_only_model in H; subst m'; exact Hwf|].
  dif H; [discriminate|].
  (* the vdso/vvar gate (lps #2049): a request that meets the pair is unmodeled *)
  dif H; [discriminate|].
  dif H.
  - destruct ws, us, cs, ci; try discriminate.
    dif H.
    + destruct zs; [|discriminate]. injection H as <- <-. exact Hwf.
    + dif H; [|discriminate]. injection H as <- <-.
      unfold vm_end_ok. rewrite vmm_mprotect_next. cbn [vm_maps]. exact Hwf.
  - dif H; [|discriminate].
    destruct ws, zs, us, cs, ci; try discriminate.
    dif H; [|discriminate]. injection H as <- <-. exact Hwf.
Qed.

Lemma check_mmap_end : forall addr len prot flags fd off eff m m' evs,
  check_mmap addr len prot flags fd off eff m = CheckOk m' evs ->
  vm_end_ok (m_vmmaps m) -> vm_end_ok (m_vmmaps m').
Proof.
  (*         (lps #2049): the          model's own check_mmap_preserves case split, at the end bound *)
  intros addr len prot flags fd off [ret ws zs us cs ci] m m' evs H Hwf.
  unfold check_mmap in H. cbv zeta in H.
  pose proof (alloc_top_lt (m_vmmaps m)) as Hac. unfold two_pow_64 in Hac.
  pose proof (word_range len) as Hlenr.
  pose proof (word_range addr) as Haddrr.
  destruct (negb (mmap_off_aligned_b off)) eqn:Eoff.
  { apply check_ret_only_model in H; subst m'; exact Hwf. }
  destruct (negb (mmap_anon_b flags)) eqn:Eanon.
  { destruct (fd_lookup (m_fds m) (fd32 fd)); [discriminate|].
    apply check_ret_only_model in H; subst m'; exact Hwf. }
  destruct (w_is0 len) eqn:Elen.
  { destruct (mmap_plain_anon_b flags); [|discriminate].
    apply check_ret_only_model in H; subst m'; exact Hwf. }
  pose proof (w_is0_false len Elen) as Hlen0.
  assert (HnZ : 0 < page_round_up_Z (bv_unsigned len))
    by (apply page_round_up_pos; lia).
  (* the placed shapes: the grant is exactly what [region_free] accepted *)
  destruct (mmap_modeled_b prot flags off) eqn:Emod.
  { destruct (place_declined_b (m_kernel m) (m_vmmaps m) addr
                (page_round_up_Z (bv_unsigned len))) eqn:Edecl; [discriminate|].
    destruct ws, us, cs, ci; try discriminate.
    destruct (errno_ret_in mmap_errnos ret).
    { destruct zs; [|discriminate]. injection H as <- <-. exact Hwf. }
    (* THREE conjuncts now, left associated: the placement test, the
       budget gate and the [listNN_eqb] on the grant list.  The four
       facts the old guard spelled out — alignment, positivity, the
       ceiling and [region_free] — come from
       [Placement.linux_place_is_admissible], which is what the
       placement test entails. *)
    difn H E; [|discriminate]. injection H as <- <-.
    unfold vm_end_ok. rewrite vmm_mmap_backing, vmm_vmmaps. cbn [vm_maps].
    apply andb_true_iff in E as [E Hzs].
    apply andb_true_iff in E as [Hplace Hbud].
    destruct (linux_place_is_admissible _ _ _ _ _ HnZ
                (page_round_up_Z_aligned (bv_unsigned len)) Hplace)
      as (Halign & Hpos & Hceil & Hfree).
    apply end_cons_free.
    - exact Hwf.
    - rewrite u64 by lia. lia.
    - exact (region_free_app_r _ _ _ _ Hfree). }
  destruct (mmap_noaccess_b prot flags off) eqn:Enoa.
  { destruct (place_declined_b (m_kernel m) (m_vmmaps m) addr
                (page_round_up_Z (bv_unsigned len))) eqn:Edecl; [discriminate|].
    destruct ws, zs, cs, ci; try discriminate.
    destruct (errno_ret_in mmap_errnos ret).
    { destruct us; [|discriminate]. injection H as <- <-. exact Hwf. }
    (* TWO here: the noaccess grant carries no
       [mmap_noreserve_backed_ok] conjunct, because it reserves no
       backing. *)
    difn H E; [|discriminate]. injection H as <- <-.
    unfold vm_end_ok. rewrite vmm_mmap_backing, vmm_vmmaps. cbn [vm_maps].
    apply andb_true_iff in E as [Hplace Hus].
    destruct (linux_place_is_admissible _ _ _ _ _ HnZ
                (page_round_up_Z_aligned (bv_unsigned len)) Hplace)
      as (Halign & Hpos & Hceil & Hfree).
    apply end_cons_free.
    - exact Hwf.
    - rewrite u64 by lia. lia.
    - exact (region_free_app_r _ _ _ _ Hfree). }
  (* the two MAP_FIXED shapes.  Each takes the same four early exits and
     then splits on whether the request names a live mapping (which it
     replaces, leaving [vm_maps] alone or subtracting from it) or free
     address space (which it grants, exactly where [region_free]
     accepted). *)
  destruct (mmap_fixed_noaccess_b prot flags off) eqn:Efix.
  { difn H Enomem; [apply check_mmap_fixed_overflow_model in H; subst m'; exact Hwf|].
    difn H Eceil; [discriminate|].
    difn H Ealign; [apply check_ret_only_model in H; subst m'; exact Hwf|].
    difn H Epos; [discriminate|].
    apply negb_false_iff, Z.leb_le in Eceil.
    difn H Elive.
    - destruct ws, zs, cs, ci; try discriminate.
      destruct (errno_ret_in mmap_errnos ret).
      + destruct us.
        * injection H as <- <-. exact Hwf.
        * difn H Eus; [|discriminate]. injection H as <- <-.
          unfold vm_end_ok. rewrite vmm_mmap_destroyed. cbn [vm_maps].
          apply end_subtract'; try (rewrite u64 by lia); try lia. exact Hwf.
      + difn H Eok; [|discriminate]. injection H as <- <-.
        unfold vm_end_ok. rewrite vmm_mmap_replacement, vmm_vmmaps. cbn [vm_maps].
        exact Hwf.
    - difn H Efree.
      + destruct ws, zs, cs, ci; try discriminate.
        destruct (errno_ret_in mmap_errnos ret).
        * destruct us; [|discriminate]. injection H as <- <-. exact Hwf.
        * difn H Eok; [|discriminate]. injection H as <- <-.
          unfold vm_end_ok. rewrite vmm_mmap_backing, vmm_vmmaps. cbn [vm_maps].
          apply end_cons_free.
          -- exact Hwf.
          -- rewrite u64 by lia. lia.
          -- exact (region_free_app_r _ _ _ _ Efree).
      (* SPANNING: the success conses the request onto the subtraction,
         which [maps_subtract_region_free] says it is disjoint from. *)
      + difn H Espan; [|discriminate].
        destruct ws, zs, cs, ci; try discriminate.
        destruct (errno_ret_in mmap_errnos ret).
        * destruct us.
          -- injection H as <- <-. exact Hwf.
          -- difn H Eus; [|discriminate]. injection H as <- <-.
             unfold vm_end_ok. rewrite vmm_mmap_destroyed. cbn [vm_maps].
             apply end_subtract'; try (rewrite u64 by lia); try lia.
             exact Hwf.
        * difn H Eok; [|discriminate]. injection H as <- <-.
          unfold vm_end_ok. rewrite vmm_mmap_replacement, vmm_vmmaps.
          cbn [vm_maps mmap_fixed_noaccess_span_next].
          apply end_cons_free.
          -- apply end_subtract'; try (rewrite u64 by lia); try lia.
             exact Hwf.
          -- rewrite u64 by lia. lia.
          -- apply maps_subtract_region_free. rewrite u64 by lia. lia. }
  destruct (mmap_fixed_rw_b prot flags off) eqn:Efixrw.
  2: {
    (* the two MAP_FIXED_NOREPLACE shapes: the same four early exits,
       then ONE split on the ledger — a free range is granted exactly
       where [region_free] accepted, an occupied one is refused with
       [vm_maps] untouched. *)
    destruct (mmap_noreplace_noaccess_b prot flags off) eqn:Enrn.
    { difn H Enomem; [apply check_mmap_fixed_overflow_model in H; subst m'; exact Hwf|].
      difn H Eceil; [discriminate|].
      difn H Ealign; [apply check_ret_only_model in H; subst m'; exact Hwf|].
      difn H Epos; [discriminate|].
      apply negb_false_iff, Z.leb_le in Eceil.
      difn H Efree.
      - destruct ws, zs, cs, ci; try discriminate.
        destruct (errno_ret_in mmap_errnos ret).
        + destruct us; [|discriminate]. injection H as <- <-. exact Hwf.
        + difn H Eok; [|discriminate]. injection H as <- <-.
          unfold vm_end_ok. rewrite vmm_mmap_backing, vmm_vmmaps. cbn [vm_maps].
          apply end_cons_free.
          * exact Hwf.
          * rewrite u64 by lia. lia.
          * exact (region_free_app_r _ _ _ _ Efree).
      - destruct ws, zs, us, cs, ci; try discriminate.
        difn H Eerr; [|discriminate]. injection H as <- <-. exact Hwf. }
    destruct (mmap_noreplace_rw_b prot flags off) eqn:Enrr; [|discriminate].
    difn H Enomem; [apply check_mmap_fixed_overflow_model in H; subst m'; exact Hwf|].
    difn H Eceil; [discriminate|].
    difn H Ealign; [apply check_ret_only_model in H; subst m'; exact Hwf|].
    difn H Epos; [discriminate|].
    apply negb_false_iff, Z.leb_le in Eceil.
    difn H Efree.
    - destruct ws, us, cs, ci; try discriminate.
      destruct (errno_ret_in mmap_errnos ret).
      + destruct zs; [|discriminate]. injection H as <- <-. exact Hwf.
      + difn H Eok; [|discriminate]. injection H as <- <-.
        unfold vm_end_ok. rewrite vmm_mmap_backing, vmm_vmmaps. cbn [vm_maps].
        apply end_cons_free.
        * exact Hwf.
        * rewrite u64 by lia. lia.
        * exact (region_free_app_r _ _ _ _ Efree).
    - destruct ws, zs, us, cs, ci; try discriminate.
      difn H Eerr; [|discriminate]. injection H as <- <-. exact Hwf. }
  difn H Enomem; [apply check_mmap_fixed_overflow_model in H; subst m'; exact Hwf|].
  difn H Eceil; [discriminate|].
  difn H Ealign; [apply check_ret_only_model in H; subst m'; exact Hwf|].
  difn H Epos; [discriminate|].
  apply negb_false_iff, Z.leb_le in Eceil.
  difn H Elive.
  - destruct ws, cs, ci; try discriminate.
    destruct (errno_ret_in mmap_errnos ret).
    + destruct zs; [|discriminate]. destruct us.
      * injection H as <- <-. exact Hwf.
      * difn H Eus; [|discriminate]. injection H as <- <-.
        unfold vm_end_ok. rewrite vmm_mmap_destroyed. cbn [vm_maps].
        apply end_subtract'; try (rewrite u64 by lia); try lia. exact Hwf.
    + destruct us; [|discriminate].
      difn H Eok; [|discriminate]. injection H as <- <-.
      unfold vm_end_ok. rewrite vmm_mmap_replacement, vmm_vmmaps.
      rewrite vmm_fixed_rw_next. exact Hwf.
  - difn H Efree.
    + destruct ws, us, cs, ci; try discriminate.
      destruct (errno_ret_in mmap_errnos ret).
      * destruct zs; [|discriminate]. injection H as <- <-. exact Hwf.
      * difn H Eok; [|discriminate]. injection H as <- <-.
        unfold vm_end_ok. rewrite vmm_mmap_backing, vmm_vmmaps. cbn [vm_maps].
        apply end_cons_free.
        -- exact Hwf.
        -- rewrite u64 by lia. lia.
        -- exact (region_free_app_r _ _ _ _ Efree).
    (* SPANNING, the rw half: same shape as its PROT_NONE twin above. *)
    + difn H Espan; [|discriminate].
      destruct ws, cs, ci; try discriminate.
      destruct (errno_ret_in mmap_errnos ret).
      * destruct zs; [|discriminate]. destruct us.
        -- injection H as <- <-. exact Hwf.
        -- difn H Eus; [|discriminate]. injection H as <- <-.
           unfold vm_end_ok. rewrite vmm_mmap_destroyed. cbn [vm_maps].
           apply end_subtract'; try (rewrite u64 by lia); try lia.
           exact Hwf.
      * destruct us; [|discriminate].
        difn H Eok; [|discriminate]. injection H as <- <-.
        unfold vm_end_ok. rewrite vmm_mmap_replacement, vmm_vmmaps.
        cbn [vm_maps mmap_fixed_rw_span_next].
        apply end_cons_free.
        -- apply end_subtract'; try (rewrite u64 by lia); try lia.
           exact Hwf.
        -- rewrite u64 by lia. lia.
        -- apply maps_subtract_region_free. rewrite u64 by lia. lia.
Qed.

Lemma check_mremap_end : forall old old_size new_size flags eff m m' evs,
  check_mremap old old_size new_size flags eff m = CheckOk m' evs ->
  vm_end_ok (m_vmmaps m) -> vm_end_ok (m_vmmaps m').
Proof.
  (*         (lps #2049): the          model's own check_mremap_preserves proof, at the end bound *)
  intros old old_size new_size flags [ret ws zs us cs ci] m m' evs H Hwf.
  unfold check_mremap in H. cbv zeta in H.
  pose proof (alloc_top_lt (m_vmmaps m)) as Hac. unfold two_pow_64 in Hac.
  pose proof (word_range old) as Hor.
  pose proof (word_range old_size) as Hos.
  pose proof (word_range new_size) as Hns.
  difn H Eflag; [discriminate|].
  difn H Ealign; [apply check_ret_only_model in H; subst m'; exact Hwf|].
  difn H Enew; [apply check_ret_only_model in H; subst m'; exact Hwf|].
  difn H Etask; [discriminate|].
  difn H Eold; [discriminate|].
  difn H Esrc; [discriminate|].
  difn H Eeq; [apply check_ret_only_model in H; subst m'; exact Hwf|].
  destruct ws; [|discriminate]. destruct ci; [|discriminate].
  (* the new length is a nonzero number of pages *)
  unfold page_align_is0_b in Enew. apply orb_false_iff in Enew as [Enew0 EnewB].
  apply Z.leb_gt in EnewB.
  pose proof (w_is0_false new_size Enew0) as Hnew0.
  assert (HnewZ : 0 < page_round_up_Z (bv_unsigned new_size))
    by (apply page_round_up_pos; lia).
  (* the source is a live entry, and its size fits in a word *)
  apply negb_false_iff in Esrc.
  (* the backing-uniformity conjunct is about the sparse ledgers, not
     about [vm_maps]; the ownership conjuncts are what this needs *)
  apply andb_true_iff in Esrc as [Esrc _].
  unfold mremap_source_b in Esrc.
  apply andb_true_iff in Esrc as [Esrc _].
  apply andb_true_iff in Esrc as [Esrc Hhas].
  apply andb_true_iff in Esrc as [Hoceil _].
  apply Z.leb_le in Hoceil.
  assert (HoldZ : 0 <= page_round_up_Z (bv_unsigned old_size))
    by (apply page_round_up_Z_nonneg; lia).
  (* what is left of the ledger once the source range is cut *)
  assert (Hcut : maps_end_ok (maps_subtract (vm_maps (m_vmmaps m)) (bv_unsigned old)
                   (bv_unsigned old
                    + bv_unsigned (Z_to_bv 64 (page_round_up_Z (bv_unsigned old_size)))))).
  { apply end_subtract; [lia | rewrite u64 by lia; lia | rewrite u64 by lia; lia
                            | exact Hwf]. }
  destruct (errno_ret_in mremap_errnos ret).
  { destruct zs, us, cs; try discriminate. injection H as <- <-. exact Hwf. }
  destruct (bv_eqb ret old).
  - difn H Eshrink.
    + difn H Eok; [|discriminate]. injection H as <- <-.
      apply Z.ltb_lt in Eshrink.
      unfold vm_end_ok. rewrite vmm_mremap_next.
      unfold mremap_maps_next. cbn [vm_maps].
      apply end_cons_free.
      * exact Hcut.
      * rewrite u64 by lia. lia.
      * apply (region_free_shorter _ _
                 (Z_to_bv 64 (page_round_up_Z (bv_unsigned old_size)))).
        -- rewrite !u64 by lia. lia.
        -- apply maps_subtract_region_free. rewrite u64 by lia. lia.
    + difn H Egrow; [|discriminate].
      difn H Eok; [|discriminate]. injection H as <- <-.
      unfold vm_end_ok. rewrite vmm_mremap_next.
      unfold mremap_maps_next. cbn [vm_maps].
      unfold mremap_inplace_grow_b in Egrow. cbv zeta in Egrow.
      apply andb_true_iff in Egrow as [Egrow _].
      apply andb_true_iff in Egrow as [Hgceil Hgfree].
      apply Z.leb_le in Hgceil.
      apply end_cons_free.
      * exact Hcut.
      * rewrite u64 by lia. lia.
      * exact (region_free_app_r _ _ _ _ Hgfree).
  - difn H Emove; [|discriminate]. injection H as <- <-.
    unfold vm_end_ok. rewrite vmm_mremap_next.
    unfold mremap_maps_next. cbn [vm_maps].
    apply andb_true_iff in Emove as [Emove _].
    apply andb_true_iff in Emove as [Emove _].
    apply andb_true_iff in Emove as [Emove _].
    apply andb_true_iff in Emove as [_ Hfresh].
    (* SIX conjuncts: destination distinct from the source, aligned,
       positive, under the ceiling, [region_free] and the final budget.
       Peeled from the right down to the ceiling and [region_free],
       which are the two this proof uses.  The count is the predicate's,
       not this comment's: peel one too many and the [Z.leb_le] below
       lands on the positivity conjunct and the proof stops. *)
    unfold mremap_fresh_b in Hfresh. cbv zeta in Hfresh.
    apply andb_true_iff in Hfresh as [Hfresh _].
    apply andb_true_iff in Hfresh as [Hfresh Hffree].
    apply andb_true_iff in Hfresh as [Hfresh Hfceil].
    apply andb_true_iff in Hfresh as [_ Hfpos].
    apply Z.leb_le in Hfceil. apply Z.ltb_lt in Hfpos.
    apply end_cons_free.
    + exact Hcut.
    + rewrite u64 by lia. lia.
    + apply region_free_maps_subtract;
        [lia | rewrite u64 by lia; lia | exact (region_free_app_r _ _ _ _ Hffree)].
Qed.

Lemma checked_table_preserves_end : Forall arm_preserves_end checked_table.
Proof.
  (*         (lps #2049): the          model's own checked_table_preserves_vm proof, at the end bound *)
  unfold checked_table.
  repeat apply Forall_cons.
  all: try exact (Forall_nil arm_preserves_end).
  all: unfold arm_preserves_end; intros i eff m m' evs H Hwf;
       autorewrite with arm_unfold in H.
  all: first
    [ eapply check_brk_end; eassumption
    | eapply check_mmap_end; eassumption
    | eapply check_munmap_end; eassumption
    | eapply check_mremap_end; eassumption
    | eapply check_mprotect_end; eassumption
    | erewrite check_madvise_frame by eassumption; exact Hwf
    | erewrite check_read_frame by eassumption; exact Hwf
    | erewrite check_write_frame by eassumption; exact Hwf
    | erewrite check_pread64_frame by eassumption; exact Hwf
    | erewrite check_pwrite64_frame by eassumption; exact Hwf
    | erewrite check_readv_frame by eassumption; exact Hwf
    | erewrite check_writev_frame by eassumption; exact Hwf
    | erewrite check_pwritev2_frame by eassumption; exact Hwf
    | erewrite check_openat_frame by eassumption; exact Hwf
    | erewrite check_close_frame by eassumption; exact Hwf
    | erewrite check_lseek_frame by eassumption; exact Hwf
    | erewrite check_ftruncate_frame by eassumption; exact Hwf
    | erewrite check_ioctl_frame by eassumption; exact Hwf
    | erewrite check_readlinkat_frame by eassumption; exact Hwf
    | erewrite check_wait4_frame by eassumption; exact Hwf
    | erewrite check_fsync_frame by eassumption; exact Hwf
    | erewrite check_getdents64_frame by eassumption; exact Hwf
    | erewrite check_flock_frame by eassumption; exact Hwf
    | erewrite check_exit_frame by eassumption; exact Hwf
    | erewrite check_set_tid_address_frame by eassumption; exact Hwf
    | erewrite check_getpid_frame by eassumption; exact Hwf
    | erewrite check_gettid_frame by eassumption; exact Hwf
    | erewrite check_setsid_frame by eassumption; exact Hwf
    | erewrite check_uname_frame by eassumption; exact Hwf
    | erewrite check_prctl_frame by eassumption; exact Hwf
    | erewrite check_prlimit64_frame by eassumption; exact Hwf
    | erewrite check_getrandom_frame by eassumption; exact Hwf
    | erewrite check_gettimeofday_frame by eassumption; exact Hwf
    | erewrite check_clock_gettime_frame by eassumption; exact Hwf
    | erewrite check_clock_getres_frame by eassumption; exact Hwf
    | erewrite check_nanosleep_frame by eassumption; exact Hwf
    | erewrite check_dup_frame by eassumption; exact Hwf
    | erewrite check_dup3_frame by eassumption; exact Hwf
    | erewrite check_unlinkat_frame by eassumption; exact Hwf
    | erewrite check_mkdirat_frame by eassumption; exact Hwf
    | erewrite check_faccessat_frame by eassumption; exact Hwf
    | erewrite check_faccessat2_frame by eassumption; exact Hwf
    | erewrite check_pselect6_frame by eassumption; exact Hwf
    | erewrite check_ppoll_frame by eassumption; exact Hwf
    | erewrite check_newfstatat_frame by eassumption; exact Hwf
    | erewrite check_fstat_frame by eassumption; exact Hwf
    | erewrite check_getid_frame by eassumption; exact Hwf
    | erewrite check_setid_frame by eassumption; exact Hwf
    | erewrite check_setresid_frame by eassumption; exact Hwf
    | erewrite check_getgroups_frame by eassumption; exact Hwf
    | erewrite check_setgroups_frame by eassumption; exact Hwf
    | erewrite check_socket_frame by eassumption; exact Hwf
    | erewrite check_bind_frame by eassumption; exact Hwf
    | erewrite check_listen_frame by eassumption; exact Hwf
    | erewrite check_accept4_frame by eassumption; exact Hwf
    | erewrite check_fcntl_frame by eassumption; exact Hwf
    | erewrite check_sched_setscheduler_frame by eassumption; exact Hwf
    | erewrite check_sched_getaffinity_frame by eassumption; exact Hwf
    | erewrite check_sched_yield_frame by eassumption; exact Hwf
    | erewrite check_sigaltstack_frame by eassumption; exact Hwf
    | erewrite check_rt_sigaction_frame by eassumption; exact Hwf
    | erewrite check_tkill_frame by eassumption; exact Hwf
    | erewrite check_tgkill_frame by eassumption; exact Hwf
    | erewrite check_rt_sigprocmask_frame by eassumption; exact Hwf
    | erewrite check_futex_frame by eassumption; exact Hwf
    | erewrite check_set_robust_list_frame by eassumption; exact Hwf
    | erewrite check_clone_frame by eassumption; exact Hwf
    | erewrite check_clone3_frame by eassumption; exact Hwf
    | erewrite check_getsockname_frame by eassumption; exact Hwf
    | erewrite check_getpeername_frame by eassumption; exact Hwf
    | erewrite check_setsockopt_frame by eassumption; exact Hwf
    | erewrite check_getsockopt_frame by eassumption; exact Hwf
    | erewrite check_shutdown_frame by eassumption; exact Hwf
    | erewrite check_sendto_frame by eassumption; exact Hwf
    | erewrite check_sendmsg_frame by eassumption; exact Hwf
    | erewrite check_socketpair_frame by eassumption; exact Hwf
    | erewrite check_recvfrom_frame by eassumption; exact Hwf
    | erewrite check_recvmsg_frame by eassumption; exact Hwf
    | erewrite check_connect_frame by eassumption; exact Hwf
    | erewrite check_timerfd_create_frame by eassumption; exact Hwf
    | erewrite check_eventfd2_frame by eassumption; exact Hwf
    | erewrite check_pipe2_frame by eassumption; exact Hwf
    | erewrite check_getcwd_frame by eassumption; exact Hwf
    | erewrite check_epoll_create1_frame by eassumption; exact Hwf
    | erewrite check_epoll_ctl_frame by eassumption; exact Hwf
    | erewrite check_epoll_pwait_frame by eassumption; exact Hwf
    | fail 1 "check_syscall_preserves_vm_wf has no case for this dispatcher arm: give the new checker a *_frame lemma (it leaves m_vmmaps alone) or a *_preserves one (it writes vm_maps), and add it to the list above" ].
Qed.

Theorem check_syscall_preserves_end : forall i eff m m' evs,
  check_syscall i eff m = CheckOk m' evs ->
  vm_end_ok (m_vmmaps m) -> vm_end_ok (m_vmmaps m').
Proof.
  intros i eff m m' evs H Hwf. unfold check_syscall in H.
  destruct (lookup_ca checked_table (bv_unsigned (in_sysno i))) as [c|] eqn:Elk;
    [|discriminate H].
  pose proof checked_table_preserves_end as Hall.
  rewrite Forall_forall in Hall.
  exact (Hall c (lookup_ca_In _ _ _ Elk) i eff m m' evs H Hwf).
Qed.

Corollary syscall_spec_preserves_end : forall i m eff m' evs,
  syscall_spec i m (Ok eff m' evs) ->
  vm_end_ok (m_vmmaps m) -> vm_end_ok (m_vmmaps m').
Proof.
  intros i m eff m' evs H Hwf.
  eapply check_syscall_preserves_end; [|exact Hwf].
  apply check_syscall_ok_iff. exact H.
Qed.
