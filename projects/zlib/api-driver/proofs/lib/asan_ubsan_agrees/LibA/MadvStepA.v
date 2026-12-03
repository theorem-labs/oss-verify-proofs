(*            (          ; ASTEP's madvise case for          's ITreeAU2s r1 / MokA r4,           item 1): at a
   madvise node whose MODEL answer returns 0, every page the concrete step leaves materialized lies OUTSIDE the
   advised range [addr, addr + page_round_up len), in lps's own State.page_outside_range:
   - the model's answer 0 forces lps's success branch (an aligned addr; a zero length, or a range below 2^64), and
     that branch reads only addr / len / advice and the maps, which the concrete model shares;
   - there a CheckOk is madvise_dontneed_next (the materialized list filtered by page_outside_range), or nothing at
     all for a zero length;
   - a successful madvise has no writes and no copy-ins, so the step materializes nothing again
     (State.syscall_effect_accesses counts neither zeros nor unmaps).
   [madv_mat_outsideA] is the concrete half of ASTEP at NMadvise; it does not depend on MokA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 ModelX MmXfer NodesA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

(** a madvise that answers 0: an aligned address, and a zero length or a range below 2^64 *)
Lemma check_madvise_ok0 : forall addr len advice eff m m' evs,
  check_madvise addr len advice eff m = CheckOk m' evs -> bv_unsigned (eff_ret eff) = 0 ->
  bv_unsigned addr mod page_size = 0 /\
  (w_is0 len = true \/ bv_unsigned addr + page_round_up_Z (bv_unsigned len) < two_pow_64).
Proof.
  intros addr len advice eff m m' evs H R. unfold check_madvise in H.
  destruct (bv_unsigned addr mod page_size =? 0) eqn:E1; cbn [negb] in H.
  2:{ apply check_ret_only_ok_iff in H as (-> & _ & _). exfalso. cbn in R. vm_compute in R. discriminate R. }
  split; [apply Z.eqb_eq in E1; exact E1|].
  destruct (madvise_dontneed_b advice); cbn [negb] in H; [| discriminate H].
  destruct (w_is0 len) eqn:E3; [left; reflexivity| right]. cbv beta iota in H.
  destruct (two_pow_64 <=? bv_unsigned addr + page_round_up_Z (bv_unsigned len)) eqn:E4; cbv beta iota in H.
  - apply check_ret_only_ok_iff in H as (-> & _ & _). exfalso. cbn in R. vm_compute in R. discriminate R.
  - apply Z.leb_gt in E4. exact E4.
Qed.

(** in that branch a CheckOk is madvise_dontneed_next, or nothing for a zero length; no accesses either way *)
Lemma check_madvise_okc : forall addr len advice eff m m' evs,
  check_madvise addr len advice eff m = CheckOk m' evs ->
  bv_unsigned addr mod page_size = 0 ->
  (w_is0 len = true \/ bv_unsigned addr + page_round_up_Z (bv_unsigned len) < two_pow_64) ->
  syscall_effect_accesses eff = [] /\
  ((w_is0 len = true /\ m' = m)
   \/ (w_is0 len = false /\ m' = madvise_dontneed_next m addr (Z_to_bv 64 (page_round_up_Z (bv_unsigned len))))).
Proof.
  intros addr len advice eff m m' evs H Hal Hr. unfold check_madvise in H.
  rewrite (proj2 (Z.eqb_eq _ _) Hal) in H. cbn [negb] in H.
  destruct (madvise_dontneed_b advice); cbn [negb] in H; [| discriminate H].
  destruct (w_is0 len) eqn:E3; cbv beta iota in H.
  - apply check_ret_only_ok_iff in H as (-> & -> & _). split; [reflexivity| left; split; reflexivity].
  - destruct Hr as [Hr|Hr]; [discriminate Hr|].
    rewrite (proj2 (Z.leb_gt _ _) Hr) in H. cbv beta iota zeta in H.
    destruct (madvise_dontneed_ok (m_vmmaps m) addr (Z_to_bv 64 (page_round_up_Z (bv_unsigned len))));
      cbv beta iota in H; [| discriminate H].
    destruct eff as [r ws zs us cs ci]. destruct ws, us, cs, ci; cbv beta iota in H; try discriminate H.
    destruct (w_is0 r && listNN_eqb zs [(addr, Z_to_bv 64 (page_round_up_Z (bv_unsigned len)))])%bool;
      [| discriminate H].
    injection H as <- <-. split; [reflexivity| right; split; reflexivity].
Qed.

(** ASTEP's madvise case, concrete half: after a madvise node whose model answer is 0, every materialized page of
    the concrete model was materialized before and lies outside the advised range *)
Lemma madv_mat_outsideA : forall segs cfg RNG (addr len advice : Z) ms (mo mo_ mo' mo_' : Model) (rsp : resp) evs,
  at_nodeA segs (NMadvise addr len advice) RNG ms ->
  nstepA (NMadvise addr len advice) mo rsp mo' evs -> bv_unsigned (eff_ret rsp) = 0 ->
  sstep_cfg segs cfg (mkCfg ms mo_) evs (SNext (mkCfg (nret ms rsp) mo_')) ->
  forall p, In p (m_vm_materialized mo_') ->
    page_outside_range (bv_unsigned (Z_to_bv 64 addr))
      (bv_unsigned (Z_to_bv 64 addr) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) p = true
    /\ In p (m_vm_materialized mo_).
Proof.
  intros segs cfg RNG addr len advice ms mo mo_ mo' mo_' rsp evs [(Hsvc & Ha0 & Ha1 & Ha2) _] Hn R0 Hss p Hp.
  cbn [nstepA] in Hn. apply nstep_madvise_iffA in Hn as [Hn _].   (*            u1: NodesA na5's name *)
  destruct (check_madvise_ok0 _ _ _ _ _ _ _ Hn R0) as [Hal Hr].
  destruct (sstep_cfg_svc_inv segs cfg ms mo_ _ evs _ Hsvc Hss)
    as [(eff & mo1 & mo2 & Hspec & _ & _ & Hmat & EX)
       | [(? & ? & ? & _ & _ & _ & _ & _ & EX)
       | [(? & ? & ? & ? & _ & _ & _ & _ & EX)
       | [(? & ? & ? & ? & _ & _ & _ & EX)
       | (_ & _ & EX)]]]]; try discriminate EX.
  (* a halted / killed step keeps ms, whose svc is pending; nret's is not *)
  3:{ apply (f_equal (fun X => match X with SNext (mkCfg s _) => ms_svc_pending s | _ => None end)) in EX.
      cbv beta iota in EX. rewrite nret_svc, Hsvc in EX. discriminate EX. }
  2:{ apply (f_equal (fun X => match X with SNext (mkCfg s _) => ms_svc_pending s | _ => None end)) in EX.
      cbv beta iota in EX. rewrite nret_svc, Hsvc in EX. discriminate EX. }
  apply (f_equal (fun X => match X with SNext (mkCfg _ m) => m | _ => mo_' end)) in EX. cbv beta iota in EX.
  subst mo2.
  apply check_syscall_ok_iff in Hspec.
  assert (Hchk : check_syscall (sys_input segs ms (Z_to_bv 64 233)) eff mo_
                 = check_madvise (Z_to_bv 64 addr) (Z_to_bv 64 len) (int32 (Z_to_bv 64 advice)) eff mo_).
  { dispatch 233. rewrite Ha0, Ha1, Ha2. reflexivity. }
  rewrite Hchk in Hspec.
  destruct (check_madvise_okc _ _ _ _ _ _ _ Hspec Hal Hr) as [Hacc [[E3 ->] | [E3 ->]]];
    rewrite Hacc, materialize_nil in Hmat; injection Hmat as <-.
  - split; [| exact Hp]. unfold w_is0 in E3. apply Z.eqb_eq in E3. rewrite E3.
    replace (page_round_up_Z 0) with 0 by reflexivity. rewrite Z.add_0_r. unfold page_outside_range.
    apply negb_true_iff, andb_false_iff.
    destruct (Z.leb_spec (bv_unsigned (Z_to_bv 64 addr)) (bv_unsigned p)) as [L|L];
      [right; apply Z.ltb_ge; exact L| left; reflexivity].
  - unfold madvise_dontneed_next in Hp. cbn [m_vm_materialized with_vm_backing vmst_materialized m_vm] in Hp.
    apply filter_In in Hp as [Hin Hf]. split; [| exact Hin].
    destruct Hr as [Hr|Hr]; [rewrite Hr in E3; discriminate E3|].
    unfold two_pow_64 in Hr. try change (2 ^ 64) with 18446744073709551616 in Hr.
    assert (P0 : 0 <= page_round_up_Z (bv_unsigned (Z_to_bv 64 len))).
    { unfold page_round_up_Z, page_size. pose proof (bv_unsigned_in_range _ (Z_to_bv 64 len)) as B.
      try change (2 ^ 64) with 18446744073709551616 in B. Z.div_mod_to_equations. lia. }
    pose proof (bv_unsigned_in_range _ (Z_to_bv 64 addr)) as BA.
    try change (2 ^ 64) with 18446744073709551616 in BA.
    rewrite (MState.unsigned_lit (page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))) in Hf
      by (try change (2 ^ 64) with 18446744073709551616; lia).
    exact Hf.
Qed.
