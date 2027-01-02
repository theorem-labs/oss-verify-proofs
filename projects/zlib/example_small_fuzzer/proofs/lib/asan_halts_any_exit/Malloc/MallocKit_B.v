(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bignum/proofs/lib/Malloc/MallocKit_B.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocRep F_malloc_free MallocTree.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_MallocKit_B () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWinAceil_window_holdsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWin;ceil_windowI47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free9le4_congrC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1N02C56Stdlib6ZArith6BinInt1Z3lorC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free3sxvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep2wzC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free;lor_range64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free9sxv_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec;Z_lor_rangeC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z6moduloC45stdpp9bitvector;definitions;bv_unsignedC47Corelib4Init5Logic6eq_symC56Stdlib6ZArith6BinInt1Z9mod_smallK47Corelib4Init5Logic3and01K46Stdlib9micromega5Tauto8GFormula03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExecAZ_bounded_by_bitsK46Stdlib9micromega6VarMap1t01C47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z7testbitK47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec>Z_testbit_highC56Stdlib6ZArith6BinInt1Z8lor_specC56Stdlib6ZArith6BinInt1Z8lor_commC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free=lor_sxv_mod32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep;wz_unsignedC56Stdlib6ZArith6BinInt1Z;lt_le_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_lit".
Open Scope bv_scope.
Open Scope Z_scope.


From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Definition ivs_avoid (W : list (Z * Z)) (P : Z -> Prop) : Prop :=
  forall lo hi a, In (lo, hi) W -> lo <= a < hi -> ~ P a.

Lemma ivs_avoid_nil : forall P, ivs_avoid [] P.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros P lo hi a []. Qed.

Lemma ivs_avoid_cons : forall lo hi W P,
  (forall a, lo <= a < hi -> ~ P a) -> ivs_avoid W P -> ivs_avoid ((lo, hi) :: W) P.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros lo hi W P H1 H2 lo' hi' a [E|Hin] Ha.
  - inversion E; subst. apply H1. exact Ha.
  - eapply H2; eauto.
Qed.

Lemma avoid_outside : forall W P x, ivs_avoid W P -> P x -> outside W x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction W as [|[lo hi] W IH]; intros P x HW HP; cbn; [exact I|]. split.
  - intros Hx. exact (HW lo hi x ltac:(left; reflexivity) Hx HP).
  - apply (IH P); [|exact HP]. intros lo' hi' a Hin Ha. apply (HW lo' hi'); [right; exact Hin|exact Ha].
Qed.


Definition agree_on (m m' : word -> option byte) (A n : Z) : Prop :=
  forall a, A <= a < A + n -> m' (wa a) = m (wa a).

Lemma munch_agree : forall W m m' P A n,
  munch W m m' -> ivs_avoid W P -> (forall a, A <= a < A + n -> P a) -> 0 <= A -> A + n <= 2^64 ->
  agree_on m m' A n.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros W m m' P A n MU HW HP HA HB a Ha. apply MU. rewrite wa_unsigned by lia.
  eapply avoid_outside; [exact HW| apply HP; exact Ha].
Qed.




Lemma get_meta_rec_put : forall st g mr g',
  get_meta_rec (put_meta g mr st) g' = if aptr_eqb g' g then mr else get_meta_rec st g'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. unfold get_meta_rec at 1. unfold put_meta. cbn [s_metas set_metas].
  unfold aptr_eqb. destruct g as [gr go], g' as [gr' go']. cbn [fst snd].
  destruct (N.eqb_spec gr' gr); destruct (Z.eqb_spec go' go); cbn [andb]; subst;
    first [rewrite lookup_insert_eq; reflexivity | rewrite lookup_insert_ne by congruence; reflexivity].
Qed.

Lemma upd_meta_put : forall st g f, upd_meta g f st = put_meta g (f (get_meta_rec st g)) st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.

Lemma del_slots_eq : forall p s c st, del_slots p s c st = set_slots (s_slots (del_slots p s c st)) st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.

Lemma meta_slot_same_areas : forall st st' g, s_areas st' = s_areas st -> meta_slot st g -> meta_slot st' g.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros st st' g E (a & ar & k & Ha & Hk & Eg). exists a, ar, k. rewrite E. auto. Qed.




Lemma nth_error_map_seq : forall {X} (f : nat -> X) n s i,
  (i < n)%nat -> nth_error (map f (seq s n)) i = Some (f (s + i)%nat).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros X f n. induction n as [|n IH]; intros s i Hi; [lia|].
  cbn [seq map]. destruct i as [|i]; cbn [nth_error]; [f_equal; f_equal; lia|].
  rewrite IH by lia. f_equal. f_equal. lia.
Qed.

Lemma actives_nth : forall st sc, 0 <= sc < 48 ->
  nth_error (actives st) (Z.to_nat sc) = Some (pw st (active st sc)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st sc H. unfold actives. rewrite nth_error_map_seq by lia. f_equal. f_equal. f_equal. lia.
Qed.

Lemma usages_nth : forall st sc, 0 <= sc < 48 ->
  nth_error (usages st) (Z.to_nat sc) = Some (wz (usage st sc)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st sc H. unfold usages. rewrite nth_error_map_seq by lia. f_equal. f_equal. f_equal. lia.
Qed.

Lemma bouncess_nth : forall st i, 0 <= i < 32 ->
  nth_error (bouncess st) (Z.to_nat i) = Some (b8 (bounces st i)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st i H. unfold bouncess. rewrite nth_error_map_seq by lia. f_equal. f_equal. f_equal. lia.
Qed.

Lemma unmap_seqs_nth : forall st i, 0 <= i < 32 ->
  nth_error (unmap_seqs st) (Z.to_nat i) = Some (b8 (unmap_seq st i)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st i H. unfold unmap_seqs. rewrite nth_error_map_seq by lia. f_equal. f_equal. f_equal. lia.
Qed.

Lemma actives_length st : length (actives st) = 48%nat.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold actives; rewrite map_length, seq_length; reflexivity. Qed.
Lemma usages_length st : length (usages st) = 48%nat.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold usages; rewrite map_length, seq_length; reflexivity. Qed.
Lemma bouncess_length st : length (bouncess st) = 32%nat.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold bouncess; rewrite map_length, seq_length; reflexivity. Qed.
Lemma unmap_seqs_length st : length (unmap_seqs st) = 32%nat.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold unmap_seqs; rewrite map_length, seq_length; reflexivity. Qed.




Lemma put_meta_put_meta_same : forall st g a b, put_meta g a (put_meta g b st) = put_meta g a st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. destruct st; unfold put_meta, set_metas; cbn. f_equal. apply insert_insert_eq. Qed.

Lemma aptr_eqb_neq : forall a b : aptr, a <> b -> aptr_eqb a b = false.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [a1 a2] [b1 b2] H. unfold aptr_eqb. cbn.
  destruct (N.eqb_spec a1 b1); destruct (Z.eqb_spec a2 b2); cbn; try reflexivity. exfalso. apply H. congruence.
Qed.

Lemma aptr_eqb_eq : forall a b : aptr, aptr_eqb a b = true <-> a = b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [a1 a2] [b1 b2]. unfold aptr_eqb. cbn. rewrite andb_true_iff, N.eqb_eq, Z.eqb_eq.
  split; [intros [-> ->]; reflexivity | intros H; inversion H; auto].
Qed.

Lemma get_meta_rec_put_same : forall st g mr, get_meta_rec (put_meta g mr st) g = mr.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. rewrite get_meta_rec_put, aptr_eqb_refl. reflexivity. Qed.
Lemma get_meta_rec_put_other : forall st g mr q, q <> g -> get_meta_rec (put_meta g mr st) q = get_meta_rec st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. rewrite get_meta_rec_put, aptr_eqb_neq by assumption. reflexivity. Qed.

Lemma pw_put_meta : forall st g mr p, pw (put_meta g mr st) p = pw st p. Proof. reflexivity. Qed.
Lemma conc_put_meta : forall st g mr p, conc (put_meta g mr st) p = conc st p. Proof. reflexivity. Qed.
Lemma ctx_put_meta : forall st g mr, ctx (put_meta g mr st) = ctx st. Proof. reflexivity. Qed.
Lemma meta_slot_put_meta : forall st g mr q, meta_slot st q -> meta_slot (put_meta g mr st) q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. eapply meta_slot_same_areas; [|eassumption]. reflexivity. Qed.
Lemma meta_cells_put_meta : forall st g mr r, meta_cells (put_meta g mr st) r = meta_cells st r. Proof. reflexivity. Qed.


Definition fm_link (st0 : mstate) (g head : aptr) : mstate :=
  let hprev := m_prev (get_meta_rec st0 head) in
  let st1 := upd_meta g (fun r => m_set_prev hprev (m_set_next (Some head) r)) st0 in
  let st2 := match hprev with Some pv => upd_meta pv (m_set_next (Some g)) st1 | None => st1 end in
  upd_meta head (m_set_prev (Some g)) st2.

Definition fm_single (st0 : mstate) (h : lhead) (g : aptr) : mstate :=
  set_head h (Some g) (upd_meta g (fun r => m_set_prev (Some g) (m_set_next (Some g) r)) st0).

Definition queue_st (h : lhead) (g : aptr) (st0 : mstate) : mstate :=
  match get_head st0 h with
  | Some head => fm_link st0 g head
  | None => fm_single st0 h g
  end.

Lemma queue_eq : forall R h g st0 (k : mstate -> M R) bail,
  m_next (get_meta_rec st0 g) = None -> m_prev (get_meta_rec st0 g) = None ->
  queue h g st0 k bail = k (queue_st h g st0).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros R h g st0 k bail Hn Hp. unfold queue, guard. rewrite Hn, Hp. cbn [optr_eqb].
  unfold queue_st, fm_link, fm_single. destruct (get_head st0 h); reflexivity.
Qed.

Definition fm_st (st : mstate) (g : aptr) : mstate := queue_st LFree g (put_meta g meta0 st).

Lemma free_meta_eq : forall R st g (k : mstate -> M R) bail, free_meta g st k bail = k (fm_st st g).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. unfold free_meta, fm_st. apply queue_eq; rewrite get_meta_rec_put_same; reflexivity.
Qed.


Lemma outside_of_cover : forall (C : Z -> Prop) W a,
  (forall lo hi, In (lo, hi) W -> forall x, lo <= x < hi -> C x) -> ~ C a -> outside W a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction W as [|[lo hi] W IH]; intros a HW HC; cbn; [exact I|]. split.
  - intros Ha. apply HC. apply (HW lo hi); [left; reflexivity| exact Ha].
  - apply IH; [|exact HC]. intros lo' hi' Hin x Hx. apply (HW lo' hi'); [right; exact Hin|exact Hx].
Qed.


Fixpoint ivs_covered (C : Z -> Prop) (W : list (Z * Z)) : Prop :=
  match W with
  | [] => True
  | (lo, hi) :: W' => (forall x, lo <= x < hi -> C x) /\ ivs_covered C W'
  end.

Lemma ivs_covered_In : forall C W, ivs_covered C W -> forall lo hi, In (lo, hi) W -> forall x, lo <= x < hi -> C x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction W as [|[lo hi] W IH]; cbn; intros H lo' hi' Hin x Hx; [destruct Hin|].
  destruct H as [H1 H2]. destruct Hin as [E|Hin]; [inversion E; subst; auto| eapply IH; eauto].
Qed.


Lemma munch_grow2 : forall f iv W m m', munch (f :: W) m m' -> munch (f :: iv :: W) m m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [flo fhi] [lo hi] W m m' MU. eapply munch_weaken; [|exact MU].
  intros x Hx. cbn in Hx |- *. tauto.
Qed.

End WithCeiling0.
Ltac munch_grow MU iv :=
  lazymatch type of MU with
  | munch (?f :: ?W) ?a ?b => apply (munch_grow2 f iv W a b) in MU
  end.




Section WithCeiling1. Context {CE__ : Ceiling}.
Section CTXFRAME.
Variables (st st' : mstate) (m m' : word -> option byte) (W : list (Z * Z)).
Hypothesis MU : munch W m m'.
Hypothesis ER : s_regions st' = s_regions st.
Hypothesis EM : s_metas st' = s_metas st.
Hypothesis EA : s_areas st' = s_areas st.
Hypothesis EG : s_groups st' = s_groups st.
Hypothesis ES : s_shadow st' = s_shadow st.
Hypothesis ERs : s_reserved st' = s_reserved st.
End CTXFRAME.





Lemma amo_aligned_intro : forall a : Z, 0 <= a < 2^64 -> a mod 4 = 0 -> amo_aligned AW (Z_to_bv 64 a) = true.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros a Ha Hm. unfold amo_aligned, amo_bytes. rewrite unsigned_lit by lia. rewrite Hm. reflexivity. Qed.

End WithCeiling1.
Ltac amo_align AMO :=
  try (rewrite AMO; cbv beta iota delta [negb]);
  try (rewrite Z.eqb_refl; cbv iota).

Ltac amo_step AMO :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (Z_to_bv 64 ?pc) ?fc ?rv ?m ?ro) =>
    let fw := eval vm_compute in (fetch_word segs (Z_to_bv 64 pc)) in
    lazymatch fw with Some ?w =>
    let d := eval vm_compute in (decode_any w) in
    lazymatch d with Some (?i, ?sz) =>
      eapply evt_step;
      [ split; [reflexivity|];
        rewrite (step_gen segs R F (Z_to_bv 64 pc) fc rv m ro w i sz) by (vm_compute; reflexivity);
        exec_cbv; simp_regs; amo_align AMO; exec_cbv; amo_align AMO; simp_is_x0; simp_regs; vnorm_for i;
        try solve_load; try solve_store; reflexivity
      | simp_regs; vnorm_for i; mem_after_store_opt ]
    end end
  end.


Ltac fix_lit_store :=
  try (lazymatch goal with
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) =>
           change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)); mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) =>
           change (Z_to_le_bytes 4 z) with (le4 (Z_to_bv 64 z)); mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 2 ?z)) _) =>
           change (Z_to_le_bytes 2 z) with (le2 (Z_to_bv 64 z)); mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 1 ?z)) _) =>
           change (Z_to_le_bytes 1 z) with [Z_to_bv 8 z]; mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) =>
           change (le1 (Z_to_bv 64 z)) with [Z_to_bv 8 z]; mem_after_store
       end).

Ltac nrm := rewrite ?zxb_b8, ?zx16_wz, ?b8_unsigned, ?wz_unsigned by lia.
Ltac st1 := step; fix_lit_store; try nrm.


Section WithCeiling2. Context {CE__ : Ceiling}.
Lemma sextw_sxv0 v : Z_to_bv 64 (bv_swrap 32 (sxv v + 0)) = wz (sxv v).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite <- (wz_unsigned (sxv v)) at 1 by (apply sxv_range). apply sextw_sxv. Qed.
Lemma sextw_sxv1 v : Z_to_bv 64 (bv_swrap 32 (sxv v)) = wz (sxv v).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite <- (wz_unsigned (sxv v)) at 1 by (apply sxv_range). apply sextw_sxv'. Qed.


Lemma le4_lor_sxv : forall f s, 0 <= f < 2^32 -> 0 <= s < 2^32 ->
  le4 (Z_to_bv 64 (Z.lor (sxv s) (sxv f))) = le4 (wz (Z.lor f s)).
Proof. ltac2:(KReplay.run1 (kr_t_MallocKit_B ()) [] "p%1p%2p'2g0000p,4CE__O1g001Vp,4CE__O1g0036S10Q10g003TS11g003oS12g004KS13f1O2S14g004iS15f1g005ES16g005bS17g006@S18g006eS19O1O1S1:Q17Q18Q18Q18Q18Q18Q19O1O1O1O1O1S1;O1S1<O2S1=O2O2S1>Q1>g007Jp,4CE__g008nS1?g009TS1@Q18Q1;O1S1AO1S1Bg00:2S1Cg00:OS1Df2O1Q1Df3O1O2S1EO2g00;mS1FQ1Cf3f2O2O1g00=Fp,4CE__Q1Df2O1Q1Df3O1g00>lS1Gp,4CE__f2O2Q1Gp,4CE__f3O2O5Q11Q12Q13Q1EO2Q15Q1EQ16Q1:Q17Q1AO1S1HO2S1IO2O2g00@Pf4f3g00B1S1JQ1:Q1<O2S1KQ15Q13Q1:O2S1LQ12Q13Q1<O2S1MQ15Q13Q1=O2pB1000S1NpB1000S1OQ12Q13Q1:O2S1Pg00BYS1Qg00C5S1RQ1:Q1<f1O3pB0000i202HapB0120S1SQ1PQ1QQ12Q13Q1=O2pB1000pB1120S1TQ1JQ1:Q1HO2S1UQ1LQ12Q13Q1HO2Q15Q13Q1IO2pB1000S1VpB1000S1WQ1PQ1QQ1RQ1:Q1Hf1O3pB0000pB0120S1XQ1PQ1QQ12Q13Q1IO2pB1000pB1120S1Yf1g00CYS1Zg00D3g00DYQ13Q1:O2O2Q1LeS1[O1S1\Q1Vf4Q1[O1S1]Q1NQ10g00E:S1^g00EZS1_O1g00FFS1`Q1_O1g00FfQ10f1O2S1ag00GDS1bQ10O1g00GbS1cg00HFS1dQ10O1g00I1S1eg00IPS1fQ1fg00J0S1gg00JPS1hQ1dQ10O1Q1eQ1fQ1fQ1gg00K4S1iQ1dQ10O1Q1eQ1fQ1fQ1gg00KXS1jQ10g00LCS1kQ10Q13O2S1lg00LfS1mg00MMQ10Q19O2S1nO4g00N0S1oO7S1pQ1iQ1dQ10O1Q1eQ1fQ1fQ1gQ1jQ10Q1ng00NPS1qg00O7S1rQ10Q1kQ10Q1:O2S1sQ1@Q1;O1O3S1tO4Q1oO7O7S1ug00OZS1vQ1fO1Q1hQ1dQ10O1Q1eQ1fQ1fQ1gQ1pQ1iQ1dQ10O1Q1eQ1fQ1fQ1gQ1jQ10Q1nQ1qQ1rQ10Q1sQ1BO3S1wO4Q1oO7O7S1xO8g00P<Q1dQ10O1Q1gO2S1yg00P^f0f2Q1Zg00QPS1zg00R0S1{O2g00RPS1|Q1zg00Rjf0f2O2Q1{O3dg00SVQ10Q13f1O3O4S1}i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124S1~Q10Q11Q12Q13f0O2S20Q15f0Q1=O2O2S21Q11Q14Q15f1Q1IO2O2S22pB1000pB1124S23f0f;f9O2S24i257__arithpB2125i266__sat3pB2126i276__sat1pB2127i286__sat0pB2128pB2127i296__sat2pB2129pB2126Q1KQ1OQ1SQ1TQ1UQ1WQ1XQ1YQ1\Q1VQ1]Q1NQ1~Q23f0f:f8O2pB2125pB2126pB2127pB2128pB2127pB2129pB2126O4Q11Q12Q13Q1Cf4f3O2S25O2Q15Q25Q1IO2O2g00T5S26Q10Q1CQ1Df4O1Q1Df5O1O2S27Q10Q1|Q10g00TSS28f0Q1=O2S29Q28g00U3S2:Q1BQ1FQ1Cf6f5O2S2;O1O2Q1=O2O3i2:1zpB012:Q26Q10Q1Cf5f4O2S2<Q10Q1|Q10Q28Q1CQ1Df5O1Q1Df6O1O2Q1=O2Q29O3pB012:Q26Q10Q1Cf4f5O2S2=Q10Q1|Q10f0Q28Q2;Q1=O2O3pB012:S2>Q26Q10Q2<Q2>g00U]Q10Q28Q2<Q1=O2Q2<g00V9Q2<Q1=g00V\S2?Q12Q13Q2<O2S2@Q15Q2<Q1=O2Q1KQ1OQ1SQ1TQ1UQ1WQ1XQ1YQ1\Q1VQ1]Q1Np-0Q10Q1^Q1_O1Q1`Q1_O1Q1aQ1bQ10O1Q1cQ1dQ10O1Q1eQ1fQ1fQ1gQ1hQ1dQ10O1Q1eQ1fQ1fQ1gQ1pg00W7Q1dQ10O1Q1eQ1fQ1fQ1gf3O6O7Q1vQ1fO1Q1pO8Q1yQ1}pB2121pB2122pB2123pB0124i2;4__p1pB012;p-0Q10Q11Q20f1O2Q14pB1000pB1124pB112;f0Q15Q1Cf<f;O2S2AQ1IO2Q2Af7O3pB2125i2<6__sat4pB212<pB2129pB2127pB2129pB2126pB212<S2Bg00W[Q1<Q2<Q1KQ1OQ1SQ1TQ1UQ1WQ1XQ1YQ1\Q1VQ1]Q1NQ1^Q1_O1Q1`Q1_O1g00YBS2CQ10O1Q1bQ10O1Q1iQ1dQ10O1Q1eQ1fQ1fQ1gQ1jQ10Q1lQ1mQ1kQ10Q1<O2S2DO4Q1oO7Q1yQ1}pB2121pB2122pB2123Q1Mf0pB2125pB212<pB2129pB2127pB2129pB2126pB212<S2EQ2BQ10Q12Q1<f0O2S2FQ26Q1zg00Y`S2Gg00Z=S2Hf7f1O2S2IQ2Hf6f1O2S2JO2Q1zQ1|Q1zf0g00Z^S2KO3i2=1bpB012=Q26Q1zQ2KQ1zQ1|Q1zQ2Gf0Q2Hf7f2O2O2Q2KO3pB012=Q26Q1zQ2KQ1zQ1|Q1zQ2GQ2Kf0O2Q2KO3pB012=Q1ZQ1zQ2KO2Q2Jg00[>S2LQ1<f6f1Q2EQ1KQ1OQ1SQ1TQ1UQ1WQ1XQ1YQ1\Q1VQ1]Q1NQ10Q1^Q1_O1Q1`Q1_O1Q1aQ1bQ10O1Q1cQ1dQ10O1Q1eQ1fQ1fQ1gQ1uQ1vQ1fO1Q1uO8Q1yQ1}pB2121pB2122pB2123pB0124S2MQ10Q21Q1>pB1000pB1124S2Nf0f=f;O2pB2125pB212<pB2129pB2127pB2129pB2126pB212<Q1KQ1OQ1SQ1TQ1UQ1WQ1XQ1YQ1\Q1VQ1]Q1NQ10Q1^Q1_O1Q1`Q1_O1Q1aQ1bQ10O1Q1cQ1dQ10O1Q1eQ1fQ1fQ1gQ1iQ1dQ10O1Q1eQ1fQ1fQ1gQ1jQ10Q2DQ1mQ1nO4Q1oO7S2OQ1vQ1fO1Q2OO8Q1yQ1}pB2121pB2122pB2123pB0124Q10Q2FQ12Q1<f1O2pB1000pB1124f0f8f7O2pB2125pB212<pB2129pB2127pB2129pB2126pB212<S2PO6O6Q2IQ2LQ1<f7f1Q2EQ1KQ1OQ1SQ1TQ1UQ1WQ1XQ1YQ1\Q1VQ1]Q1NQ2MQ2Nf0f>f<O2pB2125pB212<pB2129pB2127pB2129pB2126pB212<Q2PO6O6Q2HQ1Cf7f6O2f1O2g00\bf7f6f1O3O6i2>2HkpB012>i2?1kpB012?O5S2QO4O3O4Q2=g00]Df4f5O2O6Q28Q27Q1=O2g00]fp,4CE__f4f5Q1KQ1OQ1SQ1TQ1UQ1WQ1XQ1YQ1\Q1VQ1]Q1NQ2MQ2NQ24pB2125pB212<pB2129pB2127pB2129pB2126pB212<Q1KQ1OQ1SQ1TQ1UQ1WQ1XQ1YQ1\Q1VQ1]Q1NQ2MQ2Nf0f<f:O2pB2125pB212<pB2129pB2127pB2129pB2126pB212<O5O6Q2:Q1BQ1FQ2<O1O2g00_Np,4CE__Q2<Q2?Q2@Q15Q2<Q1IO2Q2Bg00a0Q2<Q1=Q1IQ2QQ1KQ1OQ1SQ1TQ1UQ1WQ1XQ1YQ1\Q1VQ1]Q1NQ1^Q1_O1Q1`Q1_O1Q2CQ10O1Q1bQ10O1Q1iQ1dQ10O1Q1eQ1fQ1fQ1gQ1jQ10Q1tQ1mQ1wO4Q1oO7Q1yQ1}pB2121pB2122pB2123Q12Q1=Q1IO2f0pB2125pB212<pB2129pB2127pB2129pB2126pB212<O5O4O3O6Q2:Q1BQ1?Q1BQ27O2O2g00aUQ27Q1KQ1OQ1SQ1TQ1UQ1WQ1XQ1YQ1\Q1VQ1]Q1NQ10Q1^Q1_O1Q1`Q1_O1Q1aQ1bQ10O1Q1cQ1dQ10O1Q1eQ1fQ1fQ1gQ1xQ1vQ1fO1Q1xO8Q1yQ1}pB2121pB2122pB2123pB0124Q10Q11Q20Q15f0Q1IO2O2Q22pB1000pB1124f0Q1CQ1Df;O1Q1Df<O1O2f8O2pB2125pB212<pB2129pB2127pB2129pB2126pB212<O2O6i2@2H0pB212@i2A1HpB212AO4i2B2HspB012Bi2C2HfpB012Ci2D1spB012Di2E1fpB012Ei2F<CEIL_RANGE__pB212Fo").
Qed.
End WithCeiling2.
