(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/MallocKit_A2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)




From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocRep F_malloc_free MallocTree MallocKit_A.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require KStepLite.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_MallocKit_A2 () := "I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWinAceil_window_holdsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWin;ceil_windowC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free3sxvI47Corelib4Init5Logic2eq00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions8bv_swrapC56Stdlib6ZArith6BinInt1Z3subK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep2wzC56Stdlib6ZArith6BinInt1Z3oppC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02C35stdpp7tactics<f_equal_helpK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof04K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr06C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free;swrap32_eq'C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge=Z_to_bv_mod64C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc9MallocRep;wz_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc=F_malloc_free9sxv_range".

Module MallocKit_AB.



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocRep F_malloc_free MallocTree.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
Local Open Scope Z_scope.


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
Lemma meta_slot_put_meta : forall st g mr q, meta_slot st q -> meta_slot (put_meta g mr st) q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. eapply meta_slot_same_areas; [|eassumption]. reflexivity. Qed.
Lemma meta_cells_put_meta : forall st g mr r, meta_cells (put_meta g mr st) r = meta_cells st r. Proof. reflexivity. Qed.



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
Lemma step_seq_eq st :
  step_seq st = if c_seq (ctx st) =? 255
                then upd_ctx (set_seq 1) (upd_ctx (fun c => set_unmap_seq_map ∅ c) st)
                else upd_ctx (set_seq (c_seq (ctx st) + 1)) st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold step_seq. destruct (c_seq (ctx st) =? 255); reflexivity. Qed.

Lemma record_seq_eq sc st :
  record_seq sc st = if sc_in_seq_range sc
                     then upd_ctx (fun c => set_unmap_seq_map (<[sc - 7 := c_seq c]> (c_unmap_seq c)) c) st
                     else st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.

Lemma le1_lit z : 0 <= z < 256 -> le1 (Z_to_bv 64 z) = [b8 z].
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hz. unfold le1, b8. cbn [Z_to_le_bytes]. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned, (bv_wrap_small 64) by (unfold bv_modulus; cbn; lia). reflexivity.
Qed.
Lemma rec_upd_ctx st f q : get_meta_rec (upd_ctx f st) q = get_meta_rec st q. Proof. reflexivity. Qed.
Lemma conc_set_usage st sc v q : conc (set_usage sc v st) q = conc st q. Proof. reflexivity. Qed.
Lemma rec_set_usage st sc v q : get_meta_rec (set_usage sc v st) q = get_meta_rec st q. Proof. reflexivity. Qed.
Lemma oconc_set_usage st sc v q : oconc (set_usage sc v st) q = oconc st q. Proof. destruct q; reflexivity. Qed.
Lemma conc_set_active st sc v q : conc (set_active sc v st) q = conc st q. Proof. reflexivity. Qed.
Lemma rec_set_active st sc v q : get_meta_rec (set_active sc v st) q = get_meta_rec st q. Proof. reflexivity. Qed.
Lemma meta_slot_set_usage st sc v q : meta_slot st q -> meta_slot (set_usage sc v st) q. Proof. intros H; exact H. Qed.
Lemma meta_slot_set_active st sc v q : meta_slot st q -> meta_slot (set_active sc v st) q. Proof. intros H; exact H. Qed.



Definition mw_ok (mr : meta) : Prop :=
  0 <= m_last_idx mr <= 31 /\ 0 <= m_freeable mr <= 1 /\ 0 <= m_sizeclass mr <= 63 /\ 0 <= m_maplen mr < 2^52.

Lemma meta_word_range mr : mw_ok mr -> 0 <= meta_word mr < 2^64.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros (LI & FB & SCR & ML). unfold meta_word. lia. Qed.
Lemma meta_word_last_idx mr : mw_ok mr -> Z.land (meta_word mr) 31 = m_last_idx mr.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (LI & FB & SCR & ML).
  change 31 with (Z.ones 5). rewrite Z.land_ones by lia. unfold meta_word. change (2^5) with 32.
  replace (m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr)
    with (m_last_idx mr + (m_freeable mr + 2 * m_sizeclass mr + 128 * m_maplen mr) * 32) by lia.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.
Lemma meta_word_sc mr : mw_ok mr -> Z.land (Z.shiftr (meta_word mr) 6) 63 = m_sizeclass mr.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (LI & FB & SCR & ML).
  change 63 with (Z.ones 6). rewrite Z.land_ones, Z.shiftr_div_pow2 by lia. unfold meta_word. change (2^6) with 64.
  replace (m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr)
    with ((m_last_idx mr + 32 * m_freeable mr) + (m_sizeclass mr + 64 * m_maplen mr) * 64) by lia.
  rewrite Z.div_add by lia. rewrite Z.div_small by lia.
  replace (0 + (m_sizeclass mr + 64 * m_maplen mr)) with (m_sizeclass mr + m_maplen mr * 64) by lia. rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.
Lemma meta_word_freeable mr : mw_ok mr -> Z.land (meta_word mr) 32 = 32 * m_freeable mr.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (LI & FB & SCR & ML).
  assert (E : 32 = Z.ldiff (Z.ones 6) (Z.ones 5)) by reflexivity. rewrite E at 1. rewrite land_ldiff_distr.
  rewrite Z.land_ones, Z.ldiff_ones_r, Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2^6) with 64. change (2^5) with 32. unfold meta_word.
  replace (m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr)
    with ((m_last_idx mr + 32 * m_freeable mr) + (m_sizeclass mr + 64 * m_maplen mr) * 64) by lia.
  rewrite Z.mod_add, Z.mod_small by lia.
  replace (m_last_idx mr + 32 * m_freeable mr) with (m_last_idx mr + m_freeable mr * 32) by lia.
  rewrite Z.div_add, Z.div_small by lia. lia.
Qed.
Lemma meta_word_maplen mr : mw_ok mr -> Z.shiftr (meta_word mr) 12 = m_maplen mr.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (LI & FB & SCR & ML).
  rewrite Z.shiftr_div_pow2 by lia. unfold meta_word. change (2^12) with 4096.
  replace (m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr)
    with ((m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr) + m_maplen mr * 4096) by lia.
  rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia.
Qed.
Lemma meta_word_lt4096 mr : mw_ok mr -> meta_word mr < 4096 <-> m_maplen mr = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros (LI & FB & SCR & ML). unfold meta_word. lia. Qed.



Lemma negw_word y : Z_to_bv 64 (bv_swrap 32 (0 - bv_unsigned (wz (sxv y)))) = wz (sxv (- y)).
Proof. ltac2:(KReplay.run1 (kr_t_MallocKit_A2 ()) [] "p%1p%2p%3p%4p'2g0000S10g000Np,4CE__O1g0024p,4CE__O1g003TS11Q10g0042S12f1O1Q10g005PS13g005jg006MS14g006kS15Q15Q15Q15Q15Q15g007PS16O1O1S17O1S18O1O1S19O1S1:O1S1;O1S1<g0085S1=Q1;g008[S1>Q14Q19O1S1?g009BS1@g009_S1Af0O2O2O2g00:=S1BQ12g00;VS1Cf2O1O1O1O3i201zpB0120g00<3Q1<Q1=Q1;g00<OS1DQ1>Q1?Q1@Q1AQ1DQ1>Q1?f1O2S1Eg00<oS1Fg00=LS1GQ15Q16O1O1S1HQ1GQ1:O1O2S1IO2O2S1JO2S1KQ1IO2S1LO2Q1<Q13Q1<f0Q1=Q1;Q1DQ1>Q1?Q1Cf2O1O2Q1IO2S1MO2O3i211bpB0121g00=jQ10Q1<Q1=Q1;O1S1NQ1NQ1LQ1DQ1>Q1?Q1Cf1O1O2S1OQ1IO2g00>GS1PQ10Q1<pB1000Q1NO2Q11Q10Q1@Q1Dg00>aS1QQ1JQ1FQ1HQ1Gg00?>S1RQ1RQ1RQ1RQ16O1O1S1SO1O1S1TO1O2S1UO2Q1FQ1HQ1GQ19O1O2S1VO2Q1UO2Q10Q13Q10Q1Df0Q1IO2S1WQ1MO3pB0120Q11Q10Q1@Q1DQ1Qf1Q1UO2Q1VO2Q1UO2Q10Q13Q10Q1DQ1@Q1DQ1QQ1@Q1AQ1WO2Q1UO2Q1VO2Q1UO2Q1IO2Q1MO3pB0120Q11Q10Q1@Q1DQ1QQ1Cf1O1Q1UO2Q1VO2Q1UO2Q10Q13Q10Q1DQ1@Q1DQ1QQ1@Q1AQ1DQ1@Q1DQ1Qf2Q1UO2Q1VO2Q1UO2Q1IO2O2Q1UO2Q1VO2Q1UO2Q1IO2Q1WO3pB0120g00?cS1XQ1@Q1DQ1QQ1@Q1AQ1DQ1@Q1DQ1Qf1Q1GQ15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q1:O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1YO1S1ZO1S1[O2Q1GQ15Q1ZO1S1\O1S1]O2Q1[O2Q1GQ15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q1\O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1^O1O1S1_O1S1`O2O2Q1[O2Q1]O2Q1[O2Q1`O2g00@DS1aQ13Q10Q1`Q1AO3S1bO1S1cQ13Q10Q1@Q1DQ1QQ1@Q1AQ1DQ1@Q1DQ1Qf2Q1[O2Q1]O2Q1[O2Q1`O2O2Q1[O2Q1]O2Q1[O2S1dQ1Qg00@]S1eQ1`g00A:S1fQ1dQ1`O2O2Q1DQ1dQ1`O2O2O3pB1000g00AWS1gQ1dQ1`O2g00B>S1hQ1AQ1`O2S1ig00BZS1jg00C5S1kQ1AQ1DQ1@Q1DQ1QQ1@Q1AQ1DQ1@Q1DQ1Qf3Q1[O2Q1]O2Q1[O2Q1`O2O2Q1[O2Q1]O2Q1[O2S1lQ1`O2S1mO2Q1hQ1mQ1`O2O2pB1000g00CQS1nQ1lQ1`O2Q1hQ1`Q1AO2S1oQ1jQ1hQ1`Q1DQ1@Q1DQ1QQ1@Q1AQ1DQ1@Q1DQ1Qf4Q1[O2Q1]O2Q1[O2Q1`O2O2Q1[O2Q1]O2Q1[O2S1pQ1`O2S1qO2Q1kQ1qQ1AO2O2pB1000g00D8S1rQ1pQ1`O2Q1bQ13Q10Q1fQ1@Q1DQ1QQ1@Q1AQ1DQ1@Q1DQ1Qf5Q1[O2Q1]O2Q1[O2Q1`O2O2Q1[O2Q1]O2Q1[O2S1sQ1`O2Q1AO3pB1000g00D^S1tQ1sQ1`O2Q1bQ13Q10Q1DQ1@Q1DQ1QQ1@Q1AQ1DQ1@Q1DQ1Qf6Q1[O2Q1]O2Q1[O2Q1`O2O2Q1[O2Q1]O2Q1[O2S1uQ1`O2Q1uO3pB1000Q1fQ1uQ1`O2Q10Q1DQ1@Q1DQ1QQ1@Q1AQ1DQ1@Q1DQ1Qf7Q1[O2Q1]O2Q1[O2Q1`O2O2Q1[O2Q1]O2Q1[O2Q1`O2Q10Q1XQ1@Q1DQ1QQ1Cf8O1Q1[O2Q1]O2Q1[O2Q1`O2Q1cQ13Q10Q1@Q1DQ1QQ1Cf9O1Q1[O2Q1]O2Q1[O2S1vQ1QQ1eQ1`Q1fQ1vQ1`O2O2Q1DQ1vQ1`O2O2O3pB1000Q1gQ1vQ1`O2Q1iQ1jQ1kQ1AQ1DQ1@Q1DQ1QQ1Cf:O1Q1[O2Q1]O2Q1[O2S1wQ1`O2S1xO2Q1hQ1xQ1`O2O2pB1000Q1nQ1wQ1`O2Q1oQ1jQ1hQ1`Q1DQ1@Q1DQ1QQ1Cf;O1Q1[O2Q1]O2Q1[O2S1yQ1`O2S1zO2Q1kQ1zQ1AO2O2pB1000Q1rQ1yQ1`O2Q1bQ13Q10Q1fQ1@Q1DQ1QQ1Cf<O1Q1[O2Q1]O2Q1[O2S1{Q1`O2Q1AO3pB1000Q1tQ1{Q1`O2Q1bQ13Q10Q1DQ1@Q1DQ1QQ1Cf=O1Q1[O2Q1]O2Q1[O2S1|Q1`O2Q1|O3pB1000Q1fQ1|Q1`O2Q10Q1DQ1@Q1DQ1QQ1Cf>O1Q1[O2S1}Q1]O2Q1[O2Q1`O2Q10Q1XQ1QQ1Cf?O1Q1[O2Q1]O2Q1aQ13Q10Q1]Q1AO3S1~O1S20Q13Q10Q1QQ1Cf@O1Q1[O2S21Q1QQ1eQ1]Q1fQ21Q1]O2O2Q1DQ21Q1]O2O2O3pB1000Q1gQ21Q1]O2Q1hQ1AQ1]O2S22Q1jQ1kQ1AQ1DQ1QQ1CfAO1Q1[O2S23Q1]O2S24O2Q1hQ24Q1]O2O2pB1000Q1nQ23Q1]O2Q1hQ1]Q1AO2S25Q1jQ1hQ1]Q1DQ1QQ1CfBO1Q1[O2S26Q1]O2S27O2Q1kQ27Q1AO2O2pB1000Q1rQ26Q1]O2Q1~Q13Q10Q1fQ1QQ1CfCO1Q1[O2S28Q1]O2Q1AO3pB1000Q1tQ28Q1]O2Q1~Q13Q10Q1DQ1QQ1CfDO1Q1[O2S29Q1]O2Q29O3pB1000Q1fQ29Q1]O2Q10Q1DQ1QQ1CfEO1Q1[O2Q1]O2Q10Q1XQ1QQ1@Q1AQ1DQ1@Q1DQ1QfFQ1[O2Q1]O2Q1[O2Q1`O2O2Q1[O2Q1]O2Q20Q13Q10Q1QQ1@Q1AQ1DQ1@Q1DQ1QfGQ1[O2Q1]O2Q1[O2Q1`O2O2Q1[O2S2:Q1QQ1eQ1]Q1fQ2:Q1]O2O2Q1DQ2:Q1]O2O2O3pB1000Q1gQ2:Q1]O2Q22Q1jQ1kQ1AQ1DQ1QQ1@Q1AQ1DQ1@Q1DQ1QfHQ1[O2Q1]O2Q1[O2Q1`O2O2Q1[O2S2;Q1]O2S2<O2Q1hQ2<Q1]O2O2pB1000Q1nQ2;Q1]O2Q25Q1jQ1hQ1]Q1DQ1QQ1@Q1AQ1DQ1@Q1DQ1QfIQ1[O2Q1]O2Q1[O2Q1`O2O2Q1[O2S2=Q1]O2S2>O2Q1kQ2>Q1AO2O2pB1000Q1rQ2=Q1]O2Q1~Q13Q10Q1fQ1QQ1@Q1AQ1DQ1@Q1DQ1QfJQ1[O2Q1]O2Q1[O2Q1`O2O2Q1[O2S2?Q1]O2Q1AO3pB1000Q1tQ2?Q1]O2Q1~Q13Q10Q1DQ1QQ1@Q1AQ1DQ1@Q1DQ1QfKQ1[O2Q1]O2Q1[O2Q1`O2O2Q1[O2S2@Q1]O2Q2@O3pB1000Q1fQ2@Q1]O2Q10Q1DQ1QQ1@Q1AQ1DQ1@Q1DQ1QfLQ1[O2Q1]O2Q1[O2Q1`O2O2Q1[O2Q1]O2Q10Q1XQ1@Q1DQ1QfMQ1[O2Q1]O2Q1[O2Q1`O2Q1cQ13Q10Q1@Q1DQ1QfNQ1[O2Q1]O2Q1[O2S2AQ1QQ1eQ1`Q1fQ2AQ1`O2O2Q1DQ2AQ1`O2O2O3pB1000Q1gQ2AQ1`O2Q1iQ1jQ1kQ1AQ1DQ1@Q1DQ1QfOQ1[O2Q1]O2Q1[O2S2BQ1`O2S2CO2Q1hQ2CQ1`O2O2pB1000Q1nQ2BQ1`O2Q1oQ1jQ1hQ1`Q1DQ1@Q1DQ1QfPQ1[O2Q1]O2Q1[O2S2DQ1`O2S2EO2Q1kQ2EQ1AO2O2pB1000Q1rQ2DQ1`O2Q1bQ13Q10Q1fQ1@Q1DQ1QfQQ1[O2Q1]O2Q1[O2S2FQ1`O2Q1AO3pB1000Q1tQ2FQ1`O2Q1bQ13Q10Q1DQ1@Q1DQ1QfRQ1[O2Q1]O2Q1[O2S2GQ1`O2Q2GO3pB1000Q1fQ2GQ1`O2Q10Q1DQ1@Q1DQ1QfSQ1[O2Q1]O2Q1[O2Q1`O2Q10Q1XQ1QfTQ1[O2Q1]O2Q20Q13Q10Q1QfUQ1[O2S2HQ1QQ1eQ1]Q1fQ2HQ1]O2O2Q1DQ2HQ1]O2O2O3pB1000Q1gQ2HQ1]O2Q22Q1jQ1kQ1AQ1DQ1QfVQ1[O2S2IQ1]O2S2JO2Q1hQ2JQ1]O2O2pB1000Q1nQ2IQ1]O2Q25Q1jQ1hQ1]Q1DQ1QfWQ1[O2S2KQ1]O2S2LO2Q1kQ2LQ1AO2O2pB1000Q1rQ2KQ1]O2Q1~Q13Q10Q1fQ1QfXQ1[O2S2MQ1]O2Q1AO3pB1000Q1tQ2MQ1]O2Q1~Q13Q10Q1DQ1QfYQ1[O2S2NQ1]O2Q2NO3pB1000Q1fQ2NQ1]O2Q10Q1DQ1QfZQ1[O2Q1]O2Q10f5Q1Pg00EDS2Og00EjS2PQ1AQ1]O2O2Q22eS2QO1Q1jQ1kQ1Af0O2Q1hf0Q1]O2O2f=Q1PQ2OQ2PQ1AQ1`O2O2Q1ieS2RO1Q1jQ1kQ1Af8O2Q1hf8Q1`O2O2fEQ2QO1Q1jQ1kQ1Af@O2Q1hf@Q1]O2O2fMQ2QO1Q1jQ1kQ1AfHO2Q1hfHQ1]O2O2fUQ2RO1Q1jQ1kQ1AfPO2Q1hfPQ1`O2O2f]Q2RO1Q1jQ1kQ1AfXO2Q1hfXQ1`O2O2Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10g00FKS2Sg00FkS2Tg00GWS2Ug00HCS2VQ10Q1RQ17O1S2Wg00HdS2XQ10g00IES2YQ10Q1HO2S2ZQ16Q2YQ10Q1GQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1TO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2[O1S2\O1S2]O1S2^O1S2_O2S2`O4O3g00IfS2ag00JRS2bQ10g00K;S2cQ10Q2YQ10g00KdS2dQ16O1O2S2eg00LBS2fQ10g00LkS2gQ2gQ2gQ2gQ2gQ2gQ2gQ2gQ2gQ2gQ2gQ2gQ2gQ2gQ2gQ2gQ2gg00MJS2hO1O1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO2S2yO3S2zQ2bQ10Q2cQ10Q2eQ2fQ10Q2uO2S2{O3S2|Q2bQ10Q2fQ10Q2rO2S2}Q2bQ10Q2cQ10Q2eQ2fQ10Q2oO2S2~O3S30Q2bQ10Q2cQ10Q2eQ2fQ10Q2lO2S31O3S32Q2bQ10Q2fQ10Q2iO2S33Q2fQ10Q2gQ2hO1O2S34O3O3O3O3O3O3Q2aQ2bQ10g00MiS35Q10g00NRS36Q10Q1]O2S37Q2fQ10Q2hO2S38O3S39Q2bQ10Q35Q10Q36Q10Q1GQ1RQ15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q2]O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3:O1O2S3;Q2fQ10Q2gQ2xO1S3<O2S3=O3Q2bQ10Q35Q10Q3;Q2fQ10Q2vO2S3>O3Q2bQ10Q35Q10Q3;Q2{O3Q2bQ10Q2cQ10Q2YQ10Q2dQ3:O1O2Q2fQ10Q2sO2S3?O3Q2bQ10Q35Q10Q3;Q2fQ10Q2pO2S3@O3Q2bQ10Q35Q10Q3;Q2fQ10Q2nO2S3AO3Q35Q10Q3;Q2fQ10Q2mO2S3BO3O3O3O3O3O3O3O3Q2aQ38Q2UQ2VQ10Q2WQ2XQ10Q2ZQ16Q2eO4O3g00O;S3CQ2bQ10Q39Q2bQ10Q2fQ10Q2gQ2gQ3<O1S3DO1S3EO2S3FQ2bQ10Q2yQ2cQ10Q2eQ3>O3S3GO3S3HO3O3g00OgS3IO2Q2aQ2bQ10Q2cQ10Q2eQ2fQ10Q2gQ3EO1S3JO2S3KO3S3LQ2bQ10Q2cQ10Q2eQ3=O3S3MQ2bQ10Q3>Q2bQ10Q2cQ10Q2eQ3?O3S3NQ2bQ10Q2cQ10Q2eQ3@O3S3OQ2bQ10Q3BQ31O3O3O3O3O3O3Q2aQ2bQ10Q35Q10Q36Q10Q2_O2S3PQ38O3Q35Q10Q36Q10Q1GQ1RQ1RQ15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q2\O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2Q33O3O3Q2aQ38Q2aQ2bQ10Q2cQ10Q2eQ2fQ10Q2gQ2gQ2gQ3JO1S3QO1S3RO1S3SO2S3TO3S3UQ2bQ10Q3LQ2bQ10Q2fQ10Q3DO2S3VQ2bQ10Q3=Q3HO3O3O3O3Q2aQ38Q2aQ2bQ10Q2cQ10Q2eQ2fQ10Q2gQ2gQ3SO1S3WO1S3XO2S3YO3S3ZQ2bQ10Q2cQ10Q2eQ2fQ10Q3RO2S3[O3S3\Q2bQ10Q3FQ2bQ10Q2zQ2bQ10Q2|Q2bQ10Q2}Q2fQ10Q2qO2S3]O3O3O3O3O3O3Q2aQ2bQ10Q35Q10Q36Q10Q1GQ1RQ15Q1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ1RQ15Q16O1O1S3^O1S3_O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2Q38O3Q35Q10Q36Q10Q1GQ15Q1RQ1RQ15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q1RQ15Q2[O1O1S3`O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2Q2fQ10Q2jO2S3aO3O3Q2aQ38Q2aQ2bQ10Q2fQ10Q2gQ2gQ2gQ2gQ2gQ3XO1S3bO1S3cO1S3dO1S3eO1S3fO2S3gQ2bQ10Q3YQ2bQ10Q3\Q2bQ10Q2fQ10Q2wO2S3hQ2|O3S3iO3O3O3Q2aQ2bQ10Q39Q2bQ10Q2fQ10Q2gQ3fO1S3jO2Q2bQ10Q2fQ10Q3bO2S3kQ2bQ10Q3YQ3UO3O3O3O3Q2aQ38Q2aQ2bQ10Q2fQ10Q2gQ3jO1S3lO2Q2bQ10Q2cQ10Q2eQ2fQ10Q3dO2O3S3mQ2bQ10Q3kQ3YO3O3O3Q2aQ38Q2aQ2bQ10Q2cQ10Q2eQ2fQ10Q2gQ3lO1S3nO2S3oO3Q2bQ10Q2cQ10Q2eQ3gO3S3pQ2bQ10Q2fQ10Q3cO2S3qQ2bQ10Q2cQ10Q2eQ2fQ10Q3WO2S3rO3S3sQ2bQ10Q2cQ10Q2eQ2fQ10Q3QO2S3tO3S3uQ2bQ10Q3VQ3=O3O3O3O3O3O3Q2aQ2bQ10Q35Q10Q36Q10Q1GQ3`O1O2Q38O3Q3BO3Q2aQ38Q2aQ2bQ10Q2fQ10Q2gQ2gQ2gQ3nO1S3vO1O1S3wO2S3xQ2bQ10Q3oQ2bQ10Q3pQ2bQ10Q3qQ2bQ10Q3YQ2bQ10Q3rQ2bQ10Q3TQ3uO3O3O3O3O3O3O3Q2aQ38Q2UQ2VQ10Q3_Q2XQ10Q2YQ10Q1]O2Q16Q2YQ10Q1GQ2]O1O2O4S3yO3S3zQ2aQ2bQ10Q2cQ10Q2eQ2fQ10Q2gQ2gQ2gQ3wO1O1O1S3{O2S3|O3Q2bQ10Q2cQ10Q2eQ3xO3S3}Q2bQ10Q3oQ2bQ10Q3pQ2bQ10Q2cQ10Q2eQ3qO3S3~Q2bQ10Q3rQ3TO3O3O3O3O3O3Q2aQ2bQ10Q39Q2bQ10Q35Q10Q37Q3>O3Q2bQ10Q35Q10Q37Q3FO3Q2bQ10Q35Q10Q3PQ3|O3Q2bQ10Q2cQ10Q2YQ10Q2dQ2^O1O2S40Q2fQ10Q3vO2S41O3Q2bQ10Q35Q10Q3PQ3qO3Q2cQ10Q40Q3YO3O3O3O3O3O3O3Q2aQ38Q2aQ2bQ10Q2fQ10Q2gQ2gQ2gQ3{O1O1O1O2Q2bQ10Q3|Q2bQ10Q3}Q2bQ10Q41Q2bQ10Q3oQ2bQ10Q2fQ10Q3eO2Q3~O3O3O3O3O3O3Q2aQ38Q2UQ2VQ10Q3^Q3yO3S42Q3CQ2bQ10Q35Q10Q36Q10Q1[O2S43Q38O3Q2bQ10Q34Q2bQ10Q3aQ2bQ10Q35Q10Q36Q10Q1`O2S44Q3BO3S45Q2bQ10Q35Q10Q44Q3@O3S46Q35Q10Q37Q3?O3O3O3O3O3O3Q3IO2Q3CQ2bQ10Q39Q2bQ10Q3AQ2bQ10Q35Q10Q37Q3@O3Q3FO3O3O3Q3IO2O3O2O2O2O2O2Q3CQ2bQ10Q39Q2bQ10Q35Q10Q43Q3aO3Q2bQ10Q2~Q3[O3O3O3Q3IO2O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O3O2O2O2Q2aQ2bQ10Q3=Q2bQ10Q2yQ2bQ10Q3@Q2~O3O3O3Q2aQ38Q2aQ2bQ10Q2cQ10Q2eQ3VO3S47Q2bQ10Q2cQ10Q2eQ3hO3S48Q2bQ10Q2fQ10Q2tO2S49Q2bQ10Q2cQ10Q2eQ3]O3Q2bQ10Q2cQ10Q2eQ3AO3Q2bQ10Q2fQ10Q2kO2S4:Q3aO3O3O3O3O3O3Q2aQ2bQ10Q3tQ2bQ10Q2yQ2bQ10Q2|Q2bQ10Q3AQ32O3O3O3O3Q2aQ2bQ10Q34Q2bQ10Q38Q33O3O3Q2aQ38Q2aQ2bQ10Q3\Q2bQ10Q2cQ10Q2eQ3FO3S4;Q2bQ10Q3=Q2bQ10Q2yQ3iO3O3O3O3Q2aQ38Q3CQ2bQ10Q39Q2bQ10Q35Q10Q44Q33O3S4<Q2bQ10Q35Q10Q37Q2~O3Q2bQ10Q3rQ2bQ10Q3[Q2bQ10Q3tQ2bQ10Q3hQ2bQ10Q2{Q49O3S4=O3O3O3O3O3O3O3Q3IO2O2O2O2O2O2O2O2O2O3Q2SQ2TQ2aQ2bQ10Q3=Q2bQ10Q3hQ2bQ10Q2~Q3AO3O3O3Q2aQ38Q2UQ2VQ10Q1RQ16O1Q2XQ10Q2YQ10Q1`O2S4>Q16Q2`O4O3Q2aQ2bQ10Q3VQ2bQ10Q3hQ2bQ10Q2cQ10Q2eQ49O3Q2bQ10Q3]Q2bQ10Q3AQ2bQ10Q2cQ10Q2eQ4:O3Q3aO3O3O3O3O3O3Q3CQ2bQ10Q39Q2bQ10Q35Q10Q44Q34O3Q2bQ10Q4;Q2bQ10Q2zQ2bQ10Q3>Q2bQ10Q2{Q2bQ10Q2cQ10Q2eQ2}O3Q2bQ10Q3]Q30O3O3O3O3O3O3O3O3Q3IO2O2Q2aQ2bQ10Q34Q3KO3Q2aQ38Q2UQ3zQ2aQ2bQ10Q3[Q2bQ10Q3tQ4=O3O3Q2aQ38Q2aQ2bQ10Q3UQ2bQ10Q3LQ2bQ10Q3=Q2bQ10Q2yQ2bQ10Q3GQ2bQ10Q3]Q3@O3O3O3O3O3O3Q2aQ38Q2UQ2VQ10Q3^Q2XQ10Q4>Q16Q2YQ10Q1GQ16O1O2O4O3Q2aQ2bQ10Q35Q10Q44Q3YO3Q2bQ10Q2cQ10Q2YQ10Q2dQ15Q1_O1S4?O1O2Q3TO3Q2bQ10Q35Q10Q44Q3KO3S4@Q2bQ10Q35Q10Q44Q49O3Q35Q10Q44Q3?O3O3O3O3O3Q2aQ2bQ10Q35Q10Q44Q38O3Q2bQ10Q35Q10Q44Q3rO3Q2bQ10Q35Q10Q44Q3TO3Q2cQ10Q2YQ10Q2dQ1_O1O2Q3tO3O3O3O3Q3CQ2bQ10Q39Q2bQ10Q4<Q2bQ10Q35Q10Q37Q31O3Q2bQ10Q35Q10Q44Q3AO3Q2bQ10Q35Q10Q36Q10Q1GQ4?O1O2Q3]O3Q2bQ10Q3mQ2bQ10Q3ZQ2bQ10Q3[Q2bQ10Q4;Q2bQ10Q3VQ2bQ10Q2zQ2bQ10Q3>Q2{O3O3O3O3O3O3O3O3O3O3O3O3Q3IO2O2O2Q2aQ2bQ10Q3kQ2bQ10Q3TQ2bQ10Q3LQ2bQ10Q3=Q2bQ10Q3>Q2bQ10Q3NQ2}O3O3O3O3O3O3Q3CQ2bQ10Q38Q2bQ10Q35Q10Q37Q34O3S4AQ33O3O3Q3IO2O2O3O2O2O2O2Q2UQ42Q2aQ2bQ10Q4@Q2bQ10Q35Q10Q44Q2yO3Q2bQ10Q46Q35Q10Q44Q2~O3O3O3O3S4BQ2aQ2bQ10Q3YQ2bQ10Q3UQ2bQ10Q3GQ2bQ10Q2{Q3NO3O3O3O3Q3CQ2bQ10Q4AQ2bQ10Q35Q10Q36Q10Q1GQ1YO1O2Q38O3Q2bQ10Q35Q10Q36Q10Q1GQ1^O1O2Q33O3Q2bQ10Q35Q10Q44Q3aO3S4CQ2bQ10Q4:Q2bQ10Q45Q2bQ10Q3tQ2bQ10Q3KQ47O3O3O3O3O3O3O3O3Q3IO2O2O2Q2aQ4BQ2aQ2bQ10Q3TQ2bQ10Q3KQ2bQ10Q3MQ2bQ10Q3>Q2bQ10Q3?Q2bQ10Q3OQ2~O3O3O3O3O3O3Q3CQ2bQ10Q4AQ2bQ10Q39Q2bQ10Q4<Q2bQ10Q4CQ2bQ10Q3kQ2bQ10Q3sQ2bQ10Q3=Q48O3O3O3O3O3O3O3Q3IO2O2O2O3O3O2O2O3O2O2g00PSQ2TO1O3O3g00Q3Q2TO1g00QSS4DQ10Q4DQ10Q4DQ10g00R1S4EQ10f8O2f4Q4EQ10f<O2O4f2Q4DQ10Q4EQ10f:O2f6g00ROS4FQ10O1O4O4f1Q4DQ10Q4DQ10Q4EQ10f9O2f5Q4EQ10f=O2O4f3Q4DQ10Q4EQ10f;O2f7Q4FQ10O1O4O4O4g00RmQ10O1g00SKS4Gg00SoS4HQ10O1g00TZS4Ig00U9S4JQ4Jg00UYS4Kg00V9S4LQ4HQ10O1Q4IQ4JQ4JQ4Kg00V]S4MQ4HQ10O1Q4IQ4JQ4JQ4Kg00WAS4NQ10g00WlS4OQ10Q1AO2S4Pg00XOS4Qg00Y6S4RQ10Q3_O2S4SO4g00YYS4TO7Q4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4Sg00Z9S4UQ4OQ10Q1]O2S4VO4Q4TO7O7g00Z`S4WQ4JO1Q4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4GQ4HQ10O1Q4IQ4JQ4JQ4Kg00[BS4XQ4HQ10O1Q4IQ4JQ4JQ4KQ4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4Vg00[fS4YQ4PO4Q4TO7O6S4ZQ4WQ4JO1Q4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10g00\MS4[Q10Q4RQ10Q1SO2S4\Q4OQ10Q1[O2S4]O3Q4YQ4[Q10g00]0S4^Q10Q4VQ4RQ10Q1RQ15Q1RQ16O1O1S4_O1O2O3Q4SO3O4Q4TO7O8Q4WQ4JO1Q4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4LQ4HQ10O1Q4IQ4JQ4JQ4KQ4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4PQ4QQ4RQ10Q2WO2S4`O4Q4TO7Q4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4`Q4UQ4OQ10Q1`O2S4aO4Q4TO7O7Q4WQ4JO1Q4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4XQ4HQ10O1Q4IQ4JQ4JQ4KQ4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4aQ4YQ4PO4Q4TO7O6S4bQ4WQ4JO1Q4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10g00]SS4cQ10Q4SQ4]O3Q4YQ4[Q10Q4^Q10Q4aQ4RQ10Q15Q4_O1O2O3Q4`O3O4Q4TO7O8Q4WQ4JO1Q4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4LQ4HQ10O1Q4IQ4JQ4JQ4KQ4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4PQ4QQ4RQ10Q1RQ16O1O2S4dO4Q4TO7Q4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4dQ4UQ4VO4Q4TO7O7Q4WQ4JO1Q4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4ZQ4WQ4JO1Q4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4[Q10Q4cQ10Q4PQ4`O3Q4]O3Q4YQ4[Q10Q4^Q10Q4VQ4RQ10Q15Q3^O1O2O3Q4dO3O4Q4TO7O8Q4WQ4JO1Q4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4LQ4HQ10O1Q4IQ4JQ4JQ4KQ4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4PQ4QQ4RQ10Q3^O2S4eO4Q4TO7Q4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4eQ4UQ4VO4Q4TO7O7Q4WQ4JO1Q4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4ZQ4WQ4JO1Q4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4[Q10g00^6Q10Q4\O2Q4]O3Q4YQ4[Q10Q4^Q10Q4VQ4RQ10Q18O2O3Q4eO3O4Q4TO7O8Q4WQ4JO1Q4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4LQ4HQ10O1Q4IQ4JQ4JQ4KQ4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4PQ4QQ4RQ10Q15Q16O1O2S4fO4Q4TO7Q4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4fQ4UQ4aO4Q4TO7O7Q4WQ4JO1Q4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4bQ4WQ4JO1Q4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4cQ10Q4eQ4]O3Q4YQ4[Q10Q4^Q10Q4aQ4RQ10Q4_O2O3Q4fO3O4Q4TO7O8Q4WQ4JO1Q4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4LQ4HQ10O1Q4IQ4JQ4JQ4KQ4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4PQ4QQ4RQ10Q16O2S4gO4Q4TO7Q4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4gQ4UQ4aO4Q4TO7O7Q4WQ4JO1Q4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4GQ4HQ10O1Q4IQ4JQ4JQ4KQ4bQ4WQ4JO1Q4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4cQ10Q4dQ4]O3Q4YQ4[Q10Q4^Q10Q4aQ4RQ10Q17O2O3Q4gO3O4Q4TO7O8Q4WQ4JO1Q4MQ4HQ10O1Q4IQ4JQ4JQ4KQ4NQ10Q4gQ4YQ4fO4Q4TO7O8O8O8O8O8O8O8O8O8O8O8O8g00^YQ4HQ10O1Q4KO2g00_;f0f2Q1Pg00_mS4hg00`MS4iO2Q13Q4hg00`mf0f2O2Q4iO3dg00aYQ10Q1Af1O3O4i224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125i264__x2pB0126i274__x3pB0127i284__x4pB0128i294__x5pB0129i2:4__x6pB012:i2;4__x7pB012;i2<4__x8pB012<i2=4__x9pB012=i2>5__x10pB012>i2?5__x11pB012?i2@5__x12pB012@i2A5__x13pB012AQ10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q1jQ1kQ1Af:O2S4jQ1hf:Q1]O2O2S4kQ1~g00b8S4lpB1000S4mQ13Q10Q1Qf8Q1[O2Q1QQ1eQ1]f>O2f<O2O3pB1000Q1jQ4jQ1hf:Q1`O2O2S4nQ1bQ4lpB1000S4oQ13Q10Q1@f>Q1[O2S4pQ1QQ1eQ1`f?O2S4qf<O2O3pB1000S4rQ1jQ1kQ1Af6O2Q1hf6Q1]O2O2Q4mQ13Q10Q1QQ1@Q1Af>O2Q1[O2Q1QQ1eQ1]f?O2S4sf8O2O3pB1000Q4kQ4mQ13Q10Q1}Q1QQ4sf<O2O3pB1000Q1jQ1kQ1Af9O2Q1hf9Q1`O2O2Q4oQ13Q10Q4pQ1QQ4qf;O2O3pB1000Q4nQ4rQ13Q10f<f=O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB1128pB1129pB112:pB112;pB112<pB112=pB112>pB112?pB112@pB112Af0f8f?f7fFf>fMfbfTfLf[fEfSfZf6f=f5fDf4fKf3fRf2fYf1f`OIi2B7__arithpB212Bi2C2H0pB212Ci2D2H5pB212Di2E3H10pB212Ei2F3H15pB212Fi2G3H20pB212Gi2H3H25pB212Hi2I2r4pB212Ii2J2q4pB212Ji2K3H28pB212Ki2L3H27pB212Li2M3H26pB212MpB212Hi2N3H24pB212Ni2O2r3pB212Oi2P2q3pB212Pi2Q3H23pB212Qi2R3H22pB212Ri2S3H21pB212SpB212Gi2T3H19pB212Ti2U2r2pB212Ui2V2q2pB212Vi2W3H18pB212Wi2X3H17pB212Xi2Y3H16pB212YpB212Fi2Z3H14pB212Zi2[2r1pB212[i2\2q1pB212\i2]3H13pB212]i2^3H12pB212^i2_3H11pB212_pB212Ei2`2H9pB212`i2a2r0pB212ai2b2q0pB212bi2c2H8pB212ci2d2H7pB212di2e2H6pB212epB212Di2f2H4pB212fi2g1rpB212gi2h1qpB212hi2i2H3pB212ii2j2H2pB212ji2k2H1pB212kpB212Ci2l1HpB212lQ1Og00bUS4tp,4CE__Q1Cf1O1O2O6Q1EQ4tp,4CE__f1O2O6Q1KQ4tp,4CE__Q1JO2O6O8Q1=Q1;Q1KO2g00d;Q1KO1O6Q13Q1<Q1=Q1;Q1>Q1?Q1@Q1AQ12f1O1O2O2O2Q1BQ12Q1Cf1O1O1O1O3eg00eZQ1;Q1BQ12f1O1O1O2g00fDp,4CE__Q12f1O1g00gfp,4CE__f1O2O3O6i2m<CEIL_RANGE__pB212mi2n1ypB012no").
Qed.

Lemma land_neg_pow2 f k : 0 <= f -> 0 <= k -> Z.land f (- 2 ^ k) = Z.ldiff f (2 ^ k - 1).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf Hk. replace (- 2 ^ k) with (Z.lnot (2 ^ k - 1)) by (unfold Z.lnot; lia).
  rewrite <- Z.ldiff_land. reflexivity.
Qed.

Lemma ldiff_le f a : 0 <= f -> 0 <= a -> Z.ldiff f a <= f.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf Ha.
  assert (E : f = Z.lor (Z.ldiff f a) (Z.land f a)).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.lor_spec, Z.ldiff_spec, Z.land_spec. destruct (Z.testbit f i), (Z.testbit a i); reflexivity. }
  assert (D : Z.land (Z.ldiff f a) (Z.land f a) = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.ldiff_spec, Z.land_spec, Z.bits_0. destruct (Z.testbit f i), (Z.testbit a i); reflexivity. }
  pose proof (Z.add_lor_land (Z.ldiff f a) (Z.land f a)) as S. rewrite D, <- E in S.
  pose proof (Z.land_nonneg f a). pose proof (Z.ldiff_nonneg f a). lia.
Qed.

Lemma land_upper f a : 0 <= f -> 0 <= a -> 0 <= Z.land f a <= f.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf Ha. split; [apply Z.land_nonneg; lia|].
  assert (E : f = Z.lor (Z.ldiff f a) (Z.land f a)).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.lor_spec, Z.ldiff_spec, Z.land_spec. destruct (Z.testbit f i), (Z.testbit a i); reflexivity. }
  assert (D : Z.land (Z.ldiff f a) (Z.land f a) = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.ldiff_spec, Z.land_spec, Z.bits_0. destruct (Z.testbit f i), (Z.testbit a i); reflexivity. }
  pose proof (Z.add_lor_land (Z.ldiff f a) (Z.land f a)) as S. rewrite D, <- E in S.
  pose proof (Z.land_nonneg f a). pose proof (Z.ldiff_nonneg f a). lia.
Qed.

Lemma le4_sxv v : 0 <= v < 2^32 -> le4 (Z_to_bv 64 (sxv v)) = le4 (wz v).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hv. apply le4_congr. pose proof (sxv_range v). rewrite unsigned_lit by lia. rewrite wz_unsigned by lia.
  rewrite sxv_mod32. reflexivity.
Qed.

Lemma sllw1_word i : 0 <= i < 32 -> Z_to_bv 64 (bv_swrap 32 (Z.shiftl 1 (i mod 32))) = wz (sxv (2 ^ i)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hi. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l.
  unfold wz, sxv. rewrite Z_to_bv_mod64. reflexivity.
Qed.

Lemma lor_sxv_zero f a : 0 <= f < 2^32 -> 0 <= a < 2^32 ->
  (Z.lor (sxv f) (sxv a) = 0 <-> Z.lor f a = 0).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf Ha. pose proof (sxv_range f). pose proof (sxv_range a).
  rewrite !Z.lor_eq_0_iff. rewrite !sxv_zero by lia. tauto.
Qed.


End WithCeiling2.
Ltac unmask64 K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite !Z.land_ones in K by lia; rewrite !Z.mod_small in K by lia).


Section WithCeiling3. Context {CE__ : Ceiling}.
Lemma meta_word_meta0 : meta_word meta0 = 0. Proof. reflexivity. Qed.
End WithCeiling3.
End MallocKit_AB.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc.MallocKit_A2.MallocKit_AB.
Import ListNotations.
Open Scope Z_scope.



From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Section PEXT.
Variables (st st' : mstate) (P : N -> Prop).
Hypothesis HP : ptrs_in P st.
Hypothesis Hconc : forall q, P (fst q) -> conc st' q = conc st q.
Hypothesis Hctx : ctx st' = ctx st.
Hypothesis Hmetas : s_metas st' = s_metas st.
End PEXT.




Definition agree_on (m m' : mem) (A n : Z) : Prop :=
  forall a, A <= a < A + n -> m' (wa a) = m (wa a).

Lemma agree_on_sub m m' A n A' n' : agree_on m m' A n -> A <= A' -> A' + n' <= A + n -> agree_on m m' A' n'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros AG H1 H2 a Ha. apply AG. lia. Qed.




Lemma mmap_len_round_up l : mmap_len l = round_up_pg l.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold mmap_len. symmetry. apply KStepLite.round_up_pg_eq. Qed.

Lemma cell_read_shadow0 o : cell_read shadow0 o = Known 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold cell_read, shadow0. cbn. rewrite !lookup_empty. reflexivity. Qed.

Section NEWREGION.
Variables (st : mstate) (m m' : mem) (x len : Z) (k : rkind).
Let rid := s_next_rid st.
Let L := round_up_pg len.
Let r0 := mkRegion k x len.
Let st' := fst (new_region k x len st).
Hypothesis PT : ptrs_in (fun r => r <> rid) st.
Hypothesis FRr : (s_regions st) !! rid = None.
Hypothesis FRs : (s_shadow st) !! rid = None.
Hypothesis X0 : 0 < x.
Hypothesis XA : x mod 4096 = 0.
Hypothesis LEN : 0 <= len.
Hypothesis XC : x + L <= alloc_ceiling.
Hypothesis RF : ranges_free (live_ranges st) x L = true.

Hypothesis AG : forall a, 0 <= a < 2^64 -> (a < x \/ x + L <= a) -> m' (wa a) = m (wa a).
Hypothesis ZF : k = RKGroup -> forall a, x <= a < x + L -> m' (wa a) = Some (b8 0).

Lemma nr_regions : s_regions st' = <[rid := r0]> (s_regions st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.
Lemma nr_lookup_new : (s_regions st') !! rid = Some r0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite nr_regions. apply lookup_insert_eq. Qed.
Lemma nr_lookup_old q : q <> rid -> (s_regions st') !! q = (s_regions st) !! q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. rewrite nr_regions. rewrite lookup_insert_ne by congruence. reflexivity. Qed.
Lemma nr_conc q : fst q <> rid -> conc st' q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold conc, get_region. rewrite nr_lookup_old by assumption. reflexivity. Qed.

Lemma ptrs_in_new_region (P : N -> Prop) : ptrs_in P st -> ptrs_in P st'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. exact H. Qed.
End NEWREGION.



Section DROPREGION.
Variables (st : mstate) (m m' : mem) (rid : N) (r : region).
Let st' := drop_region rid st.
Hypothesis Hr : (s_regions st) !! rid = Some r.
Hypothesis PT : ptrs_in (fun q => q <> rid) st.
End DROPREGION.
Lemma ptrs_in_upd_ctx_scalar P st f :
  (forall c, c_free_meta_head (f c) = c_free_meta_head c) -> (forall c, c_avail_meta (f c) = c_avail_meta c) ->
  (forall c, c_meta_area_head (f c) = c_meta_area_head c) -> (forall c, c_meta_area_tail (f c) = c_meta_area_tail c) ->
  (forall c, c_avail_meta_areas (f c) = c_avail_meta_areas c) -> (forall c, c_active (f c) = c_active c) ->
  (forall c, c_brk (f c) = c_brk c) ->
  ptrs_in P st -> ptrs_in P (upd_ctx f st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros E1 E2 E3 E4 E5 E6 E7 (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
  unfold ptrs_in, ctx, active in *. cbn [s_ctx upd_ctx s_metas s_areas s_groups] in *.
  rewrite E1, E2, E3, E4, E5, E6, E7.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
  split; [exact H6|]. split; [exact H7|]. split; [|split; [exact H9| exact H10]].
  intros g. exact (H8 g).
Qed.
Lemma ptrs_in_step_seq P st : ptrs_in P st -> ptrs_in P (step_seq st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. unfold step_seq. destruct (c_seq (ctx st) =? 255); (apply ptrs_in_upd_ctx_scalar; [..|exact H]; reflexivity). Qed.
Lemma ptrs_in_put_meta P st g mr :
  optr_in P (m_prev mr) -> optr_in P (m_next mr) -> optr_in P (m_mem mr) ->
  ptrs_in P st -> ptrs_in P (put_meta g mr st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Q1 Q2 Q3 (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
  unfold ptrs_in, ctx, active in *. cbn [s_ctx put_meta set_metas s_metas s_areas s_groups] in *.
  split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|].
  split; [|auto]. intros g'. unfold get_meta_rec. cbn [s_metas put_meta set_metas].
  destruct (decide (g' = g)) as [->|NE].
  - rewrite lookup_insert_eq. cbn. auto.
  - rewrite lookup_insert_ne by congruence. apply H8.
Qed.
End WithCeiling0.
