(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import SysStep SFModel. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocRep F_malloc_free MallocTree.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MallocKit_AB () := KReplay.lz_vm "##R&I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-C!up+4Init5Logic8eq_ind_rC:!tWq4UnpW!t\&=F_m!sG&ree3sxvI!tZ72eq00I45stdpp9bitvector;definitions2bv00K!x1=N02!sD=8positive!sKI3C!tY@7Z_to_bv!sLA8bv_swrapC56Stdlib6ZArith6BinInt1Z3sub!uH>Z01!wa~c9!s,%Rep2wz!tr=opp!yU86!yU%!s_<6modulo!t#=pow!us@2C3!v}%7tactics<f_equal_helpK!y];1!t@=add!xlG!sh=7div_mod!v/83not!tJ=mul!sC=div!sC<=mod_pos_bou!w5>2lt!|h83and00!s]>e!tHAneg!tH25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!tx29Datatypes:comparison!u'>7!sL%eK!sm;4list02I4!sg&9micr!t_$:ZM!s1';!s|%!|d$00K!sRM4!sR67EnvRing3Pol02!sGC3!sGC1!t]N!ss7=Ring!sU+5Psatz06!sOK4!}N@!t>L2!wf<3nat!sEC1!t5K5!sOK7!vsN2!sRN1!zFB1I!sFA!z:76VarMap1t!w58!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!v{C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x~8!t|35!sJF4K!uHL!tA7!}]'5PExpr!zdF3Op2!~O@!sp&!{u=!v>%!t8J5!sm<6option!yI8!vC37!t;I!v?F!upF5!sIE4!sIE6!z=<8B!uM&!sH6!~2-CZ!sT$Checker_sou!zr?bool!#Ef-!sF81!t@A=!t@0!sR6!}b&4f!|M5!#=t$5False00!#I9~!#I90;swrap32_eq'!#L0r3Lib7ZBridge=!#H2%_mod64!#H8@;bv_unsigned!#GX~!#GX+;wz!t@~!t@,!wB19sxv_range".
Open Scope Z_scope.

(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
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

(* [comment removed for export] *)
Definition agree_on (m m' : word -> option byte) (A n : Z) : Prop :=
  forall a, A <= a < A + n -> m' (wa a) = m (wa a).

(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)

Lemma outside_of_cover : forall (C : Z -> Prop) W a,
  (forall lo hi, In (lo, hi) W -> forall x, lo <= x < hi -> C x) -> ~ C a -> outside W a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction W as [|[lo hi] W IH]; intros a HW HC; cbn; [exact I|]. split.
  - intros Ha. apply HC. apply (HW lo hi); [left; reflexivity| exact Ha].
  - apply IH; [|exact HC]. intros lo' hi' Hin x Hx. apply (HW lo' hi'); [right; exact Hin|exact Hx].
Qed.

(* [comment removed for export] *)
Fixpoint ivs_covered (C : Z -> Prop) (W : list (Z * Z)) : Prop :=
  match W with
  | [] => True
  | (lo, hi) :: W' => (forall x, lo <= x < hi -> C x) /\ ivs_covered C W'
  end.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma negw_word y : Z_to_bv 64 (bv_swrap 32 (0 - bv_unsigned (wz (sxv y)))) = wz (sxv (- y)).
Proof. ltac2:(KReplay.run1z (kr_t_MallocKit_AB ()) [] "#$vHp%1p%2p%3p%4p'2g0000S10g000Np,4CE__O1g002?!s4/3jS11Q!sM$4HS12f1O!s5&66S13g006Pg0073S14g007QS15Q!s%1g0086S16O1O1S17O1S18!s2%9O1S1:O1S1;O1S1<g008[S1=Q1;g009AS1>Q14Q!sN%?g009hS1@g00:ES1Af0O2O2O2g00:cS1BQ12g00<LS1Cf2O1!s$$3i201zpB0120g00<iQ1<Q!t/'=ES1DQ1>Q1?Q1@Q1AQ!s5'f1O2S1Eg00=eS1Fg00>BS1G!uF$!u>&HQ1GQ1:O!sP$IO2O2S1JO2S1KQ1IO2S1LO2!t;$3Q1<f0!tC%!t/+Q!tr&2!sS&MO2O3i211b!tz$1g00>`Q10!t}+O1S1NQ1NQ1L!sk01!tO%O!sn$g00?=S1P!s_%pB1000Q1NO2Q!x2$!u[$Dg00?WS1QQ1JQ1FQ!u?$g00@4S1RQ!s%,!u]&S!s,%T!t5%UO2!sZ+!w]$O2S1VO2Q!s@%0!ud$0Q1Df0!uO&WQ1MO3!wG%!tT/Q1Qf1!s]&!sg7!sL+!w`'W!sK+!sU,IO2!t,=!v<&!t2O!s8,f!t;8!tQ;W!tQ'g00@YS1X!t$?1Q!y_&!s%k:!{R&!s$LS1YO1S1ZO1S1[O2!t^'!s6$\O1S1]O2Q!s@/!s%~Q1\!u#E!s$=S1^!s,%_O1S1`!wi%!u0$!u:,`!|#$A:S1a!xi'`Q1AO3S1bO1S1c!s<'!x|@!s{5!t94S1dQ1Qg00ASS1eQ1`g00B0S1fQ1d!sX+D!s3,O3!}Y%g00BMS1g!s@'g00C4S1h!tT$`O2S1ig00CPS1jg00CkS1k!to2!u%63!u%Jl!t1&mO2Q1hQ1m!sO&!ti+DGS1nQ!sN&!sI$!v\$2S1oQ1j!s7'!tZ@4!tZJp!tZ&qO2Q1kQ1q!t7$!tZ/nS1rQ!sN&Q1b!x$'f!tL?5!tLJs!s|&A!w^-ETS1tQ!sA+b!#3BG6!t?Ju!s|&u!t?'!u?$!s<'!t4C7!t4H!ss,!#4C-Cf8O1!sP9!{t5Cf9!sS4S1v!sB$e!xk$fQ1v!tM+D!s3,!uN,g!s;'Q1i!yL$!{$5Cf:!t56w!y%&xO!z:%x!t%&!t#'nQ!sI&Q!zM<Cf;!t#6y!t#&zO!z&%z!z&0Q1rQ!sI&!y}:Cf<!s|6{!yZ3Q1tQ!s<+!yU8Cf=!so6|!sY&|!y20|!y29Cf>!si&S1}!xj:!sM$?!t81!#5f']!#5f%~O1S2!#;g'!sY$@!t$'21!x`']Q1fQ21!sk$O!x`$!s3+!x`/!s;&Q!#4w%]O2S22!xk1!t0$A!t0+3!sL&4!s\%24!s|&!x[,!sI&!sz$!u'$2S25!xf']!sz,B!sz+6!sz&7O!xV$27!xV4!sI&Q1~!xV-!sl$C!sl+8!sI&!xF0!s<+~!xF-!s_$D!s_+9!sI%29!x6/!s<'!sY/E!wa1!w{+!~V4F!yB2!~V5!x00!sf4G!sf>S2:!xS1:!wH&!xS$!s3'!xS0!s;%Q!xH6!tH4H!tH@;!wo&<O!xk%<!t<&!xk-!sI%Q!x`6!t:4I!t:@=!t:&>O!y'%>!y'5=!xJ3f!t79J!t7@?!s?&!yN1?!t&3!u;:K!t&@@!v+&@!yq0!s<&!s|>L!s|>!sc,!#8}+fM!sW7!#8x4fN!sN2S2A!yd'`!tj$A!t9+D!s3,!yd0!s;%!#8s:fO!t04B!sW$S2CO!yL%C!s|&!yL-!sI%!#8n:fP!sz4D!sz&EO!y4%E!y45!sI%!#8i7fQ!sw4F!sT&!xt1F!sj3!tc-R!sj4G!sT%2G!x\0!s<&!sd2S!ww9!#3Z%fT!sE-!#32,fU!t9&H!~b1H!sP$O!w|%!s3'!w|0!s;%!~b5fV!sx&I!sG$S2JO!wl%J!sl&!wl-!sI%!~:5fW!sj&K!sj&L!w\&L!w\5!sI%!}j2fX!sg&M!sD&!wL1M!sZ3!tC$Y!sZ&N!td&N!w<0!s<&!sT+Z!w6/0f5Q1Pg00F:S2Og00F`S2P!#;I&!vE$eS2QO1!vK+f0!v5$f0!sH&f=Q1PQ2OQ!s]&!|B&ieS2R!s]/8!s]%8!sH&fEQ!s}1@!sF%@!s}'M!sF2H!sF%!xA'fUQ!t-1P!sF%P!t-']!sF2X!sF%X!tp+0!s%Gg00GAS2Sg00GaS2Tg00HMS2Ug00I9S2V!sL$RQ17O1S2Wg00IZS2X!s_%J;S2Y!sG$HO2S2ZQ16Q!s7&GQ!#We/!s%kTO1!s$SS2[O1S2\O1S2]O1S2^O1S2_O2S2`O4O3g00J\S2ag00KHS2b!uQ%L1S2cQ10!uF%g00LZS2d!#Y~$2S2eg00M8S2f!sC%MaS2gQ!s%Rg00N@S2h!ts%iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO2S2yO3S2zQ!uF$Q!uA&eQ!u#$Q2uO2S2{O3S2|!sH'!s?%rO2S2}!s\:oO2S2~O3S30!sH:lO2S31O3S32!s~1iO2S33!s4'gQ!ul$2S34O3!s$,Q2aQ!wF'N_S35!s1%OHS36!yk$]O2S37!sl'hO2S38O3S39!t;&!sX$Q!sS&!z@%5!s%~2]O1!s$aS3!#c8$3;!v9-xO1S3<O2S3=O3!uP1!sM+vO2S3>!sE6{!s:+!z}-Q2dQ!t8%!sf'sO2S3?!t,<pO2S3@!sE<nO2S3AO3!s?4mO2S3B!xB/!xF'38Q2UQ!#3U$2WQ2X!s/$!#38$e!}=&P1S3C!tA'9!yW1!|B$3<O1S3DO1S3EO2S3F!sJ'y!zH,3>O3S3GO3S3HO3!s~%]S3IO2!yu+!zu4gQ3EO1S3JO2S3KO3S3L!sP33=O3S3M!tl'>!sF4?O3S3N!s=4@O3S3O!s]'BQ31!{X8!zy02_O2S3PQ38!w%,!{:/!{=~!{=$!#a9_!s$+2Q3!xl0!wC=!xK&JO1S3QO1S3RO1S3SO2S3TO3S3U!vB'L!y&03DO2S3V!sC'=Q!x_%!tBL3SO1S3WO1S3XO2S3YO3S3Z!sX93RO2S3[O3S3\!t?'!z<+!#6d'!#6K'}!t7'qO2S3]!xaE!#4\+R!s%|!#p;'3^O1S3_!x0D!s$A2!z^95!t=-!s%w!t$$2[O!u?$`!ttD!s$E!#5j'jO2S3a!yU8!zh1!yU&XO1S3bO1S3cO1S3dO1S3eO1S3fO2S3g!xT'Y!s/'\!st1wO2S3hQ2|O3S3i!y34!#5V33fO1S3jO!#<H03bO2S3k!t;,3U!{k<!sp+jO1S3l!sp,!{R2dO2O3S3m!s{'kQ3Y!|fK3lO1S3nO2S3o!#:%2eQ3gO3S3p!u81cO2S3q!tZ:WO2S3rO3S3s!sH:QO2S3tO3S3u!u#'VQ3=!}&H!yW$!{/'B!xgD3nO1S3vO!z:$!x-$x!s~'o!s/'!uS'!uH+!xo,r!s/'TQ3u!tn/!#;i43_!#;i&!#Gu$]O2!#H'/2]O1O2O4S3yO3S3z!#6]Ew!{V%S3{O2S3|!wc6xO3S3}!uH<!sO,qO3S3~!uM,3T!w4:!#Bw17Q!#@B47Q3F!s:3PQ!tn5!#@V&2^O1O2S4!yU+vO2S41!si6qO3!sc&40!{$+!w73!xX;{!~|,!s}%!#8&&!v?+41!vH3!t_&eO2Q3~!xL@^Q!w~$42Q!#A#+!zX/[O2S43!zV%!sE&4!s/'!{18`O2S44!{&$S45!sH044!#?l$46!w9-?!tm03IO!tX/!w|+A!t917!so$!wv$!s]+O3O2!s$'!si7!tQ%3Q3a!x?,~Q3[!si:!s$>!sL&!yt-=!sw'y!s8'@Q2~!xN:!z{+VO3S47!s=4hO3S48!s='!x|%tO2S49!sQ4]!|J6A!s:,!sb%kO2S4:!un$!xw1!ty&t!u33!#>|'3AQ32!sX6!xp+8!#B89!#9X+!te+FO3S4;!sF'!vO-!#9h&!sl+!x&<4!t<$S4<!s=037!w1$!s:'!#51'[!uV33h!tC'{Q49O3S4!#7A/!xr'!x\4Q2SQ2T!x\6!sw,~!w=$O!|o61!$/X$!#6B0!|2$>Q16Q!#UO$!t&-V!t&4!v`'49!u[,]!s/'A!sL4:O3!xY3!vo?4!s{+!wc+!#Dt'!#Jz+{!t532}!t[/30!vg1!vi+!yJ03K!v=/!#8x-!wr/!w[%!yg4!#HH3!}&6G!t`-@!t\0!#5L4!wV%!wK&!#[o'6!#:j$O!#=>344Q3YO!#8W915Q1_O1S4?!#=Z$TO3!sc4KO3S4@!s=3!xB$!sK,?!u%1!sj38!s~6r!s:6!tN$!tq2_!ti%tO!y'=!|f531!t+6A!s:2!#@Q'!uu'!#4C+!#C?+!#L;&!xX+!~i,!{X'!z50{O3!s$9!}Z+!v?-!#EJ'T!s/'!y;4!{1+3N!zz$!sw/!v#+8!uN17!|+$S4A!#5;&!tI&!#8s'Q2UQ4!tW-!xN52y!|m,6!s=-!#=&'S4B!u?-!#B~'!{T+!{9'2{Q3N!u%54!#;^1!#Lj'Y!#D|+!sG9^!#Rv'!u&33aO3S4!t0+:!s/'!#=b'!#6N'KQ47O!wf?!uS0!wc+K!s/'!#Wj33?!s/'O!vB-!ui;!zv4!u'+!y$,!#Hy&3=Q48!tx:!s5$!xG+g00QIQ2TO1O!#ZR$Qi!s4$g00RIS4D!t7$!s+,g00RgS4EQ10f8O2f4Q!s2%<O2O4f2!sQ'!s:$:O2f6g00SES4FQ10O1O4O4f1!sv/!sQ&9O2f5!s2&=!sq$3!sF0;O2f7Q!sl-O4g00Sc!s6$g00TAS4Gg00TeS4H!s;'UPS4Ig00UoS4JQ4Jg00VOS4Kg00VoS4LQ!sQ&Q4IQ!sG$Q!sB$WSS4M!sB:X7S4N!u}%XbS4OQ10!$&[$4Pg00YES4Qg00YlS4R!wM$_O2S4S!t{$ZOS4TO7Q!t&9Q!s}$Q4Sg00ZoS4UQ!t'&]O2S4VO4Q4TO7O7g00[VS4WQ4JO1Q4G!sr9G!u5:\8S4X!sY9!td@Vg00\\S4YQ4P!tY'6S4ZQ!tW+!se>g00]CS4[!sp$!v5$1SO2S4\!uY'[O2S4]O3Q4YQ!sM$g00]fS4^!tJ%!s['!#ZD'!#YB$4_O1O2O3Q4SO3!tc'8Q!v9CL!uuVPQ4Q!tT&2WO2S4`!t>&!s^B`Q!x6,`O2S4a!x6+Q!x1XQ!x+XaQ!x#3b!x#K^IS4!#O/$SQ!wi0Q!wd&a!wd'5Q!wW,`!wW~!wW3!y#'2S4d!w\Id!w\$V!wQd!{dI!vM'c!u/'`O3!vi9!{O+5Q3^!vi'd!vi~!vi33^O2S4e!vdIe!vd~!vd;g00^l!s4$\O2!vcB8!v^%e!zI~!zI45!zI+f!vcIf!vc$!~te!~-I!zC'e!~%A4_!vY%f!vY~!vY46O2S4g!vTIg!vT~!vT=d!#5WA7!vT%g!vT8!uFCYQ!yI+O8!s$9g00_O!sm,KO2g00`1f0f2!$05$`cS4hg00aCS4iO2Q13Q!s6%cf0f2O2Q4iO3dg00b!#@E%f1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!$Zb$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=i2>5__x10!s5$>i2?!s5$!t\%?i2@!s5$!t]%@i2A!s5$!t^%A!uk$!s%G!$1M&:O2S4jQ1hf!$C7&S4kQ1~g00bnS4l!$4w$S4m!$8H+8!$4o%!$8E%f>O2f<!$83-jQ!sx+`!sx%nQ1bQ!ss,o!$>K'f>!#AQ%p!$>;'f?O2S4q!sy/S4r!u$,6!$3O$6!$5x&!ti-!$@N$f>O2!tq2!sy$sf8!tt-4k!s`-}Q1QQ4s!u=3!t?%9!t?%9!$4h&!u5+!u'%4qf;!s~/nQ4r!sG%f<f=!s>'!s+h125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0f8f?f7fFf>fMfbfTfLf[fEfSfZf6f=f5fDf4fKf3fRf2fYf1f`OIi2B7__arith!|8$Bi2C2H0!s2$Ci2D2H5!s2$Di2E3H1!s?%Ei2F3H1!s@%Fi2G3H2!s@%Gi2H3H2!s@%Hi2I2r4!s2$Ii2J2q!s2%Ji2K3H28!s3$Ki2L3H27!s3$Li2M3H26!s3$M!sk'N3H2!s`%Ni2O2r3!s2$Oi2P2q!s2%Pi2Q3H2!s3%Qi2R3H22!s3$Ri2S3H21!s3$S!tr'T3H19!s3$Ti2U2r!sR%Ui2V2q!s2%Vi2W3H1!tr%Wi2X3H1!tr%Xi2Y3H1!tr%Y!s+$Fi2Z3H1!tr%Zi2[2r!t?%[i2\2q!s2%\i2]3H1!tr%]i2^3H1!t:%^i2_3H1!sM%_!s+$Ei2`2H!tq%`i2a2r!v~%ai2b2q!s2%bi2c2H!tp%ci2d2H!to%di2e2H!tn%e!s+$Di2f2H!tm%fi2g1r!s1$gi2h1q!s1$hi2i2H!tj%ii2j2H!ti%ji2k2H!th%k!s+$Ci2l1H!s1$lQ1Og00cKS4t!$s;%!$nR'O6Q1EQ!s>+f!s9&K!s9,Q1JO2O6O8!$p&&!#8j$eAQ1KO1O6!}$$!$oe%!$q\02!t1&2O2Q1BQ12!tD'1O1O3eg00fk!s[$B!sR'1!t%$gU!tI+!s=$g00iG!to/3O6i2m<CEIL_RANGE_!wT%mi2n1ypB012no").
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

(* [comment removed for export] *)
End WithCeiling2.
Ltac unmask64 K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite !Z.land_ones in K by lia; rewrite !Z.mod_small in K by lia).

(* [comment removed for export] *)
Section WithCeiling3. Context {CE__ : Ceiling}.
Lemma meta_word_meta0 : meta_word meta0 = 0. Proof. reflexivity. Qed.
End WithCeiling3.
