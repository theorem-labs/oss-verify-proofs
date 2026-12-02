(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate MokStepF2 to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Spec/EKPlace.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import AcctCore ExecF ITreeAU2 MmXfer NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require MainExport.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanQTotM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require AsanPlanSound.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require AsanPlan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.MokA Require HighWaterA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.MokA Require HwFaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require RSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require MainEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_j2pBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_j2pMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require AsanTopDefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require MokA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require MokInvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require MokKernA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require MokInvXA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require MokStepB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require MokStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require Import MokInvA MokKernA MokInvXA MokStepB MokStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require MokA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require StepB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma fold_add_c2 : forall (l : list Z) c, fold_right Z.add c l = fold_right Z.add 0 l + c.
Proof. induction l as [|x l IH]; intros c; cbn [fold_right]; [lia| rewrite IH; lia]. Qed.

Lemma fold_add_perm2 : forall (l l' : list Z), Permutation l l' -> fold_right Z.add 0 l = fold_right Z.add 0 l'.
Proof. intros l l' H. induction H; cbn [fold_right]; lia. Qed.

Lemma bv_eqb_lit_neq : forall x y, 0 <= x < 2 ^ 64 -> 0 <= y < 2 ^ 64 -> x <> y -> bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 y) = false.
Proof. intros x y Hx Hy Ne. unfold bv_eqb. rewrite !unsigned_lit by lia. apply Z.eqb_neq. exact Ne. Qed.

Lemma seps_filter : forall f l, APS.seps l -> APS.seps (List.filter f l).
Proof.
  intros f l H. induction H as [|p l Hp Hl IH]; [constructor|]. cbn [List.filter].
  destruct (f p); [constructor; [| exact IH]|exact IH].
  apply Forall_forall. intros q Hq. apply filter_In in Hq as [Hq _]. exact (proj1 (Forall_forall _ _) Hp q Hq).
Qed.

Lemma live_bytes_filter_le : forall f l, live_bytes (List.filter f l) <= live_bytes l.
Proof.
  intros f l. rewrite !BA.live_bytes_sum_count. induction l as [|e l IH]; cbn [List.filter BA.sum_count]; [lia|].
  pose proof (mk_iv_count_nonneg (fun _ => true) e). destruct (f e); cbn [BA.sum_count]; lia.
Qed.

Lemma iv_sub_disj : forall (a sz : word) lo hi, lo <= hi ->
  (bv_unsigned a + bv_unsigned sz <= lo \/ hi <= bv_unsigned a) ->
  (length (iv_subtract a sz lo hi) <= 1)%nat /\ live_bytes (iv_subtract a sz lo hi) <= bv_unsigned sz.
Proof.
  intros a sz lo hi Hlh Hd. pose proof (bv_unsigned_in_range 64 a) as Ra. pose proof (bv_unsigned_in_range 64 sz) as Rs.
  unfold bv_modulus in Ra, Rs. unfold iv_subtract. cbv zeta.
  destruct (Z.ltb_spec (bv_unsigned a) lo); destruct (Z.ltb_spec hi (bv_unsigned a + bv_unsigned sz));
    cbn [app length live_bytes]; try (rewrite unsigned_lit by lia); lia.
Qed.

Lemma msub_disj : forall l lo hi, lo <= hi ->
  (forall q, In q l -> bv_unsigned (fst q) + bv_unsigned (snd q) <= lo \/ hi <= bv_unsigned (fst q)) ->
  (length (maps_subtract l lo hi) <= length l)%nat /\ live_bytes (maps_subtract l lo hi) <= live_bytes l.
Proof.
  induction l as [|[a sz] l IH]; intros lo hi Hlh Hd; [cbn; lia|].
  cbn [maps_subtract]. rewrite length_app, BA.live_bytes_app.
  destruct (iv_sub_disj a sz lo hi Hlh (Hd (a, sz) (or_introl eq_refl))) as [L1 B1].
  destruct (IH lo hi Hlh (fun q Hq => Hd q (or_intror Hq))) as [L2 B2].
  cbn [length live_bytes]. lia.
Qed.

Lemma msub_c : forall l mb ms, APS.seps l -> In (Z_to_bv 64 mb, Z_to_bv 64 ms) l -> 0 <= mb -> 0 < ms -> mb + ms < 2 ^ 64 ->
  (length (maps_subtract l mb (mb + ms)) + 1 <= length l)%nat /\ live_bytes (maps_subtract l mb (mb + ms)) + ms <= live_bytes l.
Proof.
  intros l mb ms Hs. revert mb ms. induction Hs as [|p l Hp Hl IH]; intros mb ms Hin H0 H1 H2; [destruct Hin|].
  assert (Um : bv_unsigned (Z_to_bv 64 mb) = mb) by (apply unsigned_lit; lia).
  assert (Us : bv_unsigned (Z_to_bv 64 ms) = ms) by (apply unsigned_lit; lia).
  destruct p as [a sz]. cbn [maps_subtract]. rewrite length_app, BA.live_bytes_app. cbn [length live_bytes].
  destruct Hin as [E|Hin].
  - injection E as -> ->.
    assert (E0 : iv_subtract (Z_to_bv 64 mb) (Z_to_bv 64 ms) mb (mb + ms) = []).
    { unfold iv_subtract. cbv zeta. rewrite Um, Us. rewrite (proj2 (Z.ltb_ge mb mb)) by lia.
      rewrite (proj2 (Z.ltb_ge (mb + ms) (mb + ms))) by lia. reflexivity. }
    rewrite E0. cbn [length live_bytes app]. rewrite ?Us.
    assert (D : forall q, In q l -> bv_unsigned (fst q) + bv_unsigned (snd q) <= mb \/ mb + ms <= bv_unsigned (fst q)).
    { intros q Hq. pose proof (proj1 (Forall_forall _ _) Hp q Hq) as Dq. unfold APS.iv_disjoint in Dq. cbn [fst snd] in Dq.
      rewrite Um, Us in Dq. lia. }
    destruct (msub_disj l mb (mb + ms) ltac:(lia) D) as [L B]. lia.
  - destruct (IH mb ms Hin H0 H1 H2) as [L B].
    pose proof (proj1 (Forall_forall _ _) Hp _ Hin) as Dq. unfold APS.iv_disjoint in Dq. cbn [fst snd] in Dq.
    rewrite Um, Us in Dq.
    destruct (iv_sub_disj a sz mb (mb + ms) ltac:(lia) ltac:(lia)) as [L1 B1]. lia.
Qed.

Lemma keep_msub : forall l lo hi (b s : word), In (b, s) l -> lo <= hi ->
  ((bv_unsigned b + bv_unsigned s <= lo /\ bv_unsigned b < lo) \/ (hi <= bv_unsigned b /\ hi < bv_unsigned b + bv_unsigned s)) ->
  In (b, s) (maps_subtract l lo hi).
Proof.
  induction l as [|[a sz] l IH]; intros lo hi b s Hin Hlh Hd; [destruct Hin|].
  cbn [maps_subtract]. apply in_or_app. destruct Hin as [E|Hin]; [left| right; exact (IH lo hi b s Hin Hlh Hd)].
  injection E as -> ->. pose proof (bv_unsigned_in_range 64 b) as Rb. pose proof (bv_unsigned_in_range 64 s) as Rs.
  unfold bv_modulus in Rb, Rs. unfold iv_subtract. cbv zeta. apply in_or_app.
  destruct Hd as [[Hd1 Hd2]|[Hd1 Hd2]].
  - left. rewrite (proj2 (Z.ltb_lt (bv_unsigned b) lo) Hd2). left.
    rewrite Z.min_l by lia. rewrite Z_to_bv_bv_unsigned. reflexivity.
  - right. rewrite (proj2 (Z.ltb_lt hi (bv_unsigned b + bv_unsigned s)) Hd2). left.
    rewrite Z.max_l by lia. replace (bv_unsigned b + bv_unsigned s - bv_unsigned b) with (bv_unsigned s) by lia.
    rewrite !Z_to_bv_bv_unsigned. reflexivity.
Qed.

Lemma seps_iv_sub : forall (a sz : word) lo hi, BA.iv_wf (a, sz) -> lo <= hi -> APS.seps (iv_subtract a sz lo hi).
Proof.
  intros a sz lo hi Hwf Hlh. unfold BA.iv_wf, BA.B, BA.S in Hwf. cbn [fst snd] in Hwf.
  pose proof (bv_unsigned_in_range 64 a) as Ra. pose proof (bv_unsigned_in_range 64 sz) as Rs. unfold bv_modulus in Ra, Rs.
  unfold iv_subtract. cbv zeta.
  destruct (Z.ltb_spec (bv_unsigned a) lo); destruct (Z.ltb_spec hi (bv_unsigned a + bv_unsigned sz)); cbn [app].
  - constructor; [| constructor; [constructor| constructor]].
    constructor; [| constructor].
    unfold APS.iv_disjoint. cbn [fst snd]. rewrite !unsigned_lit by lia. left. lia.
  - constructor; [constructor| constructor].
  - constructor; [constructor| constructor].
  - constructor.
Qed.

Lemma seps_app_r11 : forall l1 l2, APS.seps l1 -> APS.seps l2 ->
  (forall x y, In x l1 -> In y l2 -> APS.iv_disjoint x y) -> APS.seps (l1 ++ l2).
Proof.
  intros l1 l2 H1. induction H1 as [|p l Hp Hl IH]; intros H2 H; [exact H2|].
  cbn [app]. constructor.
  - apply Forall_app. split; [exact Hp|]. apply Forall_forall. intros y Hy. exact (H p y (or_introl eq_refl) Hy).
  - apply IH; [exact H2|]. intros x y Hx Hy. exact (H x y (or_intror Hx) Hy).
Qed.

Lemma seps_msub : forall l lo hi, BA.ivs_wf l -> lo <= hi -> APS.seps l -> APS.seps (maps_subtract l lo hi).
Proof.
  intros l lo hi Hw Hlh Hs. revert Hw. induction Hs as [|p l Hp Hl IH]; intros Hw; [constructor|].
  destruct p as [a sz]. apply BA.ivs_wf_cons_inv in Hw as [Ha Hw]. cbn [maps_subtract].
  apply seps_app_r11; [exact (seps_iv_sub a sz lo hi Ha Hlh)| exact (IH Hw)|].
  intros x y Hx Hy.
  destruct (mk_in_iv_subtract a sz lo hi x Ha Hlh Hx) as (X1 & X2 & _).
  destruct (mk_in_maps_subtract l lo hi y Hw Hlh Hy) as (r & Hr & Y1 & Y2 & _).
  pose proof (proj1 (Forall_forall _ _) Hp r Hr) as D. unfold APS.iv_disjoint in *. unfold BA.B, BA.S in *.
  cbn [fst snd] in *. lia.
Qed.

Lemma covered_lazy_page : forall l x, (forall q, In q l -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0) ->
  0 <= x < 2 ^ 64 -> BA.covered l x = true -> page_in_ranges (page_base_of x) l = true.
Proof.
  intros l x Hal Hx H. unfold BA.covered in H. apply existsb_exists in H as (q & Hq & Hiv). unfold BA.in_iv, BA.in_rng, BA.B, BA.S in Hiv.
  apply andb_prop in Hiv as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. destruct (Hal q Hq) as [A1 A2].
  unfold page_in_ranges. apply existsb_exists. exists q. split; [exact Hq|]. cbv zeta.
  unfold page_base_of, page_size. rewrite unsigned_lit
    by (pose proof (Z.div_mod x 4096 ltac:(lia)); pose proof (Z.mod_pos_bound x 4096 ltac:(lia)); lia).
  pose proof (Z.div_mod x 4096 ltac:(lia)). pose proof (Z.mod_pos_bound x 4096 ltac:(lia)).
  pose proof (Z.div_mod (bv_unsigned (fst q)) 4096 ltac:(lia)). pose proof (Z.div_mod (bv_unsigned (snd q)) 4096 ltac:(lia)).
  assert (bv_unsigned (fst q) / 4096 <= x / 4096) by (apply Z.div_le_mono; lia).
  assert (x / 4096 < bv_unsigned (fst q) / 4096 + bv_unsigned (snd q) / 4096) by (apply Z.div_lt_upper_bound; lia).
  apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Lemma edge_pages : forall s t y, 0 <= s <= y -> y < t -> t < 2 ^ 64 ->
  bv_unsigned (page_base_of y) < rup s PG \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.rdn t PG <= bv_unsigned (page_base_of y) ->
  page_base_of y = page_base_of s \/ page_base_of y = page_base_of t.
Proof.
  intros s t y H1 H2 H3 H. unfold page_base_of, page_size, rup, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.rdn, PG in *.
  rewrite unsigned_lit in H by (pose proof (Z.div_mod y 4096 ltac:(lia)); pose proof (Z.mod_pos_bound y 4096 ltac:(lia)); lia).
  pose proof (Z.div_mod y 4096 ltac:(lia)). pose proof (Z.mod_pos_bound y 4096 ltac:(lia)).
  pose proof (Z.div_mod s 4096 ltac:(lia)). pose proof (Z.mod_pos_bound s 4096 ltac:(lia)).
  pose proof (Z.div_mod t 4096 ltac:(lia)). pose proof (Z.mod_pos_bound t 4096 ltac:(lia)).
  pose proof (Z.div_mod (s + 4096 - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (s + 4096 - 1) 4096 ltac:(lia)).
  assert (s / 4096 <= y / 4096) by (apply Z.div_le_mono; lia).
  assert (y / 4096 <= t / 4096) by (apply Z.div_le_mono; lia).
  destruct H as [H|H]; [left| right]; f_equal; nia.
Qed.

Definition msf_kp (P : Prop) : Prop := P.

Section Unmap.
Variables (NMAX : nat) (B6 L6 B8 NL0 NA0 N0 Y0 : Z).
Variable Phi : node -> Model -> Prop.
Local Notation TSQ := (tsafeQ node nstepA Phi MokA.fstepS2 MokA.alw_stepA (acct_ok NMAX)).

Theorem step_unmap : forall k st xs0 mo RNG A mb ms,
  INVX B6 L6 B8 NL0 NA0 N0 Y0 k st ((mb, mb + ms) :: xs0) mo RNG A ->
  (forall p, A p -> bv_unsigned p < rup (Z.shiftr mb 3 + SHADOW_OFF) PG
                    \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.rdn (Z.shiftr (mb + ms) 3 + SHADOW_OFF) PG <= bv_unsigned p) ->
  room_at NMAX NL0 NA0 k st ((mb, mb + ms) :: xs0) mo ->
  (nsafeA NMAX (NMunmap mb ms) mo -> StepB.NF (NMunmap mb ms) mo -> MokA.roomA NMAX (NMunmap mb ms) mo -> Phi (NMunmap mb ms) mo) ->
  TSQ RNG A (enode (NMunmap mb ms) (adec_munmap mb ms)) mo
    (eQ (fun r RNG' A' mo' => r = 0 /\ INVX B6 L6 B8 NL0 NA0 N0 Y0 k st xs0 mo' RNG' A'
           /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) /\ vm_only mo mo')).
Proof.
  intros k st xs0 mo RNG A mb ms (K & X & F) HA [R1 R2] HPhi.
  set (c := (mb, mb + ms)) in *.
  assert (Hin : In c (secs st (c :: xs0))) by (unfold secs; apply in_app_iff; right; left; reflexivity).
  destruct (mx_place _ _ _ _ _ _ _ _ X _ _ Hin) as (P1 & P2 & P3 & P4 & P5 & P6).
  destruct (mx_resv _ _ _ _ _ _ _ _ X) as (H6 & H8 & RF6 & RF8 & T6 & T8 & TOPB).
  pose proof (mx_wf _ _ _ _ _ _ _ _ X) as [Hwf Hmat]. pose proof Hwf as (Wm & Wn & Wl & Wsp).
  pose proof (mx_seps _ _ _ _ _ _ _ _ X) as Hseps.
  destruct (mx_secs_sep _ _ _ _ _ _ _ _ X) as [NDb SEP].
  destruct (mk_sec _ _ _ _ _ _ _ K _ _ Hin) as [Hm Hacc]. replace (mb + ms - mb) with ms in Hm by lia.
  destruct (mk_space_in _ _ _ _ _ _ _ K) as [S1 S2]. destruct (mk_ptr_map _ _ _ _ _ _ _ K) as [PM1 PM2].
  pose proof (mk_space_map _ _ _ _ _ _ _ K) as M6.
  destruct (SEP _ _ Hin) as [D6 D8].
  unfold K_SPACE_SIZE, K_PTRARR_RESERVE in *.
  let T := type of D6 in change (msf_kp T) in D6.
  let T := type of D8 in change (msf_kp T) in D8.
  let T := type of P5 in change (msf_kp T) in P5.
  assert (Hms : 0 < ms) by lia.
  assert (Hmsal : ms mod 4096 = 0).
  { pose proof (Z.div_mod mb 4096 ltac:(lia)). pose proof (Z.div_mod (mb + ms) 4096 ltac:(lia)).
    replace ms with (((mb + ms) / 4096 - mb / 4096) * 4096) by lia. apply Z_mod_mult. }
  assert (COV : forall x, mb <= x < mb + ms -> BA.covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) x = false).
  { intros x Hx. destruct (Hacc x Hx) as [N Lz]. rewrite BA.covered_app.
    destruct (BA.covered (vm_noaccess (m_vmmaps mo)) x) eqn:E1; [exfalso; apply N; apply mk_in_ivs_covered; exact E1|].
    destruct (BA.covered (m_vm_lazy mo) x) eqn:E2; [exfalso| reflexivity].
    pose proof (covered_lazy_page _ x (mx_lazy_al _ _ _ _ _ _ _ _ X) ltac:(lia) E2) as PG0.
    unfold page_base in Lz. rewrite unsigned_lit in Lz by lia. rewrite Lz in PG0. discriminate. }
  assert (Esx : sec_totalx st (c :: xs0) = sec_totalx st xs0 + ms).
  { unfold sec_totalx, secs.
    rewrite (fold_add_perm2 _ _ (Permutation_map (fun iv => snd iv - fst iv)
               (Permutation_sym (Permutation_middle (asec_ranges st) xs0 c)))).
    cbn [map fold_right]. unfold c. cbn [fst snd]. rewrite map_app. lia. }
  assert (Eln : length (secs st (c :: xs0)) = (length (secs st xs0) + 1)%nat).
  { unfold secs. rewrite !length_app. cbn [length]. lia. }
  assert (Hin0 : forall iv, In iv (secs st xs0) -> In iv (secs st (c :: xs0))).
  { intros iv H. unfold secs in *. apply in_app_iff in H as [H|H]; apply in_app_iff; [left| right; right]; exact H. }
  assert (NOTB : forall mb2 e2, In (mb2, e2) (secs st xs0) -> mb2 <> mb).
  { intros mb2 e2 H E. subst mb2. unfold secs in NDb, H. rewrite map_app in NDb. cbn [map fst] in NDb.
    apply NoDup_remove_2 in NDb. apply NDb. rewrite <- map_app. apply in_map_iff. exists (mb, e2). split; [reflexivity| exact H]. }
  assert (Hnl : nonlazy_bytes (munmap_post mb ms mo) <= nonlazy_bytes mo - ms)
    by (apply munmap_nonlazy; [exact Hwf| exact Hmat| exact Hseps| exact Hm| lia| lia| lia| exact COV]).
  pose proof (mk_nonlazy _ _ _ _ _ _ _ K) as NL.
  assert (PSZ : 0 <= Z.of_nat NMAX * page_size) by (unfold page_size; lia).
  assert (ACC : acct_ok NMAX RNG A mo) by (apply (acct_of_inv NMAX B6 L6 B8 NL0 NA0 N0 Y0 k st _ mo RNG A K X F); lia).
  assert (Um : bv_unsigned (Z_to_bv 64 mb) = mb) by (apply unsigned_lit; lia).
  assert (Us : bv_unsigned (Z_to_bv 64 ms) = ms) by (apply unsigned_lit; lia).
  apply tsafeQ_enode; [exact ACC| |].
  -  
    apply HPhi; [split; [| exact I]| exact I| exact I]. cbn [nsafeA0 nsafe]. unfold munmap_safe_b. rewrite Um.
    unfold page_size. rewrite P2, w_is0_lit by lia. replace (ms =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    cbn [Z.eqb negb orb]. cbv zeta. rewrite Us.
    replace (page_round_up_Z ms) with ms
      by (unfold page_round_up_Z, page_size; pose proof (Z.div_mod ms 4096 ltac:(lia));
          pose proof (Z.div_mod (ms + 4096 - 1) 4096 ltac:(lia)); pose proof (Z.mod_pos_bound (ms + 4096 - 1) 4096 ltac:(lia)); lia).
    replace (TASK_SIZE <? mb + ms) with false by (symmetry; apply Z.ltb_ge; unfold TASK_SIZE; lia).
    rewrite (map_has_of_in _ _ _ Hm). reflexivity.
  - intros rsp mo' evs Hst. cbn [nstepA] in Hst.
    pose proof Hst as VMO. apply nstep_mm_vm_only in VMO; [destruct VMO as [VMO _]| exact I].
    destruct (nstep_munmap_whole mb ms mo rsp mo' evs ltac:(lia) P2 Hms Hmsal ltac:(lia) Hm Hst) as [R0 ->].
    set (mo1 := munmap_post mb ms mo) in *.
    assert (LZS : forall p, page_in_ranges p (m_vm_lazy mo1) = true -> page_in_ranges p (m_vm_lazy mo) = true /\
                    (bv_unsigned p + page_size <= mb \/ mb + ms <= bv_unsigned p)).
    { intros p Hp. change (m_vm_lazy mo1) with (maps_subtract (m_vm_lazy mo) mb (mb + ms)) in Hp.
      apply mk_page_in_maps_subtract in Hp; [exact Hp| exact Wl| lia]. }
    assert (NAC : forall y, MainExport.in_ivs y (vm_noaccess (m_vmmaps mo1)) <->
                    MainExport.in_ivs y (vm_noaccess (m_vmmaps mo)) /\ ~ (mb <= y < mb + ms)).
    { intros y. change (vm_noaccess (m_vmmaps mo1)) with (maps_subtract (vm_noaccess (m_vmmaps mo)) mb (mb + ms)).
      apply mk_in_ivs_subtract; [exact Wn| lia]. }
    assert (OWNB : forall b s, In (b, s) (vm_maps (m_vmmaps mo)) -> bv_eqb b (Z_to_bv 64 mb) = true -> 0 < bv_unsigned s ->
                     (b, s) = (Z_to_bv 64 mb, Z_to_bv 64 ms)).
    { intros b s Hbs Eb Hs. destruct (decide ((b, s) = (Z_to_bv 64 mb, Z_to_bv 64 ms))) as [E|NE]; [exact E|].
      exfalso. pose proof (mk_seps_In_disjoint _ _ _ Hseps Hbs Hm NE) as D. unfold APS.iv_disjoint in D. cbn [fst snd] in D.
      unfold bv_eqb in Eb. apply Z.eqb_eq in Eb. rewrite Um, Us in *. lia. }
    assert (KEEPM : forall b s, In (b, s) (vm_maps (m_vmmaps mo)) -> bv_unsigned b <> mb ->
                      (0 < bv_unsigned s \/ bv_unsigned b < mb \/ mb + ms < bv_unsigned b) ->
                      In (b, s) (vm_maps (m_vmmaps mo1))).
    {  
      intros b s Hbs Ne Hpos. change (vm_maps (m_vmmaps mo1)) with (maps_subtract (vm_maps (m_vmmaps mo)) mb (mb + ms)).
      assert (NE : (b, s) <> (Z_to_bv 64 mb, Z_to_bv 64 ms)).
      { intros E. injection E as Eb Es. apply Ne. rewrite Eb. exact Um. }
      pose proof (mk_seps_In_disjoint _ _ _ Hseps Hbs Hm NE) as D. unfold APS.iv_disjoint in D. cbn [fst snd] in D.
      rewrite Um, Us in D. pose proof (bv_unsigned_in_range 64 s) as Rs.
      apply keep_msub; [exact Hbs| lia| lia]. }
    destruct F as [FP (L & ND & HL & Hlen) NW].
    destruct (nodup_extend L [page_base_of (Z.shiftr mb 3 + SHADOW_OFF); page_base_of (Z.shiftr (mb + ms) 3 + SHADOW_OFF)] ND)
      as (L' & ND' & Hlen' & HL').
    assert (K' : mok_kinvx B6 L6 B8 NL0 st xs0 mo1).
    { constructor.
      - apply KEEPM; [exact M6
                     | rewrite ?unsigned_lit by (clear - H6 T6 TOPB S1 S2; lia); unfold msf_kp in D6; clear - D6 Hms S1 S2; lia
                     | rewrite ?unsigned_lit by (clear - H6 T6 TOPB S1 S2; lia); clear - S1 S2; lia].
      - split; assumption.
      - split; [apply KEEPM; [exact PM1
                 | try unfold K_PTRARR_RESERVE; rewrite ?unsigned_lit by (clear - H8 T8 TOPB; lia); unfold msf_kp in D8;
                   clear - D8 Hms; lia
                 | try unfold K_PTRARR_RESERVE; rewrite ?unsigned_lit by (clear - H8 T8 TOPB; lia); clear - H8; lia]| exact PM2].
      - intros a Ha. rewrite (mk_carved _ _ _ _ _ _ _ K a Ha), NAC. split; [intros N [Hn _]; exact (N Hn)|].
        intros N Hn. apply N. split; [exact Hn| unfold msf_kp in D6; clear - D6 Ha; lia].
      - intros a Ha. rewrite (mk_ptr _ _ _ _ _ _ _ K a Ha), NAC. split; [intros N [Hn _]; exact (N Hn)|].
        intros N Hn. apply N. split; [exact Hn| unfold K_PTRARR_RESERVE in Ha; unfold msf_kp in D8; clear - D8 Ha; lia].
      - intros a Ha. destruct (page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo1)) eqn:E; [|reflexivity].
        apply LZS in E as [E _]. rewrite (mk_nolazy _ _ _ _ _ _ _ K a Ha) in E. discriminate.
      - intros mb2 e2 H2. pose proof (Hin0 _ H2) as H2'. destruct (mk_sec _ _ _ _ _ _ _ K _ _ H2') as [Hm2 Hz2].
        destruct (mx_place _ _ _ _ _ _ _ _ X _ _ H2') as (Q1 & _ & _ & Q4 & _).
        split; [apply KEEPM; [exact Hm2| rewrite unsigned_lit by (clear - Q1 Q4 TOPB; lia); exact (NOTB _ _ H2)
                             | rewrite ?unsigned_lit by (clear - Q1 Q4 TOPB; lia); clear - Q1; lia]|].
        intros y Hy. destruct (Hz2 y Hy) as [N Lz]. split; [intros Hn; apply NAC in Hn as [Hn _]; exact (N Hn)|].
        destruct (page_in_ranges (page_base (Z_to_bv 64 y)) (m_vm_lazy mo1)) eqn:E; [|reflexivity].
        apply LZS in E as [E _]. rewrite Lz in E. discriminate.
      - rewrite Esx in NL. lia. }
    assert (X' : mok_kext B6 L6 B8 N0 Y0 st xs0 mo1).
    { constructor.
      - exact (mx_align _ _ _ _ _ _ _ _ X).
      - change (vm_maps (m_vmmaps mo1)) with (maps_subtract (vm_maps (m_vmmaps mo)) mb (mb + ms)).
          apply seps_msub; [exact Wm| lia| exact Hseps].
      - exact (mx_resv _ _ _ _ _ _ _ _ X).
      - destruct (mx_shadow _ _ _ _ _ _ _ _ X) as [SHM GAPM]. split.
        + intros ib Hib. destruct (SHM ib Hib) as (M & RR & N). split; [| split; [exact RR|]].
          * apply KEEPM; [exact M| |]; destruct Hib as [<-|[<-|[]]]; cbn [fst snd];
              unfold LOW_SHADOW_ADDR, HIGH_SHADOW_ADDR, HIGH_SHADOW_LEN, LOW_SHADOW_LEN in *;
              rewrite ?unsigned_lit by (clear - Hms; lia); unfold msf_kp in P5; clear - P5 P1 Hms; lia.
          * change (vm_noaccess (m_vmmaps mo1)) with (maps_subtract (vm_noaccess (m_vmmaps mo)) mb (mb + ms)).
            apply mk_region_free_subtract; [exact Wn| lia| exact N].
        + apply KEEPM; [exact GAPM| |]; unfold GAP_ADDR, GAP_LEN, LOW_SHADOW_ADDR, HIGH_SHADOW_ADDR, HIGH_SHADOW_LEN in *;
          rewrite ?unsigned_lit by (clear - Hms; lia); unfold msf_kp in P5; clear - P5 P1 Hms; lia.
      - intros mb2 e2 H2. exact (mx_place _ _ _ _ _ _ _ _ X _ _ (Hin0 _ H2)).
      - destruct (mx_count _ _ _ _ _ _ _ _ X) as [C1 C2]. rewrite Esx, Eln in *.
        change (vm_maps (m_vmmaps mo1)) with (maps_subtract (vm_maps (m_vmmaps mo)) mb (mb + ms)).
        change (vm_reserved (m_vmmaps mo1)) with (vm_reserved (m_vmmaps mo)).
        destruct (msub_c (vm_maps (m_vmmaps mo)) mb ms Hseps Hm ltac:(lia) Hms ltac:(lia)) as [MC1 MC2].
        rewrite !length_app in *. rewrite !BA.live_bytes_app in *. split; clear - C1 C2 MC1 MC2; lia.
      - split.
        + unfold mo1, munmap_post. apply BA.model_ivs_wf_vm_forget_range; [lia|].
          apply BA.model_ivs_wf_with_vmmaps; [exact Hwf| apply BA.maps_subtract_wf; [exact Wm| lia]| | reflexivity].
          apply BA.maps_subtract_wf; [exact Wn| lia].
        + change (List.filter (page_outside_range mb (mb + ms)) (m_vm_materialized mo) = []). rewrite Hmat. reflexivity.
      - exact (mx_nres _ _ _ _ _ _ _ _ X).
      - intros a' n' Hin'. pose proof (noaccess_pages_owned_nonzero _ (mx_owned _ _ _ _ _ _ _ _ X)) as NZ.
        unfold vm_noaccess_entries_nonzero in NZ.
        change (vm_noaccess (m_vmmaps mo1)) with (maps_subtract (vm_noaccess (m_vmmaps mo)) mb (mb + ms)) in Hin'.
        split; [exact (maps_subtract_nonzero _ mb (mb + ms) NZ a' n' Hin')|].
        intros x Hx. destruct (mk_in_maps_subtract _ mb (mb + ms) (a', n') Wn ltac:(lia) Hin') as ([eb es] & He & E1 & E2 & E3).
        unfold BA.B, BA.S in *. cbn [fst snd] in *.
        destruct (mx_owned _ _ _ _ _ _ _ _ X eb es He) as [_ Ho].
        destruct (Ho x ltac:(clear - Hx E1 E2; lia)) as (b & s & Hbs & B1 & B2).
        exists b, s. split; [| split; assumption].
        apply KEEPM; [exact Hbs| | clear - B1 B2 Hx E3 P2 P3; unfold page_round_down_Z, page_size in *; lia]. intros Eb.
        unfold page_round_down_Z, page_size in B1, B2.
        assert (XO : x < mb \/ mb + ms <= x) by (clear - Hx E3; lia).
        destruct XO as [XO|XO]; [clear - B1 Eb XO P2; lia|].
        assert (Eq : (b, s) = (Z_to_bv 64 mb, Z_to_bv 64 ms))
          by (apply OWNB; [exact Hbs| unfold bv_eqb; rewrite Um, Eb; apply Z.eqb_refl| clear - B2 Eb XO P3 Hms; lia]).
        injection Eq as -> ->. rewrite Us in B2. rewrite ?Um in B2. clear - B2 XO P3; lia.
      - intros p Hp. destruct (LZS p Hp) as [Hp0 Hout].
        destruct (mx_lazy_owned _ _ _ _ _ _ _ _ X p Hp0) as (b & s & Hbs & B1 & B2).
        exists b, s. split; [| split; assumption]. apply KEEPM; [exact Hbs| | pose proof (bv_unsigned_in_range 64 s); unfold page_size in *; lia]. intros Eb.
        unfold page_size in B1, B2, Hout. destruct Hout as [HO|HO]; [lia|].
        assert (Eq : (b, s) = (Z_to_bv 64 mb, Z_to_bv 64 ms))
          by (apply OWNB; [exact Hbs| unfold bv_eqb; rewrite Um, Eb; apply Z.eqb_refl| lia]).
        injection Eq as -> ->. rewrite Us in B2. lia.
      - split.
        + unfold secs in NDb |- *. rewrite map_app in NDb |- *. cbn [map fst] in NDb. apply NoDup_remove_1 in NDb. exact NDb.
        + intros mb2 e2 H2. exact (SEP _ _ (Hin0 _ H2)).
      - intros q Hq. change (m_vm_lazy mo1) with (maps_subtract (m_vm_lazy mo) mb (mb + ms)) in Hq.
        apply (mk_subtract_aligned (m_vm_lazy mo) mb (mb + ms)); [exact P2| exact P3| lia| exact Wl| exact (mx_lazy_al _ _ _ _ _ _ _ _ X)| exact Hq]. }
    assert (F' : mok_finvy NA0 k st xs0 mo1 (fpnw (m_vm_lazy mo1) A) A).
    { constructor; [apply footprint_ok_fpnw| | intros b0 j0 [_ H0]; exact H0]. exists L'. split; [exact ND'|]. split.
      - intros p Hp. destruct (HL p Hp) as [H|(mb2 & e2 & y & H2 & Hy & ->)]; [left; apply HL'; left; exact H|].
        unfold secs in H2. apply in_app_iff in H2 as [H2|[H2|H2]].
        + right. exists mb2, e2, y. split; [unfold secs; apply in_app_iff; left; exact H2| split; [exact Hy| reflexivity]].
        + injection H2 as <- <-. left. apply HL'. right.
          assert (SH : forall z, 0 <= z -> shad z = Z.shiftr z 3 + SHADOW_OFF) by (intros z Hz; unfold shad, ASHOFF, SHADOW_OFF; lia).
          rewrite !SH in Hy by lia.
          assert (Y0' : 0 <= Z.shiftr mb 3 + SHADOW_OFF) by (rewrite Z.shiftr_div_pow2 by lia; unfold SHADOW_OFF;
                                                           pose proof (Z.div_pos mb (2 ^ 3) ltac:(lia) ltac:(lia)); lia).
          assert (YT : Z.shiftr (mb + ms) 3 + SHADOW_OFF < 2 ^ 64)
            by (rewrite Z.shiftr_div_pow2 by lia; unfold SHADOW_OFF; change (2 ^ 3) with 8;
                pose proof (Z.div_le_mono (mb + ms) (2 ^ 47) 8 ltac:(lia) ltac:(lia)) as DD;
                change (2 ^ 47 / 8) with 17592186044416 in DD; lia).
          destruct (edge_pages (Z.shiftr mb 3 + SHADOW_OFF) (Z.shiftr (mb + ms) 3 + SHADOW_OFF) y ltac:(lia) ltac:(lia) YT (HA _ Hp))
            as [E|E]; rewrite E; [left| right; left]; reflexivity.
        + right. exists mb2, e2, y. split; [unfold secs; apply in_app_iff; right; exact H2| split; [exact Hy| reflexivity]].
      - rewrite Eln in Hlen. cbn [length] in Hlen'. lia. }
    exists (fpnw (m_vm_lazy mo1) A), A. split; [| split; [| split]].
    +  
      assert (LE : fp_le RNG (fpnw (m_vm_lazy mo1) A))
        by (apply (fpnw_le _ _ A A _ FP NW); [intros p Hp; exact (proj1 (LZS p Hp))| apply alw_le_refl]).
      cbn [MokA.fstepS2]. unfold AProto.fstepS, fstepA. split; [intros b0 j0 Hb0 _; exact (LE b0 j0 Hb0)| exact LE].
    + cbn [MokA.alw_stepA]. apply alw_le_refl.
    + apply (acct_of_inv NMAX B6 L6 B8 NL0 NA0 N0 Y0 k st xs0 mo1 _ _ K' X' F').
      * change (vm_limit (m_vmmaps mo1)) with (vm_limit (m_vmmaps mo)). rewrite Esx in R1. lia.
      * unfold shadow_pages_boundy, shadow_pages_boundx in *. rewrite Esx, Eln in R2.
        assert (DLE : (carved_total st + 8 * a_nres st + sec_totalx st xs0) / 8 / page_size
                <= (carved_total st + 8 * a_nres st + (sec_totalx st xs0 + ms)) / 8 / page_size)
          by (apply Z.div_le_mono; [unfold page_size; lia|]; apply Z.div_le_mono; lia).
        clear - R2 DLE.
        set (X1 := (carved_total st + 8 * a_nres st + sec_totalx st xs0) / 8 / page_size) in *.
        set (X2 := (carved_total st + 8 * a_nres st + (sec_totalx st xs0 + ms)) / 8 / page_size) in *.
        set (X3 := a_nres st / K_CHUNKS_BLOCK) in *.
        clearbody X1 X2 X3. lia.
    + intros r Hr. split.
      * unfold adec_munmap in Hr. destruct (dec_munmap mb ms rsp) as [d|]; [destruct d; try discriminate|discriminate].
        injection Hr as <-. reflexivity.
      * split; [exact (conj K' (conj X' F'))| split; [reflexivity| exact VMO]].
Qed.
End Unmap.
