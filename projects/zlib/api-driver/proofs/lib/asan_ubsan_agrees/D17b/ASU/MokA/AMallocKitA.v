                                                                   
                                     
                                                                                                               
                                                                                                             
                                                                                                                 
                                                                                                     
From Stdlib Require Import ZArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanQTotM AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Gap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require MainExport.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlanSound.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HwFaA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require RSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokKernA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvXA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokInvA MokKernA MokInvXA MokStepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HwFaA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

                                               
Lemma sum_perm : forall (l l' : list (Z * Z)) (f : Z * Z -> Z), Permutation l l' ->
  fold_right Z.add 0 (map f l) = fold_right Z.add 0 (map f l').
Proof. intros l l' f P. induction P; cbn [map fold_right]; lia. Qed.

                                                                                                                
Definition same_core (st st' : astate) : Prop :=
  a_space_beg st' = a_space_beg st /\ a_ptr_array st' = a_ptr_array st /\ a_nres st' = a_nres st
  /\ forall c, c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c)
               /\ c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c).

Lemma core_carved : forall st st', same_core st st' -> forall a, carved st' a <-> carved st a.
Proof.
  intros st st' (E1 & E2 & E3 & E4) a. unfold carved, region_beg. rewrite E1.
  split; intros [(c & Hc & H)|H]; try (right; exact H); left; exists c; split; try exact Hc;
    destruct (E4 c) as [U F]; rewrite ?U, ?F in *; exact H.
Qed.

Lemma core_ptr : forall st st', same_core st st' -> forall a, ptr_committed st' a <-> ptr_committed st a.
Proof. intros st st' (E1 & E2 & E3 & E4) a. unfold ptr_committed. rewrite E2, E3. reflexivity. Qed.

Lemma core_total : forall st st', same_core st st' -> carved_total st' = carved_total st.
Proof.
  intros st st' (E1 & E2 & E3 & E4). unfold carved_total. f_equal. f_equal.
  apply map_ext. intros c. destruct (E4 c) as [U F]. rewrite U, F. reflexivity.
Qed.

                                                                                                              
                     
Lemma core_refl : forall st, same_core st st.
Proof. intros st. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros c. split; reflexivity. Qed.

Lemma core_trans : forall st1 st2 st3, same_core st1 st2 -> same_core st2 st3 -> same_core st1 st3.
Proof.
  intros st1 st2 st3 (A1 & A2 & A3 & A4) (B1 & B2 & B3 & B4).
  split; [lia|]. split; [lia|]. split; [lia|]. intros c. destruct (A4 c), (B4 c). split; lia.
Qed.

Lemma core_init_cache : forall st, same_core st (init_cache st).
Proof. intros st. unfold init_cache. destruct (a_cinit st); [apply core_refl|]. exact (core_refl st). Qed.

Lemma core_put : forall st c r, c_mapped_user r = c_mapped_user (get_cls st c) ->
  c_mapped_free_array r = c_mapped_free_array (get_cls st c) -> same_core st (put_cls c r st).
Proof.
  intros st c r U F. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros c'. destruct (Z.eq_dec c' c) as [->|NE].
  - rewrite get_put_eq. split; assumption.
  - rewrite get_put_ne by (intros E; apply NE; symmetry; exact E). split; reflexivity.
Qed.

Section Kit.
Variables (B6 L6 B8 NL0 NA0 N0 Y0 k : Z).
Local Notation INVX := (INVX B6 L6 B8 NL0 NA0 N0 Y0 k).

                                                                                      
Lemma invx_perm : forall st st' xs xs' mo RNG A,
  INVX st xs mo RNG A -> same_core st st' -> Permutation (secs st' xs') (secs st xs) ->
  INVX st' xs' mo RNG A.
Proof using .
  intros st st' xs xs' mo RNG A (K & X & F) SC P.
  pose proof SC as (E1 & E2 & E3 & E4).
  assert (TS : sec_totalx st' xs' = sec_totalx st xs) by (unfold sec_totalx; apply sum_perm; exact P).
  assert (LS : length (secs st' xs') = length (secs st xs)) by exact (Permutation_length P).
  assert (CT : carved_total st' = carved_total st) by exact (core_total st st' SC).
                                                                                                           
  split; [| split].
  - destruct K. constructor;
      first [ assumption
            | rewrite E1; assumption
            | rewrite E2; assumption
            | rewrite CT, E3, TS; assumption
            | intros a Ha; rewrite (core_carved st st' SC a); auto
            | intros a Ha; rewrite (core_ptr st st' SC a); auto
            | intros a Ha; rewrite (core_carved st st' SC a), (core_ptr st st' SC a) in Ha; auto
            | intros mb e Hi; apply (Permutation_in _ P) in Hi; auto ].
  - destruct X. constructor;
      first [ assumption
            | rewrite E1; assumption
            | rewrite E3; assumption
            | rewrite LS, TS; assumption
            | intros mb e Hi; apply (Permutation_in _ P) in Hi; auto
            |                                                                
              match goal with H : List.NoDup (map fst (secs st xs)) /\ _ |- List.NoDup (map fst (secs st' xs')) /\ _ =>
                destruct H as [ND HS]; split;
                [ exact (Permutation_NoDup (Permutation_map fst (Permutation_sym P)) ND)
                | intros mb e Hi; apply (Permutation_in _ P) in Hi; exact (HS mb e Hi) ] end ].
  - destruct F as [F1 F2 F3]. constructor.
    + exact F1.
    +                                                    
      destruct F2 as (L & ND & IN & LEN). exists L. split; [exact ND|]. split.
      * intros p Hp. destruct (IN p Hp) as [Hl|(mb & e & y & Hi & Hy & Ep)]; [left; exact Hl|].
        right. exists mb, e, y. split; [exact (Permutation_in _ (Permutation_sym P) Hi)| split; [exact Hy| exact Ep]].
      * rewrite CT, E3, LS. exact LEN.
    + exact F3.
Qed.

                                         
Definition fin_st (st1 : astate) (ch : achunk) : astate :=
  set_next (N.succ (a_next st1)) (set_live (<[a_next st1 := ch]> (a_live st1)) st1).

Lemma fin_core : forall st1 ch, same_core st1 (fin_st st1 ch).
Proof using . intros st1 ch. exact (core_refl st1). Qed.

                                                                         
Lemma secs_finish : forall st1 ch, nfresh st1 ->
  Permutation (secs (fin_st st1 ch) []) (secs st1 (sec_iv ch)).
Proof using .
  intros st1 ch HF. pose proof (achunks_finish st1 ch HF) as P. rewrite app_nil_r in P.
  unfold secs. rewrite app_nil_r.
  replace (asec_ranges st1 ++ sec_iv ch) with (flat_map sec_iv (achunks st1 ++ [ch]))
    by (unfold asec_ranges; rewrite flat_map_app; cbn [flat_map]; rewrite app_nil_r; reflexivity).
  unfold asec_ranges. apply Permutation_flat_map. apply Permutation_sym. exact P.
Qed.

Lemma invx_finish_prim : forall st1 c n mo RNG A, nfresh st1 ->
  INVX st1 [] mo RNG A -> INVX (fin_st st1 (CPrim c n)) [] mo RNG A.
Proof using .
  intros st1 c n mo RNG A HF HI. eapply invx_perm; [exact HI| apply fin_core|].
  pose proof (secs_finish st1 (CPrim c n) HF) as P. cbn [sec_iv] in P. exact P.
Qed.

Lemma invx_finish_sec : forall st1 mb ms n mo RNG A, nfresh st1 ->
  INVX st1 [(mb, mb + ms)] mo RNG A -> INVX (fin_st st1 (CSec mb ms n)) [] mo RNG A.
Proof using .
  intros st1 mb ms n mo RNG A HF HI. eapply invx_perm; [exact HI| apply fin_core|].
  pose proof (secs_finish st1 (CSec mb ms n) HF) as P. cbn [sec_iv] in P. exact P.
Qed.
End Kit.

                                                                                   
Lemma sum_len_lb : forall (l : list (Z * Z)) w, (forall iv, In iv l -> w <= snd iv - fst iv) ->
  w * Z.of_nat (length l) <= fold_right Z.add 0 (map (fun iv => snd iv - fst iv) l).
Proof.
  intros l w H. induction l as [|iv l IH]; cbn [length map fold_right]; [lia|].
  rewrite Nat2Z.inj_succ, Z.mul_succ_r. specialize (IH (fun iv' Hi => H iv' (or_intror Hi))).
  pose proof (H iv (or_introl eq_refl)). lia.
Qed.

                                                                                                              
                
Definition PCB (H : Z -> Z) (st : astate) : Prop :=
  forall c, 1 <= c <= 31 ->
    c_mapped_user (get_cls st c) + c_mapped_free_array (get_cls st c) <= HwFaA.cls_carve_max H c.

                                                                                          
                                                                                                                      
                                                                                                                     
                                                                                                                
               
Definition CAPC (H : Z -> Z) (CARVE_MAX : Z) : Prop := forall st, PCB H st -> carved_total st <= CARVE_MAX.

                                                                                                   
Section Room.
Variables (NMAX : nat) (NL0 NA0 N0 Y0 CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX : Z).

Definition withinx (st : astate) (xs : list (Z * Z)) : Prop :=
  carved_total st <= CARVE_MAX /\ 8 * a_nres st <= PTR_MAX /\ sec_totalx st xs <= SEC_MAX.

Lemma room_of_within : forall lim k st xs mo,
  ROOM_MAX NMAX NL0 NA0 N0 Y0 CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX lim -> lim <= vm_limit (m_vmmaps mo) ->
  withinx st xs -> 0 <= k <= K_SEC -> 0 <= a_nres st ->
  (forall iv, In iv (secs st xs) -> 2 * page_size <= snd iv - fst iv) ->
  room_at NMAX NL0 NA0 k st xs mo.
Proof using .
  intros lim k st xs mo (R1 & R2 & _) LIM (W1 & W2 & W3) K0 N0' BIG.
  pose proof (sum_len_lb (secs st xs) (2 * page_size) BIG) as SL.
  unfold sec_totalx in W3. unfold room_at.
  split; [unfold sec_totalx; clear - R1 LIM W1 W2 W3; lia|].
  unfold shadow_pages_boundy, shadow_pages_boundx, sec_totalx.
  set (T := fold_right Z.add 0 (map (fun iv => snd iv - fst iv) (secs st xs))) in *.
  set (n := Z.of_nat (length (secs st xs))) in *.
  unfold page_size, K_CHUNKS_BLOCK in *.
  assert (D1 : (carved_total st + 8 * a_nres st + T) / 8 / 4096 <= (CARVE_MAX + PTR_MAX + SEC_MAX) / 8 / 4096)
    by (apply Z.div_le_mono; [lia|]; apply Z.div_le_mono; lia).
  assert (D2 : n <= SEC_MAX / (2 * 4096)) by (apply Z.div_le_lower_bound; lia).
  assert (D3 : a_nres st / 16384 <= PTR_MAX / (8 * 16384)).
  { rewrite <- Z.div_div by lia. apply Z.div_le_mono; [lia|]. apply Z.div_le_lower_bound; lia. }
  lia.
Qed.

                                                                                                                    
                                                                                                      
Lemma gap_of_room : forall lim B6 L6 B8 st mo len,
  ROOM_MAX NMAX NL0 NA0 N0 Y0 CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX lim ->
  mok_kext B6 L6 B8 N0 Y0 st [] mo -> sec_totalx st [] <= SEC_MAX -> 0 <= len <= RMAP_MAX ->
  (N0 + Z.of_nat (length (secs st [])) + 1) * (len + 4095) + (Y0 + sec_totalx st []) <= Gap.CEIL - Gap.FLOOR.
Proof using .
  intros lim B6 L6 B8 st mo len (_ & _ & R3) X W3 Hl.
  assert (BIG : forall iv, In iv (secs st []) -> 2 * page_size <= snd iv - fst iv).
  { intros [mb e] Hi. destruct (mx_place _ _ _ _ _ _ _ _ X mb e Hi) as (_ & _ & _ & _ & _ & P6).
    cbn [fst snd]. unfold page_size. lia. }
  pose proof (sum_len_lb (secs st []) (2 * page_size) BIG) as SL.
  pose proof (proj1 (mx_count _ _ _ _ _ _ _ _ X)) as CN.
  unfold sec_totalx in W3 |- *.
  set (T := fold_right Z.add 0 (map (fun iv => snd iv - fst iv) (secs st []))) in *.
  set (n := Z.of_nat (length (secs st []))) in *.
  assert (D2 : n <= SEC_MAX / (2 * page_size)) by (apply Z.div_le_lower_bound; unfold page_size in *; lia).
  assert (C0 : 0 <= N0 + n) by lia.
  assert (A1 : (N0 + n + 1) * (len + 4095) <= (N0 + n + 1) * (RMAP_MAX + 4095))
    by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (A2 : (N0 + n + 1) * (RMAP_MAX + 4095) <= (N0 + SEC_MAX / (2 * page_size) + 2) * (RMAP_MAX + 4095))
    by (apply Z.mul_le_mono_nonneg_r; lia).
  lia.
Qed.
End Room.
