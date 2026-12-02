                                              
                                                                                                                
                                                                                       
                                                                                           
                                                                               
                                                                                   
                                                                                                                      
                                                                                                              
From Stdlib Require Import ZArith List Lia Bool.
From Stdlib Require Import FinFun.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanQTotM AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokInvA MokKernA MokInvXA MokStepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require StepB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

                               
Lemma fold_sum_ext : forall (l : list Z) (f g : Z -> Z), (forall x, In x l -> g x = f x) ->
  fold_right Z.add 0 (map g l) = fold_right Z.add 0 (map f l).
Proof.
  induction l as [|x l IH]; intros f g H; [reflexivity|]. cbn [map fold_right].
  rewrite (H x (or_introl eq_refl)), (IH f g); [reflexivity|]. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma fold_sum_upd : forall (l : list Z) (f g : Z -> Z) c, List.NoDup l -> In c l -> (forall x, x <> c -> g x = f x) ->
  fold_right Z.add 0 (map g l) = fold_right Z.add 0 (map f l) + (g c - f c).
Proof.
  induction l as [|x l IH]; intros f g c ND Hin Hfg; [destruct Hin|].
  inversion ND as [|? ? Hx ND']; subst. cbn [map fold_right].
  destruct Hin as [<-|Hin].
  - rewrite (fold_sum_ext l f g); [lia|]. intros y Hy. apply Hfg. intros ->. exact (Hx Hy).
  - rewrite (IH f g c ND' Hin Hfg). rewrite (Hfg x) by (intros ->; exact (Hx Hin)). lia.
Qed.

Lemma classes_nodup : List.NoDup (map Z.of_nat (seq 1 31)).
Proof. apply Injective_map_NoDup; [intros x y H; apply Nat2Z.inj; exact H| apply seq_NoDup]. Qed.

Lemma classes_in : forall c, 1 <= c <= 31 -> In c (map Z.of_nat (seq 1 31)).
Proof.
  intros c Hc. apply in_map_iff. exists (Z.to_nat c). split; [apply Z2Nat.id; lia|]. apply in_seq. lia.
Qed.

                                                                        
Lemma carved_total_put : forall st c r, 1 <= c <= 31 ->
  carved_total (put_cls c r st)
  = carved_total st + (c_mapped_user r + c_mapped_free_array r)
                    - (c_mapped_user (get_cls st c) + c_mapped_free_array (get_cls st c)).
Proof.
  intros st c r Hc. unfold carved_total.
  rewrite (fold_sum_upd _ (fun c0 => c_mapped_user (get_cls st c0) + c_mapped_free_array (get_cls st c0))
             (fun c0 => c_mapped_user (get_cls (put_cls c r st) c0) + c_mapped_free_array (get_cls (put_cls c r st) c0)) c
             classes_nodup (classes_in c Hc)).
  - rewrite get_put_eq. lia.
  - intros x Hx. rewrite get_put_ne by (intros E; exact (Hx (eq_sym E))). reflexivity.
Qed.

                                
Lemma carved_put_user : forall st c ums z, 1 <= c <= 31 -> 0 <= ums -> 0 <= c_mapped_user (get_cls st c) ->
  carved (put_cls c (cls_set_mapped_user (c_mapped_user (get_cls st c) + ums) (get_cls st c)) st) z
  <-> carved st z \/ region_beg st c + c_mapped_user (get_cls st c) <= z < region_beg st c + c_mapped_user (get_cls st c) + ums.
Proof.
  intros st c ums z Hc Hu Hm0. unfold carved, D17b.ASU.MokA.MokInvA.in_rng. cbn [a_space_beg put_cls set_cls].
  change (region_beg (put_cls c (cls_set_mapped_user (c_mapped_user (get_cls st c) + ums) (get_cls st c)) st))
    with (region_beg st).
  split.
  - intros [(c' & Hc' & H)|H]; [| left; right; exact H].
    destruct (Z.eq_dec c' c) as [->|Ne].
    + rewrite get_put_eq in H. cbn [c_mapped_user c_mapped_free_array cls_set_mapped_user] in H.
      destruct H as [H|H].
      * destruct (Z_lt_le_dec z (region_beg st c + c_mapped_user (get_cls st c))) as [L|L].
        -- left. left. exists c. split; [exact Hc| left; lia].
        -- right. lia.
      * left. left. exists c. split; [exact Hc| right; exact H].
    + rewrite get_put_ne in H by (intros E; exact (Ne (eq_sym E))). left. left. exists c'. split; assumption.
  - intros [[(c' & Hc' & H)|H]|H].
    + left. exists c'. split; [exact Hc'|]. destruct (Z.eq_dec c' c) as [->|Ne].
      * rewrite get_put_eq. cbn [c_mapped_user c_mapped_free_array cls_set_mapped_user]. destruct H as [H|H]; [left; lia| right; exact H].
      * rewrite get_put_ne by (intros E; exact (Ne (eq_sym E))). exact H.
    + right. exact H.
    + left. exists c. split; [exact Hc|]. rewrite get_put_eq. cbn [c_mapped_user cls_set_mapped_user]. left. lia.
Qed.

Lemma carved_put_fa : forall st c nm z, 1 <= c <= 31 -> c_mapped_free_array (get_cls st c) <= nm ->
  0 <= c_mapped_free_array (get_cls st c) ->
  carved (put_cls c (cls_set_mapped_free_array nm (get_cls st c)) st) z
  <-> carved st z \/ region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c) <= z < region_beg st c + K_FREEARR_OFF + nm.
Proof.
  intros st c nm z Hc Hn Hm0. unfold carved, D17b.ASU.MokA.MokInvA.in_rng. cbn [a_space_beg put_cls set_cls].
  change (region_beg (put_cls c (cls_set_mapped_free_array nm (get_cls st c)) st)) with (region_beg st).
  split.
  - intros [(c' & Hc' & H)|H]; [| left; right; exact H].
    destruct (Z.eq_dec c' c) as [->|Ne].
    + rewrite get_put_eq in H. cbn [c_mapped_user c_mapped_free_array cls_set_mapped_free_array] in H.
      destruct H as [H|H].
      * left. left. exists c. split; [exact Hc| left; exact H].
      * destruct (Z_lt_le_dec z (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c))) as [L|L].
        -- left. left. exists c. split; [exact Hc| right; lia].
        -- right. lia.
    + rewrite get_put_ne in H by (intros E; exact (Ne (eq_sym E))). left. left. exists c'. split; assumption.
  - intros [[(c' & Hc' & H)|H]|H].
    + left. exists c'. split; [exact Hc'|]. destruct (Z.eq_dec c' c) as [->|Ne].
      * rewrite get_put_eq. cbn [c_mapped_user c_mapped_free_array cls_set_mapped_free_array]. destruct H as [H|H]; [left; exact H| right; lia].
      * rewrite get_put_ne by (intros E; exact (Ne (eq_sym E))). exact H.
    + right. exact H.
    + left. exists c. split; [exact Hc|]. rewrite get_put_eq. cbn [c_mapped_free_array cls_set_mapped_free_array]. right. lia.
Qed.

                          
Lemma div_shadow_add : forall T q, (T + 32768 * q) / 8 / page_size = T / 8 / page_size + q.
Proof.
  intros T q. unfold page_size. replace (T + 32768 * q) with (T + (4096 * q) * 8) by lia.
  rewrite Z.div_add by lia. replace (T / 8 + 4096 * q) with (T / 8 + q * 4096) by lia. rewrite Z.div_add by lia. reflexivity.
Qed.

Lemma div8_32k : forall x, x mod 32768 = 0 -> x / 8 = x / 32768 * 4096.
Proof.
  intros x H. pose proof (Z.div_mod x 32768 ltac:(lia)) as D. rewrite H, Z.add_0_r in D.
  rewrite D at 1. replace (32768 * (x / 32768)) with (x / 32768 * 4096 * 8) by lia. apply Z.div_mul. lia.
Qed.

Lemma shad_aligned : forall a, 0 <= a -> a mod 32768 = 0 -> shad a mod 4096 = 0.
Proof.
  intros a H1 H2. unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  rewrite (div8_32k a H2). replace (2147450880 + a / 32768 * 4096) with ((524280 + a / 32768) * 4096) by lia.                                                       
  apply Z_mod_mult.
Qed.

Lemma mod_32k_4k : forall x, x mod 32768 = 0 -> x mod 4096 = 0.
Proof.
  intros x H. apply Z.mod_divide in H; [|lia]. apply Z.mod_divide; [lia|].
  eapply Z.divide_trans; [|exact H]. exists 8. reflexivity.
Qed.

Lemma shlen_val : forall len, 0 <= len -> shlen len = len / 8.
Proof. intros len H. unfold shlen. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

                                                                                                    
Lemma shadow_pages_aligned : forall a len, 0 <= a -> a mod 32768 = 0 -> 0 < len -> len mod 32768 = 0 ->
  Z.of_nat (length (range_pages (shad a) (shlen len))) = len / 32768.
Proof.
  intros a len H1 H2 H3 H4. rewrite shlen_val by lia. rewrite (div8_32k len H4).
  pose proof (Z.div_mod len 32768 ltac:(lia)). pose proof (Z.div_pos len 32768 ltac:(lia) ltac:(lia)).
  assert (Q : 0 < len / 32768) by lia.
  rewrite range_pages_length_aligned.
  - apply Z.div_mul. lia.
  - unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.div_pos a 8 ltac:(lia) ltac:(lia)). lia.
  - apply shad_aligned; assumption.
  - lia.
  - apply Z_mod_mult.
Qed.

                          
Section Rows.
Variables (NMAX : nat) (ATOP B6 L6 B8 NL0 NA0 N0 Y0 k : Z).
Variable Phi : node -> Model -> Prop.                                                              
Local Notation TSQ := (tsafeQ node nstepA Phi D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX)).
Local Notation INVX := (INVX B6 L6 B8 NL0 NA0 N0 Y0 k).
Local Notation room_at := (room_at NMAX NL0 NA0 k).

Lemma inv_space_facts : forall st xs mo RNG A, INVX st xs mo RNG A ->
  B6 <= a_space_beg st /\ a_space_beg st + K_SPACE_SIZE + 0x1000 <= B6 + L6 /\ a_space_beg st mod K_ALIGN = 0
  /\ a_ptr_array st = B8 /\ a_nres st mod K_CHUNKS_BLOCK = 0
  /\ (B6 + L6 <= B8 \/ B8 + K_PTRARR_RESERVE <= B6).
Proof.
  intros st xs mo RNG A (K & X & _). destruct (mk_space_in _ _ _ _ _ _ _ K) as [S1 S2].
  destruct (mk_ptr_map _ _ _ _ _ _ _ K) as [_ P2].
  pose proof (space_ptr_apart _ _ _ _ _ _ _ _ _ K X) as AP.
  repeat split; try assumption; [exact (mx_align _ _ _ _ _ _ _ _ X)| exact (mx_nres _ _ _ _ _ _ _ _ X)].
Qed.

                                                                                                                
                                                                                                                      
                              
Theorem step_carve_w : forall st xs mo RNG A c ums,
  INVX st xs mo RNG A -> addr_ok st -> awf st -> 1 <= c <= 31 ->
  0 < ums -> ums mod K_USER_MAP = 0 -> c_mapped_user (get_cls st c) + ums <= K_FREEARR_OFF ->
  room_at (put_cls c (cls_set_mapped_user (c_mapped_user (get_cls st c) + ums) (get_cls st c)) st) xs mo ->
  (nsafeA NMAX (NMmap (region_beg st c + c_mapped_user (get_cls st c)) ums PROT_RW F_FIXED) mo -> StepB.NF (NMmap (region_beg st c + c_mapped_user (get_cls st c)) ums PROT_RW F_FIXED) mo -> D17b.ASU.MokA.MokA.roomA NMAX (NMmap (region_beg st c + c_mapped_user (get_cls st c)) ums PROT_RW F_FIXED) mo -> Phi (NMmap (region_beg st c + c_mapped_user (get_cls st c)) ums PROT_RW F_FIXED) mo) ->
  TSQ RNG A (enode (NMmap (region_beg st c + c_mapped_user (get_cls st c)) ums PROT_RW F_FIXED) (adec_mmap ATOP ums PROT_RW)) mo
    (eQ (fun z RNG' A' mo' => z = region_beg st c + c_mapped_user (get_cls st c)
           /\ INVX (put_cls c (cls_set_mapped_user (c_mapped_user (get_cls st c) + ums) (get_cls st c)) st) xs mo' RNG' A' /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) /\ vm_only mo mo')).
Proof.
  intros st xs mo RNG A c ums HI AO AW Hc Hu Hum Hcap Hroom HPhi.
  destruct (inv_space_facts _ _ _ _ _ HI) as (S1 & S2 & SAL & PA & NR & AP).
  destruct AO as (AO1 & AO2 & AO3 & AO4).
  destruct AW as (_ & _ & _ & _ & _ & AWc). destruct (AWc c Hc) as (CW1 & _ & CW3 & _ & CW5 & _).
  assert (CW1' : 0 <= c_mapped_user (get_cls st c)) by (clear - CW1; lia).
  set (mu := c_mapped_user (get_cls st c)) in *.
  unfold region_beg, K_REGION, K_SPACE_SIZE, K_ALIGN, K_USER_MAP, K_FREEARR_OFF, K_PTRARR_RESERVE in *.
  pose proof (Z.div_mod (a_space_beg st) 65536 ltac:(lia)) as D1. pose proof (Z.div_mod mu 262144 ltac:(lia)) as D2.
  pose proof (Z.div_mod ums 262144 ltac:(lia)) as D3.
  assert (A32 : (a_space_beg st + c * 2 ^ 32 + mu) mod 32768 = 0).
  { replace (a_space_beg st + c * 2 ^ 32 + mu)
      with ((2 * (a_space_beg st / 65536) + c * 131072 + 8 * (mu / 262144)) * 32768) by lia. apply Z_mod_mult. }
  assert (U32 : ums mod 32768 = 0).
  { replace ums with ((8 * (ums / 262144)) * 32768) by lia. apply Z_mod_mult. }
  eapply (step_commit NMAX ATOP B6 L6 B8 NL0 NA0 N0 Y0 k Phi st); [exact HPhi| exact HI| lia| | lia| | | reflexivity| reflexivity| reflexivity
         | | | | | | | | exact Hroom].
  - apply mod_32k_4k. exact A32.
  - apply mod_32k_4k. exact U32.
  - left. lia.
  - intros z _. apply carved_put_user; [lia| lia| exact CW1'].
  - intros z Hz. split; [intros Hq; left; exact Hq|]. intros [Hq|Hq]; [exact Hq|]. exfalso.
    unfold K_PTRARR_RESERVE in Hz. destruct AP as [AP|AP]; lia.
  - intros z [H|H].
    + apply carved_put_user in H; [| lia| lia| exact CW1']. destruct H as [H|H]; [left; exact H| right; right; unfold region_beg, K_REGION in H; lia].
    + right. left. exact H.
  - rewrite carved_total_put by lia. cbn [c_mapped_user c_mapped_free_array cls_set_mapped_user]. fold mu.
    change (a_nres (put_cls c (cls_set_mapped_user (mu + ums) (get_cls st c)) st)) with (a_nres st). lia.
  - exact NR.
  - apply Z.le_refl.
  - change (a_nres (put_cls c (cls_set_mapped_user (mu + ums) (get_cls st c)) st)) with (a_nres st).
    rewrite carved_total_put by lia. cbn [c_mapped_user c_mapped_free_array cls_set_mapped_user]. fold mu.
    rewrite (shadow_pages_aligned (a_space_beg st + c * 2 ^ 32 + mu) ums ltac:(lia) A32 Hu U32).
    replace (carved_total st + (mu + ums + c_mapped_free_array (get_cls st c)) - (mu + c_mapped_free_array (get_cls st c))
             + 8 * a_nres st)
      with (carved_total st + 8 * a_nres st + 32768 * (ums / 32768))
      by (pose proof (Z.div_mod ums 32768 ltac:(lia)); lia).
    rewrite div_shadow_add. lia.
Qed.

Theorem step_carve : forall st xs mo RNG A c ums,
  INVX st xs mo RNG A -> akeep st -> 1 <= c <= 31 ->
  0 < ums -> ums mod K_USER_MAP = 0 -> c_mapped_user (get_cls st c) + ums <= K_FREEARR_OFF ->
  room_at (put_cls c (cls_set_mapped_user (c_mapped_user (get_cls st c) + ums) (get_cls st c)) st) xs mo ->
  (nsafeA NMAX (NMmap (region_beg st c + c_mapped_user (get_cls st c)) ums PROT_RW F_FIXED) mo -> StepB.NF (NMmap (region_beg st c + c_mapped_user (get_cls st c)) ums PROT_RW F_FIXED) mo -> D17b.ASU.MokA.MokA.roomA NMAX (NMmap (region_beg st c + c_mapped_user (get_cls st c)) ums PROT_RW F_FIXED) mo -> Phi (NMmap (region_beg st c + c_mapped_user (get_cls st c)) ums PROT_RW F_FIXED) mo) ->
  TSQ RNG A (enode (NMmap (region_beg st c + c_mapped_user (get_cls st c)) ums PROT_RW F_FIXED) (adec_mmap ATOP ums PROT_RW)) mo
    (eQ (fun z RNG' A' mo' => z = region_beg st c + c_mapped_user (get_cls st c)
           /\ INVX (put_cls c (cls_set_mapped_user (c_mapped_user (get_cls st c) + ums) (get_cls st c)) st) xs mo' RNG' A' /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) /\ vm_only mo mo')).
Proof. intros st xs mo RNG A c ums HI HK. exact (step_carve_w st xs mo RNG A c ums HI (proj1 HK) (proj1 (proj2 HK))). Qed.

                                                                                                                   
                          
Theorem step_freearr_w : forall st xs mo RNG A c nm,
  INVX st xs mo RNG A -> addr_ok st -> awf st -> 1 <= c <= 31 ->
  c_mapped_free_array (get_cls st c) < nm -> nm mod K_FREEARR_MAP = 0 -> nm <= K_FREEARR_MAX ->
  room_at (put_cls c (cls_set_mapped_free_array nm (get_cls st c)) st) xs mo ->
  (nsafeA NMAX (NMmap (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c)) (nm - c_mapped_free_array (get_cls st c)) PROT_RW F_FIXED) mo -> StepB.NF (NMmap (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c)) (nm - c_mapped_free_array (get_cls st c)) PROT_RW F_FIXED) mo -> D17b.ASU.MokA.MokA.roomA NMAX (NMmap (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c)) (nm - c_mapped_free_array (get_cls st c)) PROT_RW F_FIXED) mo -> Phi (NMmap (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c)) (nm - c_mapped_free_array (get_cls st c)) PROT_RW F_FIXED) mo) ->
  TSQ RNG A (enode (NMmap (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c))
                          (nm - c_mapped_free_array (get_cls st c)) PROT_RW F_FIXED)
                   (adec_mmap ATOP (nm - c_mapped_free_array (get_cls st c)) PROT_RW)) mo
    (eQ (fun z RNG' A' mo' => z = region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c)
           /\ INVX (put_cls c (cls_set_mapped_free_array nm (get_cls st c)) st) xs mo' RNG' A' /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) /\ vm_only mo mo')).
Proof.
  intros st xs mo RNG A c nm HI AO AW Hc Hlt Hnm Hmax Hroom HPhi.
  destruct (inv_space_facts _ _ _ _ _ HI) as (S1 & S2 & SAL & PA & NR & AP).
  destruct AO as (AO1 & AO2 & AO3 & AO4).
  destruct AW as (_ & _ & _ & _ & _ & AWc). destruct (AWc c Hc) as (CW1 & _ & CW3 & _ & _ & CW6).
  set (mf := c_mapped_free_array (get_cls st c)) in *.
  unfold region_beg, K_REGION, K_SPACE_SIZE, K_ALIGN, K_FREEARR_MAP, K_FREEARR_MAX, K_FREEARR_OFF, K_PTRARR_RESERVE in *.
  pose proof (Z.div_mod (a_space_beg st) 65536 ltac:(lia)) as D1. pose proof (Z.div_mod mf 262144 ltac:(lia)) as D2.
  pose proof (Z.div_mod nm 262144 ltac:(lia)) as D3.
  assert (A32 : (a_space_beg st + c * 2 ^ 32 + 3758096384 + mf) mod 32768 = 0).
  { replace (a_space_beg st + c * 2 ^ 32 + 3758096384 + mf)
      with ((2 * (a_space_beg st / 65536) + c * 131072 + 114688 + 8 * (mf / 262144)) * 32768) by lia. apply Z_mod_mult. }
  assert (L32 : (nm - mf) mod 32768 = 0).
  { replace (nm - mf) with ((8 * (nm / 262144) - 8 * (mf / 262144)) * 32768) by lia. apply Z_mod_mult. }
  eapply (step_commit NMAX ATOP B6 L6 B8 NL0 NA0 N0 Y0 k Phi st); [exact HPhi| exact HI| lia| | lia| | | reflexivity| reflexivity| reflexivity
         | | | | | | | | exact Hroom].
  - apply mod_32k_4k. exact A32.
  - apply mod_32k_4k. exact L32.
  - left. lia.
  - intros z _. rewrite carved_put_fa by (first [exact CW3 | lia]). unfold region_beg, K_REGION, K_FREEARR_OFF.
    split; intros [H|H]; [left; exact H| right; lia| left; exact H| right; lia].
  - intros z Hz. split; [intros Hq; left; exact Hq|]. intros [Hq|Hq]; [exact Hq|]. exfalso.
    unfold K_PTRARR_RESERVE in Hz. destruct AP as [AP|AP]; lia.
  - intros z [H|H].
    + apply carved_put_fa in H; [| lia| lia| exact CW3]. destruct H as [H|H]; [left; exact H| right; right; unfold region_beg, K_REGION, K_FREEARR_OFF in H; lia].
    + right. left. exact H.
  - rewrite carved_total_put by lia. cbn [c_mapped_user c_mapped_free_array cls_set_mapped_free_array]. fold mf.
    change (a_nres (put_cls c (cls_set_mapped_free_array nm (get_cls st c)) st)) with (a_nres st). lia.
  - exact NR.
  - apply Z.le_refl.
  - change (a_nres (put_cls c (cls_set_mapped_free_array nm (get_cls st c)) st)) with (a_nres st).
    rewrite carved_total_put by lia. cbn [c_mapped_user c_mapped_free_array cls_set_mapped_free_array]. fold mf.
    rewrite (shadow_pages_aligned (a_space_beg st + c * 2 ^ 32 + 3758096384 + mf) (nm - mf) ltac:(lia) A32 ltac:(lia) L32).
    replace (carved_total st + (c_mapped_user (get_cls st c) + nm) - (c_mapped_user (get_cls st c) + mf)
             + 8 * a_nres st)
      with (carved_total st + 8 * a_nres st + 32768 * ((nm - mf) / 32768))
      by (pose proof (Z.div_mod (nm - mf) 32768 ltac:(lia)); lia).
    rewrite div_shadow_add. lia.
Qed.

Theorem step_freearr : forall st xs mo RNG A c nm,
  INVX st xs mo RNG A -> akeep st -> 1 <= c <= 31 ->
  c_mapped_free_array (get_cls st c) < nm -> nm mod K_FREEARR_MAP = 0 -> nm <= K_FREEARR_MAX ->
  room_at (put_cls c (cls_set_mapped_free_array nm (get_cls st c)) st) xs mo ->
  (nsafeA NMAX (NMmap (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c)) (nm - c_mapped_free_array (get_cls st c)) PROT_RW F_FIXED) mo -> StepB.NF (NMmap (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c)) (nm - c_mapped_free_array (get_cls st c)) PROT_RW F_FIXED) mo -> D17b.ASU.MokA.MokA.roomA NMAX (NMmap (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c)) (nm - c_mapped_free_array (get_cls st c)) PROT_RW F_FIXED) mo -> Phi (NMmap (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c)) (nm - c_mapped_free_array (get_cls st c)) PROT_RW F_FIXED) mo) ->
  TSQ RNG A (enode (NMmap (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c))
                          (nm - c_mapped_free_array (get_cls st c)) PROT_RW F_FIXED)
                   (adec_mmap ATOP (nm - c_mapped_free_array (get_cls st c)) PROT_RW)) mo
    (eQ (fun z RNG' A' mo' => z = region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c)
           /\ INVX (put_cls c (cls_set_mapped_free_array nm (get_cls st c)) st) xs mo' RNG' A' /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) /\ vm_only mo mo')).
Proof. intros st xs mo RNG A c nm HI HK. exact (step_freearr_w st xs mo RNG A c nm HI (proj1 HK) (proj1 (proj2 HK))). Qed.

                                                                                                                    
                                                     
Theorem step_ptrcommit : forall st xs mo RNG A,
  INVX st xs mo RNG A -> akeep st ->
  8 * (a_nres st + K_CHUNKS_BLOCK) <= K_PTRARR_RESERVE ->
  room_at (set_nres (a_nres st + K_CHUNKS_BLOCK) (set_nsec (a_nsec st + 1) st)) xs mo ->
  (nsafeA NMAX (NMmap (a_ptr_array st + 8 * a_nres st) K_PTRARR_COMMIT PROT_RW F_FIXED) mo -> StepB.NF (NMmap (a_ptr_array st + 8 * a_nres st) K_PTRARR_COMMIT PROT_RW F_FIXED) mo -> D17b.ASU.MokA.MokA.roomA NMAX (NMmap (a_ptr_array st + 8 * a_nres st) K_PTRARR_COMMIT PROT_RW F_FIXED) mo -> Phi (NMmap (a_ptr_array st + 8 * a_nres st) K_PTRARR_COMMIT PROT_RW F_FIXED) mo) ->
  TSQ RNG A (enode (NMmap (a_ptr_array st + 8 * a_nres st) K_PTRARR_COMMIT PROT_RW F_FIXED)
                   (adec_mmap ATOP K_PTRARR_COMMIT PROT_RW)) mo
    (eQ (fun z RNG' A' mo' => z = a_ptr_array st + 8 * a_nres st
           /\ INVX (set_nres (a_nres st + K_CHUNKS_BLOCK) (set_nsec (a_nsec st + 1) st)) xs mo' RNG' A' /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) /\ vm_only mo mo')).
Proof.
  intros st xs mo RNG A HI HK Hcap Hroom HPhi.
  destruct (inv_space_facts _ _ _ _ _ HI) as (S1 & S2 & SAL & PA & NR & AP).
  destruct HK as (AO & AW & _). destruct AO as (AO1 & AO2 & AO3 & AO4).
  destruct AW as (W1 & _ & _ & _ & W5 & _).
  unfold K_CHUNKS_BLOCK, K_PTRARR_RESERVE, K_PTRARR_COMMIT, K_SPACE_SIZE, PG in *.
  pose proof (Z.div_mod (a_ptr_array st) 4096 ltac:(lia)) as D1. pose proof (Z.div_mod (a_nres st) 16384 ltac:(lia)) as D2.
  eapply (step_commit NMAX ATOP B6 L6 B8 NL0 NA0 N0 Y0 k Phi st); [exact HPhi| exact HI| lia| | lia| | | reflexivity| reflexivity| reflexivity
         | | | | | | | | exact Hroom].
  - replace (a_ptr_array st + 8 * a_nres st) with ((a_ptr_array st / 4096 + 2 * (a_nres st / 16384) * 16) * 4096) by lia.
    apply Z_mod_mult.
  - reflexivity.
  - right. unfold K_PTRARR_RESERVE. lia.
  - intros z Hz. split; [intros Hq; left; exact Hq|]. intros [Hq|Hq]; [exact Hq|]. exfalso.
    unfold K_PTRARR_RESERVE in Hz. destruct AP as [AP|AP]; lia.
  - intros z _. unfold ptr_committed, D17b.ASU.MokA.MokInvA.in_rng. cbn [a_ptr_array a_nres set_nres set_nsec]. lia.
  - intros z [H|H]; [left; exact H|]. unfold ptr_committed, D17b.ASU.MokA.MokInvA.in_rng in *. cbn [a_ptr_array a_nres set_nres set_nsec] in H.
    destruct (Z_lt_le_dec z (a_ptr_array st + 8 * a_nres st)) as [L|L]; [right; left; lia| right; right; lia].
  - change (carved_total (set_nres (a_nres st + 16384) (set_nsec (a_nsec st + 1) st))) with (carved_total st).
    cbn [a_nres set_nres]. lia.
  - cbn [a_nres set_nres]. replace (a_nres st + 16384) with (16384 * (a_nres st / 16384 + 1)) by lia.
    rewrite Z.mul_comm. apply Z_mod_mult.
  - cbn [a_nres set_nres]. lia.
  - change (carved_total (set_nres (a_nres st + 16384) (set_nsec (a_nsec st + 1) st))) with (carved_total st).
    cbn [a_nres set_nres].
    assert (SH0 : 0 <= shad (a_ptr_array st + 8 * a_nres st)).
    { unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.div_pos (a_ptr_array st + 8 * a_nres st) 8 ltac:(lia) ltac:(lia)). lia. }
    pose proof (range_pages_length_le (shad (a_ptr_array st + 8 * a_nres st)) (shlen 131072) SH0 ltac:(vm_compute; reflexivity)
                  ltac:(vm_compute; reflexivity)) as RP.
    change (shlen 131072 / 4096) with 4 in RP.
    unfold K_CHUNKS_BLOCK.
    replace (carved_total st + 8 * (a_nres st + 16384))
      with (carved_total st + 8 * a_nres st + 32768 * 4) by ring.
    rewrite div_shadow_add.
    replace (a_nres st + 16384) with (a_nres st + 1 * 16384) by lia. rewrite Z.div_add by lia. lia.
Qed.
End Rows.
