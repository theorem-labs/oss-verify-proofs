                                                                                                                        
                                                                                                                    
                                                                                                                     
                                                                                                                 
                                                                                                                 
                                                               
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 MmXfer.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlanSound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require MainExport.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Module BA := BackingAlgebra.
Module APS := AsanPlanSound.APS.

                          

Lemma mk_seps_cons_inv : forall p l, APS.seps (p :: l) -> Forall (APS.iv_disjoint p) l /\ APS.seps l.
Proof. intros p l H. inversion H; subst. split; assumption. Qed.

Lemma mk_seps_In_disjoint : forall l p q, APS.seps l -> In p l -> In q l -> p <> q -> APS.iv_disjoint p q.
Proof.
  induction l as [|h t IH]; intros p q Hs Hp Hq Hne; [destruct Hp|].
  apply mk_seps_cons_inv in Hs as [Hf Ht].
  destruct Hp as [<-|Hp]; destruct Hq as [<-|Hq].
  - exfalso. exact (Hne eq_refl).
  - exact (proj1 (Forall_forall _ _) Hf q Hq).
  - pose proof (proj1 (Forall_forall _ _) Hf p Hp) as D. unfold APS.iv_disjoint in *. lia.
  - exact (IH p q Ht Hp Hq Hne).
Qed.

Lemma mk_iv_count_rng_split : forall e lo m hi, lo <= m <= hi ->
  BA.iv_count (BA.in_rng lo hi) e = BA.iv_count (BA.in_rng lo m) e + BA.iv_count (BA.in_rng m hi) e.
Proof.
  intros e lo m hi Hm. unfold BA.iv_count. rewrite (BA.zcount_and_split (BA.in_rng lo hi) (BA.in_rng lo m)).
  f_equal.
  - apply BA.zcount_ext. intros x _. unfold BA.in_rng.
    destruct (Z.leb_spec lo x), (Z.ltb_spec x hi), (Z.ltb_spec x m); cbn; try reflexivity; lia.
  - apply BA.zcount_ext. intros x _. unfold BA.in_rng.
    destruct (Z.leb_spec lo x), (Z.ltb_spec x hi), (Z.ltb_spec x m), (Z.leb_spec m x); cbn; try reflexivity; lia.
Qed.

Lemma mk_overlap_sum_split : forall l lo m hi, lo <= m <= hi ->
  BA.overlap_sum l lo hi = BA.overlap_sum l lo m + BA.overlap_sum l m hi.
Proof.
  induction l as [|e l IH]; intros lo m hi Hm; [rewrite !BA.overlap_sum_nil; lia|].
  rewrite !BA.overlap_sum_cons, (IH lo m hi Hm), (mk_iv_count_rng_split e lo m hi Hm). lia.
Qed.

Lemma mk_iv_count_nonneg : forall P e, 0 <= BA.iv_count P e.
Proof. intros. unfold BA.iv_count. apply BA.zcount_nonneg. Qed.

Lemma mk_overlap_sum_empty : forall l lo, BA.overlap_sum l lo lo = 0.
Proof.
  induction l as [|e l IH]; intros lo; [reflexivity|]. rewrite BA.overlap_sum_cons, IH.
  pose proof (BA.iv_count_in_rng_le e lo lo ltac:(lia)). pose proof (mk_iv_count_nonneg (BA.in_rng lo lo) e). lia.
Qed.

Lemma mk_overlap_sum_zero : forall l lo hi,
  Forall (fun q => BA.B q + BA.S q <= lo \/ hi <= BA.B q) l -> BA.overlap_sum l lo hi = 0.
Proof.
  induction l as [|q l IH]; intros lo hi H; [reflexivity|]. apply Forall_cons_iff in H as [Hq H].
  rewrite BA.overlap_sum_cons, (IH lo hi H), BA.iv_count_in_rng_disjoint by exact Hq. lia.
Qed.

                                                                      
Lemma mk_overlap_sum_seps : forall l lo hi, APS.seps l -> lo <= hi -> BA.overlap_sum l lo hi <= hi - lo.
Proof.
  induction l as [|e l IH]; intros lo hi Hs Hlh; [rewrite BA.overlap_sum_nil; lia|].
  apply mk_seps_cons_inv in Hs as [Hf Hs]. rewrite BA.overlap_sum_cons.
  pose proof (BA.B_range e) as Ha. pose proof (BA.S_range e) as Hsz.
  set (m1 := Z.max lo (Z.min hi (BA.B e))). set (m2 := Z.min hi (Z.max lo (BA.B e + BA.S e))).
  assert (Hm : lo <= m1 /\ m1 <= m2 /\ m2 <= hi) by lia.
  rewrite (mk_overlap_sum_split l lo m1 hi) by lia. rewrite (mk_overlap_sum_split l m1 m2 hi) by lia.
  rewrite (mk_iv_count_rng_split e lo m1 hi) by lia. rewrite (mk_iv_count_rng_split e m1 m2 hi) by lia.
  assert (MID : BA.overlap_sum l m1 m2 = 0).
  { destruct (Z.eq_dec m1 m2) as [E|NE]; [rewrite E; apply mk_overlap_sum_empty|].
    apply mk_overlap_sum_zero. eapply Forall_impl; [|exact Hf]. intros q Hq.
    unfold APS.iv_disjoint in Hq. unfold BA.B, BA.S in *. lia. }
  assert (E1 : BA.iv_count (BA.in_rng lo m1) e = 0).
  { destruct (Z.eq_dec lo m1) as [E|NE].
    - rewrite <- E. pose proof (BA.iv_count_in_rng_le e lo lo ltac:(lia)). pose proof (mk_iv_count_nonneg (BA.in_rng lo lo) e). lia.
    - apply BA.iv_count_in_rng_disjoint. lia. }
  assert (E3 : BA.iv_count (BA.in_rng m2 hi) e = 0).
  { destruct (Z.eq_dec m2 hi) as [E|NE].
    - rewrite E. pose proof (BA.iv_count_in_rng_le e hi hi ltac:(lia)). pose proof (mk_iv_count_nonneg (BA.in_rng hi hi) e). lia.
    - apply BA.iv_count_in_rng_disjoint. lia. }
  pose proof (BA.iv_count_in_rng_le e m1 m2 ltac:(lia)).
  pose proof (IH lo m1 Hs ltac:(lia)). pose proof (IH m2 hi Hs ltac:(lia)). lia.
Qed.

                             

Lemma mk_in_iv_subtract : forall a sz lo hi q,
  BA.iv_wf (a, sz) -> lo <= hi -> In q (iv_subtract a sz lo hi) ->
  BA.B (a, sz) <= BA.B q /\ BA.B q + BA.S q <= BA.B (a, sz) + BA.S (a, sz) /\ (BA.B q + BA.S q <= lo \/ hi <= BA.B q).
Proof.
  intros a sz lo hi q Hwf Hlh Hin. unfold BA.iv_wf, BA.B, BA.S in *. cbn [fst snd] in *.
  pose proof (bv_unsigned_in_range 64 a) as Ha. pose proof (bv_unsigned_in_range 64 sz) as Hs. unfold bv_modulus in Ha, Hs.
  unfold iv_subtract in Hin. cbv zeta in Hin. apply in_app_iff in Hin as [Hin|Hin].
  - destruct (Z.ltb_spec (bv_unsigned a) lo); [|destruct Hin]. destruct Hin as [<-|[]]. cbn [fst snd].
    rewrite unsigned_lit by lia. lia.
  - destruct (Z.ltb_spec hi (bv_unsigned a + bv_unsigned sz)); [|destruct Hin]. destruct Hin as [<-|[]]. cbn [fst snd].
    rewrite !unsigned_lit by lia. lia.
Qed.

Lemma mk_in_maps_subtract : forall l lo hi q,
  BA.ivs_wf l -> lo <= hi -> In q (maps_subtract l lo hi) ->
  exists e, In e l /\ BA.B e <= BA.B q /\ BA.B q + BA.S q <= BA.B e + BA.S e /\ (BA.B q + BA.S q <= lo \/ hi <= BA.B q).
Proof.
  induction l as [|[a sz] l IH]; intros lo hi q Hwf Hlh Hin; [destruct Hin|].
  apply BA.ivs_wf_cons_inv in Hwf as [Ha Hl]. cbn [maps_subtract] in Hin. apply in_app_iff in Hin as [Hin|Hin].
  - exists (a, sz). split; [left; reflexivity|]. apply mk_in_iv_subtract; assumption.
  - destruct (IH lo hi q Hl Hlh Hin) as (e & He & H). exists e. split; [right; exact He| exact H].
Qed.

                                                                           
Lemma mk_page_in_maps_subtract : forall l lo hi p,
  BA.ivs_wf l -> lo <= hi ->
  page_in_ranges p (maps_subtract l lo hi) = true ->
  page_in_ranges p l = true /\ (bv_unsigned p + page_size <= lo \/ hi <= bv_unsigned p).
Proof.
  intros l lo hi p Hwf Hlh H.
  unfold page_in_ranges in *. apply existsb_exists in H as (q & Hin & Hp). cbv zeta in Hp.
  apply andb_true_iff in Hp as [P1 P2]. apply Z.leb_le in P1. apply Z.leb_le in P2.
  destruct (mk_in_maps_subtract l lo hi q Hwf Hlh Hin) as (e & He & E1 & E2 & E3). unfold BA.B, BA.S in *.
  pose proof (bv_unsigned_in_range 64 p). assert (PS : 0 < page_size) by (unfold page_size; lia).
  split; [| lia].
  apply existsb_exists. exists e. split; [exact He|]. cbv zeta. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Lemma mk_page_notin_subtract : forall l lo len z,
  BA.ivs_wf l -> 0 <= len -> lo <= z < lo + len -> 0 <= lo -> lo + len <= 2^64 ->
  page_in_ranges (page_base_of z) (maps_subtract l lo (lo + len)) = false.
Proof.
  intros l lo len z Hwf Hlen Hz Hlo Hhi.
  destruct (page_in_ranges (page_base_of z) (maps_subtract l lo (lo + len))) eqn:E; [|reflexivity]. exfalso.
  apply mk_page_in_maps_subtract in E as [_ E]; [| exact Hwf| lia].
  pose proof (page_base_of_range z ltac:(lia)). unfold page_size in *. lia.
Qed.

                                                                      
Lemma mk_region_free_subtract : forall l lo hi x m,
  BA.ivs_wf l -> lo <= hi -> region_free l x m = true -> region_free (maps_subtract l lo hi) x m = true.
Proof.
  intros l lo hi x m Hwf Hlh H.
  assert (G : forall q, In q (maps_subtract l lo hi) ->
                bv_unsigned x + bv_unsigned m <= BA.B q \/ BA.B q + BA.S q <= bv_unsigned x).
  { intros q Hq. destruct (mk_in_maps_subtract l lo hi q Hwf Hlh Hq) as (e & He & E1 & E2 & _).
    destruct e as [eb es]. pose proof (region_free_In l x m eb es H He) as D. unfold BA.B, BA.S in *. cbn [fst snd] in *. lia. }
  clear H. induction (maps_subtract l lo hi) as [|[b s] r IH]; [reflexivity|]. cbn [region_free].
  apply andb_true_iff. split.
  - apply negb_true_iff. unfold iv_overlap. destruct (G (b, s) (or_introl eq_refl)) as [D|D]; unfold BA.B, BA.S in D;
      cbn [fst snd] in D; apply andb_false_iff; [right| left]; apply Z.ltb_ge; lia.
  - apply IH. intros q Hq. apply G. right. exact Hq.
Qed.

                                                                      
Lemma mk_subtract_aligned : forall l lo hi, lo mod 4096 = 0 -> hi mod 4096 = 0 -> 0 <= lo <= hi ->
  BA.ivs_wf l -> (forall q, In q l -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0) ->
  forall q, In q (maps_subtract l lo hi) -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0.
Proof.
  induction l as [|[a sz] l IH]; intros lo hi Hlo Hhi Hlh Hwf Hal q Hq; [destruct Hq|].
  apply BA.ivs_wf_cons_inv in Hwf as [Wa Wl]. cbn [maps_subtract] in Hq. apply in_app_iff in Hq as [Hq|Hq].
  - destruct (Hal (a, sz) (or_introl eq_refl)) as [A1 A2]. cbn [fst snd] in A1, A2.
    unfold BA.iv_wf, BA.B, BA.S in Wa. cbn [fst snd] in Wa.
    pose proof (bv_unsigned_in_range 64 a) as Ra. pose proof (bv_unsigned_in_range 64 sz) as Rs. unfold bv_modulus in Ra, Rs.
    unfold iv_subtract in Hq. cbv zeta in Hq. apply in_app_iff in Hq as [Hq|Hq].
    + destruct (Z.ltb_spec (bv_unsigned a) lo); [|destruct Hq]. destruct Hq as [<-|[]]. cbn [fst snd].
      split; [exact A1|]. rewrite unsigned_lit by lia.
      destruct (Z.min_spec (bv_unsigned sz) (lo - bv_unsigned a)) as [[_ ->]|[_ ->]]; [exact A2| ].
      pose proof (Z.div_mod lo 4096 ltac:(lia)). pose proof (Z.div_mod (bv_unsigned a) 4096 ltac:(lia)).
      replace (lo - bv_unsigned a) with ((lo / 4096 - bv_unsigned a / 4096) * 4096) by lia. apply Z_mod_mult.
    + destruct (Z.ltb_spec hi (bv_unsigned a + bv_unsigned sz)); [|destruct Hq]. destruct Hq as [<-|[]]. cbn [fst snd].
      pose proof (Z.div_mod hi 4096 ltac:(lia)). pose proof (Z.div_mod (bv_unsigned a) 4096 ltac:(lia)).
      pose proof (Z.div_mod (bv_unsigned sz) 4096 ltac:(lia)).
      destruct (Z.max_spec (bv_unsigned a) hi) as [[_ E]|[_ E]]; rewrite E; rewrite !unsigned_lit by lia; split.
      * exact Hhi.
      * replace (bv_unsigned a + bv_unsigned sz - hi) with ((bv_unsigned a / 4096 + bv_unsigned sz / 4096 - hi / 4096) * 4096) by lia.
        apply Z_mod_mult.
      * exact A1.
      * replace (bv_unsigned a + bv_unsigned sz - bv_unsigned a) with (bv_unsigned sz) by lia. exact A2.
  - exact (IH lo hi Hlo Hhi Hlh Wl (fun q Hq => Hal q (or_intror Hq)) q Hq).
Qed.

                                                                     
Lemma mk_in_ivs_covered : forall z l, MainExport.in_ivs z l <-> BA.covered l z = true.
Proof.
  intros z l. unfold MainExport.in_ivs, BA.covered, BA.in_iv, BA.in_rng, BA.B, BA.S. split.
  - intros (iv & Hin & H1 & H2). apply existsb_exists. exists iv. split; [exact Hin|].
    apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
  - intros H. apply existsb_exists in H as (iv & Hin & H). apply andb_true_iff in H as [H1 H2].
    apply Z.leb_le in H1. apply Z.ltb_lt in H2. exists iv. split; [exact Hin| lia].
Qed.

Lemma mk_in_ivs_subtract : forall l lo hi z, BA.ivs_wf l -> lo <= hi ->
  (MainExport.in_ivs z (maps_subtract l lo hi) <-> MainExport.in_ivs z l /\ ~ (lo <= z < hi)).
Proof.
  intros l lo hi z Hwf Hlh. rewrite !mk_in_ivs_covered.
  destruct (BA.maps_subtract_sem l lo hi Hwf Hlh) as (_ & _ & C). rewrite C. unfold BA.in_rng.
  destruct (BA.covered l z); cbn [andb]; [|split; [discriminate| intros [Hc _]; discriminate]].
  destruct (Z.leb_spec lo z) as [L1|L1], (Z.ltb_spec z hi) as [L2|L2]; cbn [andb negb]; split; intros Hx;
    first [ discriminate | (split; [reflexivity| lia]) | reflexivity | (exfalso; destruct Hx as [_ Hx]; apply Hx; lia) ].
Qed.

                                           
Definition commit_post (a n : Z) (mo : Model) : Model :=
  vm_forget_range a (a + n) (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) (Z_to_bv 64 a) (Z_to_bv 64 n)) mo).

Section Commit.
Variables (a n : Z) (mo : Model).
Hypothesis Ha : 0 <= a.
Hypothesis Hn : 0 <= n.
Hypothesis Hhi : a + n < 2^64.

Lemma commit_ua : bv_unsigned (Z_to_bv 64 a) = a.
Proof. apply unsigned_lit. lia. Qed.
Lemma commit_un : bv_unsigned (Z_to_bv 64 n) = n.
Proof. apply unsigned_lit. lia. Qed.

Lemma commit_maps : vm_maps (m_vmmaps (commit_post a n mo)) = vm_maps (m_vmmaps mo).
Proof. reflexivity. Qed.
Lemma commit_reserved : vm_reserved (m_vmmaps (commit_post a n mo)) = vm_reserved (m_vmmaps mo).
Proof. reflexivity. Qed.
Lemma commit_limit : vm_limit (m_vmmaps (commit_post a n mo)) = vm_limit (m_vmmaps mo).
Proof. reflexivity. Qed.
Lemma commit_top : alloc_top (m_vmmaps (commit_post a n mo)) = alloc_top (m_vmmaps mo).
Proof. reflexivity. Qed.
Lemma commit_noaccess : vm_noaccess (m_vmmaps (commit_post a n mo)) = maps_subtract (vm_noaccess (m_vmmaps mo)) a (a + n).
Proof.
  change (maps_subtract (vm_noaccess (m_vmmaps mo)) (bv_unsigned (Z_to_bv 64 a)) (bv_unsigned (Z_to_bv 64 a) + bv_unsigned (Z_to_bv 64 n))
          = maps_subtract (vm_noaccess (m_vmmaps mo)) a (a + n)).
  rewrite commit_ua, commit_un. reflexivity.
Qed.
Lemma commit_lazy : m_vm_lazy (commit_post a n mo) = maps_subtract (m_vm_lazy mo) a (a + n).
Proof. reflexivity. Qed.
Lemma commit_mat : m_vm_materialized mo = [] -> m_vm_materialized (commit_post a n mo) = [].
Proof. intros H. change (List.filter (page_outside_range a (a + n)) (m_vm_materialized mo) = []). rewrite H. reflexivity. Qed.

Lemma commit_wf : BA.model_ivs_wf mo -> BA.model_ivs_wf (commit_post a n mo).
Proof.
  intros Hwf. pose proof Hwf as (Wm & Wn & Wl & Wsp). unfold commit_post.
  apply BA.model_ivs_wf_vm_forget_range; [lia|]. apply BA.model_ivs_wf_with_vmmaps; [exact Hwf| exact Wm| |reflexivity].
  change (BA.ivs_wf (vm_noaccess (m_vmmaps (commit_post a n mo)))). rewrite commit_noaccess.
  apply BA.maps_subtract_wf; [exact Wn| lia].
Qed.

                                                                                      
Lemma commit_nonlazy : BA.model_ivs_wf mo -> m_vm_materialized mo = [] -> APS.seps (vm_maps (m_vmmaps mo)) ->
  nonlazy_bytes (commit_post a n mo) <= nonlazy_bytes mo + n.
Proof.
  intros Hwf Hmat Hs.
  rewrite <- (vm_backing_used_canon mo Hmat), <- (vm_backing_used_canon _ (commit_mat Hmat)).
  eapply Z.le_trans.
  { unfold commit_post. apply BA.backing_forget_commit_le; [exact Hwf| lia| reflexivity|].
    exact commit_noaccess. }
  pose proof (mk_overlap_sum_seps (vm_maps (m_vmmaps mo)) a (a + n) Hs ltac:(lia)). lia.
Qed.

                                                          
Lemma commit_in_noaccess : BA.model_ivs_wf mo -> forall z,
  MainExport.in_ivs z (vm_noaccess (m_vmmaps (commit_post a n mo)))
  <-> MainExport.in_ivs z (vm_noaccess (m_vmmaps mo)) /\ ~ (a <= z < a + n).
Proof.
  intros (Wm & Wn & Wl & Wsp) z. rewrite commit_noaccess. apply mk_in_ivs_subtract; [exact Wn| lia].
Qed.

                                                   
Lemma commit_lazy_sub : BA.model_ivs_wf mo -> forall p,
  page_in_ranges p (m_vm_lazy (commit_post a n mo)) = true -> page_in_ranges p (m_vm_lazy mo) = true.
Proof.
  intros (Wm & Wn & Wl & Wsp) p H. rewrite commit_lazy in H. apply mk_page_in_maps_subtract in H as [H _]; [exact H| exact Wl| lia].
Qed.

                                                                                                             
Lemma commit_owned : BA.model_ivs_wf mo -> noaccess_pages_owned (m_vmmaps mo) ->
  noaccess_pages_owned (m_vmmaps (commit_post a n mo)).
Proof.
  intros (Wm & Wn & Wl & Wsp) Hown. pose proof (noaccess_pages_owned_nonzero _ Hown) as NZ.
  unfold vm_noaccess_entries_nonzero in NZ.
  intros a' n' Hin. rewrite commit_noaccess in Hin. split.
  - exact (maps_subtract_nonzero _ a (a + n) NZ a' n' Hin).
  - intros x Hx. destruct (mk_in_maps_subtract _ a (a + n) (a', n') Wn ltac:(lia) Hin) as ([eb es] & He & E1 & E2 & _).
    unfold BA.B, BA.S in *. cbn [fst snd] in *.
    destruct (Hown eb es He) as [_ Ho]. exact (Ho x ltac:(lia)).
Qed.

                                                
Lemma commit_range_nolazy : BA.model_ivs_wf mo -> forall z, a <= z < a + n ->
  page_in_ranges (page_base_of z) (m_vm_lazy (commit_post a n mo)) = false.
Proof.
  intros (Wm & Wn & Wl & Wsp) z Hz. rewrite commit_lazy. apply mk_page_notin_subtract; [exact Wl| lia| lia| lia| lia].
Qed.
End Commit.

                                                                                      
Lemma mk_backing_forget_span_le : forall m h' lo hi e,
  BA.model_ivs_wf m -> lo <= hi -> hi <= 2^64 ->
  BA.B e = lo -> BA.S e = hi - lo ->
  vm_maps h' = e :: maps_subtract (vm_maps (m_vmmaps m)) lo hi ->
  vm_noaccess h' = maps_subtract (vm_noaccess (m_vmmaps m)) lo hi ->
  vm_backing_used (vm_forget_range lo hi (with_vmmaps h' m)) <= vm_backing_used m + (hi - lo).
Proof.
  intros m h' lo hi e Hwf Hlh Hhi HB HS Hmaps Hna.
  pose proof Hwf as (Wm & Wn & Wl & _).
  destruct (BA.maps_subtract_sem _ lo hi Wm Hlh) as (Wm' & Smm & _).
  assert (He : BA.iv_wf e) by (unfold BA.iv_wf; lia).
  assert (Hwf' : BA.ivs_wf (vm_maps (m_vmmaps (vm_forget_range lo hi (with_vmmaps h' m))))).
  { BackingAlgebra.model_proj. rewrite Hmaps. apply BA.ivs_wf_cons; [exact He | exact Wm']. }
  rewrite (BA.vm_backing_used_sem_maps _ Hwf'), (BA.vm_backing_used_sem _ Hwf).
  BackingAlgebra.model_proj. rewrite Hmaps, Hna.
  destruct (BA.maps_subtract_sem _ lo hi Wn Hlh) as (_ & _ & Cn).
  destruct (BA.maps_subtract_sem _ lo hi Wl Hlh) as (_ & _ & Cl).
  pose proof (BA.filter_length_le (page_outside_range lo hi) (m_vm_materialized m)).
  cbn [BA.sum_count]. rewrite Smm.
  lazymatch goal with |- BA.iv_count ?P e + _ + _ <= _ =>
    assert (E1 : BA.iv_count P e <= hi - lo)
      by (unfold BA.iv_count; rewrite HS; eapply Z.le_trans; [apply BA.zcount_le_len|]; rewrite Z2Nat.id by lia; lia);
    assert (E2 : BA.sum_count (fun x => P x && negb (BA.in_rng lo hi x)) (vm_maps (m_vmmaps m))
                 <= BA.sum_count (fun x => negb (BA.covered (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) x)) (vm_maps (m_vmmaps m)))
      by (apply BA.sum_count_mono; intros x; rewrite !BA.covered_app, Cn, Cl;
          destruct (BA.covered (vm_noaccess (m_vmmaps m)) x), (BA.covered (m_vm_lazy m) x), (BA.in_rng lo hi x); cbn; congruence)
  end.
  unfold page_size in *. nia.
Qed.

                                                                                                      
Lemma mk_nonlazy_span_le : forall mo flags a n,
  BA.model_ivs_wf mo -> m_vm_materialized mo = [] ->
  mmap_noreserve_b (Z_to_bv 64 flags) = false -> 0 <= a -> 0 <= n -> a + n < 2^64 ->
  nonlazy_bytes (with_mmap_replacement (Z_to_bv 64 flags) (Z_to_bv 64 a) (Z_to_bv 64 n)
                   (with_vmmaps (mmap_fixed_rw_span_next (m_vmmaps mo) (Z_to_bv 64 a) (Z_to_bv 64 n)) mo))
  <= nonlazy_bytes mo + n.
Proof.
  intros mo flags a n Hwf Hmat Hnr Ha Hn Hhi.
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  assert (Un : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  unfold with_mmap_replacement, with_mmap_backing. rewrite Hnr. rewrite !Ua, !Un.
  rewrite <- (vm_backing_used_canon _ Hmat).
  rewrite <- vm_backing_used_canon by (BackingAlgebra.model_proj; rewrite Hmat; reflexivity).
  eapply Z.le_trans.
  { apply (mk_backing_forget_span_le mo _ a (a + n) (Z_to_bv 64 a, Z_to_bv 64 n));
      [exact Hwf| lia| lia| unfold BA.B; cbn [fst]; exact Ua| unfold BA.S; cbn [snd]; rewrite Un; lia| |];
      unfold mmap_fixed_rw_span_next; cbn [vm_maps vm_noaccess]; rewrite ?Ua, ?Un; reflexivity. }
  lia.
Qed.

                                 
Definition aunion (A : alw) (ps : list word) : alw := fun p => A p \/ In p ps.

Lemma aunion_le : forall A ps, alw_le A (aunion A ps).
Proof. intros A ps p H. left; exact H. Qed.
Lemma aunion_in : forall A ps p, In p ps -> aunion A ps p.
Proof. intros A ps p H. right; exact H. Qed.

Lemma nodup_extend : forall (L ps : list word), List.NoDup L ->
  exists L', List.NoDup L' /\ (length L' <= length L + length ps)%nat /\ (forall p, In p L \/ In p ps -> In p L').
Proof.
  intros L ps N. induction ps as [|q ps IH].
  - exists L. split; [exact N|]. split; [cbn; lia|]. intros p [H|[]]; exact H.
  - destruct IH as (L' & N' & Hlen & HL').
    destruct (in_dec (fun x y => bv_eq_dec _ x y) q L') as [Hin|Hnin].
    + exists L'. split; [exact N'|]. split; [cbn; lia|].
      intros p [H|[<-|H]]; [apply HL'; left; exact H| exact Hin| apply HL'; right; exact H].
    + exists (q :: L'). split; [constructor; [exact Hnin| exact N']|]. split; [cbn; lia|].
      intros p [H|[<-|H]]; [right; apply HL'; left; exact H| left; reflexivity| right; apply HL'; right; exact H].
Qed.

Fixpoint pages_from (p0 : Z) (n : nat) : list word :=
  match n with O => [] | Datatypes.S n' => Z_to_bv 64 p0 :: pages_from (p0 + 4096) n' end.

Lemma pages_from_length : forall p0 n, length (pages_from p0 n) = n.
Proof. intros p0 n. revert p0. induction n; intros; cbn; [reflexivity|]. rewrite IHn. reflexivity. Qed.

Lemma pages_from_in : forall p0 n (i : nat), (i < n)%nat -> In (Z_to_bv 64 (p0 + 4096 * Z.of_nat i)) (pages_from p0 n).
Proof.
  intros p0 n. revert p0. induction n as [|n IH]; intros p0 i Hi; [lia|]. cbn. destruct i as [|i].
  - left. f_equal. lia.
  - right. replace (p0 + 4096 * Z.of_nat (Datatypes.S i)) with (p0 + 4096 + 4096 * Z.of_nat i) by lia. apply IH. lia.
Qed.

                                                    
Definition range_pages (lo len : Z) : list word :=
  pages_from (lo / 4096 * 4096) (Z.to_nat ((lo + len - 1) / 4096 - lo / 4096 + 1)).

Lemma range_pages_spec : forall lo len z, 0 <= lo -> lo <= z < lo + len ->
  In (page_base_of z) (range_pages lo len).
Proof.
  intros lo len z Hlo Hz. unfold range_pages, page_base_of, page_size.
  pose proof (Z.div_mod lo 4096 ltac:(lia)). pose proof (Z.mod_pos_bound lo 4096 ltac:(lia)).
  pose proof (Z.div_mod z 4096 ltac:(lia)). pose proof (Z.mod_pos_bound z 4096 ltac:(lia)).
  pose proof (Z.div_mod (lo + len - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (lo + len - 1) 4096 ltac:(lia)).
  assert (D1 : lo / 4096 <= z / 4096) by (apply Z.div_le_mono; lia).
  assert (D2 : z / 4096 <= (lo + len - 1) / 4096) by (apply Z.div_le_mono; lia).
  replace (z / 4096 * 4096) with (lo / 4096 * 4096 + 4096 * Z.of_nat (Z.to_nat (z / 4096 - lo / 4096))) by lia.
  apply pages_from_in. lia.
Qed.

                                                                                   
Lemma range_pages_length_aligned : forall lo len, 0 <= lo -> lo mod 4096 = 0 -> 0 < len -> len mod 4096 = 0 ->
  Z.of_nat (length (range_pages lo len)) = len / 4096.
Proof.
  intros lo len Hlo Hal Hlen Hl. unfold range_pages. rewrite pages_from_length.
  pose proof (Z.div_mod lo 4096 ltac:(lia)). pose proof (Z.div_mod len 4096 ltac:(lia)).
  pose proof (Z.div_mod (lo + len - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (lo + len - 1) 4096 ltac:(lia)).
  rewrite Z2Nat.id; lia.
Qed.

                                                                           
Lemma range_pages_length_le : forall lo len, 0 <= lo -> 0 < len -> len mod 4096 = 0 ->
  Z.of_nat (length (range_pages lo len)) <= len / 4096 + 1.
Proof.
  intros lo len Hlo Hlen Hl. unfold range_pages. rewrite pages_from_length.
  pose proof (Z.div_mod lo 4096 ltac:(lia)). pose proof (Z.mod_pos_bound lo 4096 ltac:(lia)).
  pose proof (Z.div_mod len 4096 ltac:(lia)).
  pose proof (Z.div_mod (lo + len - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (lo + len - 1) 4096 ltac:(lia)).
  rewrite Z2Nat.id; lia.
Qed.

                                                                                 
Lemma cover_union : forall (A : alw) (L ps : list word), List.NoDup L -> (forall p, A p -> In p L) ->
  exists L', List.NoDup L' /\ (length L' <= length L + length ps)%nat /\ (forall p, aunion A ps p -> In p L').
Proof.
  intros A L ps N HL. destruct (nodup_extend L ps N) as (L' & N' & Hlen & HL').
  exists L'. split; [exact N'|]. split; [exact Hlen|]. intros p [H|H]; apply HL'; [left; apply HL; exact H| right; exact H].
Qed.
