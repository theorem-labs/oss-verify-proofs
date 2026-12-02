From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState ITree Nodes Decode RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanCtrlSt AsanQTot AsanQTotM AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 ModelX NodesA TsafeQA.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStepE.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStepF2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require AMallocKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokInvA MokKernA MokInvXA MokStepB MokStepE MokStepF MokStepF2 AMallocKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HwFaA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStepC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokRulesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require StepB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma pcb_w : forall H s, awf s -> HighWaterA.hw_ok H s -> HwFaA.fa_ok s -> PCB H s.
Proof.
  intros H s AW HW F c Hc. destruct AW as (_ & _ & _ & _ & _ & W6). destruct (W6 c Hc) as (W1 & _).
  specialize (HW c Hc). specialize (F c Hc).
  pose proof (size_of_class_ge32 c Hc) as S32. unfold HwFaA.cls_carve_max. cbv zeta.
  assert (D : c_allocated_user (get_cls s c) / size_of_class c
              <= ((H c + max_cached c / 2) * size_of_class c + K_USER_MAP) / size_of_class c)
    by (apply Z.div_le_mono; lia).
  lia.
Qed.

Definition xr (xc : list achunk) : list (Z * Z) := flat_map sec_iv xc.

Lemma xr_sec : forall mb ms n l, xr (CSec mb ms n :: l) = (mb, mb + ms) :: xr l.
Proof. reflexivity. Qed.

Lemma xr_app : forall l1 l2, xr (l1 ++ l2) = xr l1 ++ xr l2.
Proof. intros l1 l2. unfold xr. apply flat_map_app. Qed.

Fixpoint porder (bs : list abatch) : list achunk :=
  match bs with [] => [] | b :: bs' => rev (b_chunks b) ++ porder bs' end.

Lemma porder_perm : forall bs, Permutation (porder bs) (flat_map b_chunks bs).
Proof.
  induction bs as [|b bs IH]; cbn [porder flat_map]; [apply Permutation_refl|].
  apply Permutation_app; [apply Permutation_sym, Permutation_rev| exact IH].
Qed.

Lemma fold_add_appF : forall l l', fold_right Z.add 0 (l ++ l') = fold_right Z.add 0 l + fold_right Z.add 0 l'.
Proof. intros l l'. induction l as [|x l IH]; cbn [app fold_right]; lia. Qed.

Lemma sec_totalx_cons : forall st iv xs, sec_totalx st (iv :: xs) = sec_totalx st xs + (snd iv - fst iv).
Proof. intros st iv xs. unfold sec_totalx, secs. rewrite !map_app, !fold_add_appF. cbn [map fold_right]. lia. Qed.

Definition gt (AV : list (Z * Z)) (ATOP : Z) {R} (P : R -> Prop) (t : AM R) : Prop := exists n, gtotal AV ATOP P t n.

Lemma gt_vis : forall AV ATOP R (P : R -> Prop) e (kk : Z -> AM R) a,
  gt AV ATOP P (SVis e kk) -> good_answer AV ATOP e a -> gt AV ATOP P (kk a).
Proof.
  intros AV ATOP R P e kk a [n G] Ha. destruct n as [|n]; cbn [gtotal] in G; [destruct G|].
  destruct G as [_ G]. exists n. exact (G a Ha).
Qed.

Lemma gt_undef : forall AV ATOP R (P : R -> Prop) w (t : AM R), gt AV ATOP P (aundef_ w t) -> False.
Proof.
  intros AV ATOP R P w t [n G]. unfold aundef_ in G. destruct n as [|n]; cbn [gtotal] in G; [exact G|].
  destruct G as [[a Ha] _]. exact Ha.
Qed.

Lemma gt_ret : forall AV ATOP R (P : R -> Prop) r, gt AV ATOP P (SRet r) -> P r.
Proof. intros AV ATOP R P r [n G]. destruct n; exact G. Qed.

Lemma awf_init_cache : forall s, awf s -> awf (init_cache s).
Proof.
  intros s W. unfold init_cache. destruct (a_cinit s) eqn:E; [exact W|].
  change (awf (set_cinit true s)).
  destruct W as (W1 & W2 & W3 & W4 & W5 & W6).
  refine (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 _))))).
  intros c Hc. change (get_cls (set_cinit true s) c) with (get_cls s c).
  eapply cls_wf_mono; [| exact (W6 c Hc)]. unfold max_count. rewrite E. cbn [a_cinit set_cinit].
  pose proof (max_cached_range c). lia.
Qed.

Lemma secs_init_cacheF : forall st xs, secs (init_cache st) xs = secs st xs.
Proof. intros st xs. unfold init_cache. destruct (a_cinit st); reflexivity. Qed.

Lemma big_kext : forall B6 L6 B8 N0 Y0 st xs mo, mok_kext B6 L6 B8 N0 Y0 st xs mo ->
  forall iv, In iv (secs st xs) -> 2 * page_size <= snd iv - fst iv.
Proof.
  intros B6 L6 B8 N0 Y0 st xs mo X [mb e] Hi.
  destruct (mx_place _ _ _ _ _ _ _ _ X mb e Hi) as (_ & _ & _ & _ & _ & P6). cbn [fst snd]. unfold page_size. lia.
Qed.

Lemma nr_fixedF : forall a len p, D17b.ASU.MokA.MokA.noNR (NMmap a len p F_FIXED).
Proof. intros a len p. exact f_fixed_nr. Qed.

Lemma no_errF : forall a, 0 <= a < TWO64 - 4096 -> is_err a = false.
Proof. intros a Ha. unfold is_err. apply Z.ltb_ge. lia. Qed.

Lemma invx_set_nsec : forall B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A v,
  INVX B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A -> INVX B6 L6 B8 NL0 NA0 N0 Y0 k (set_nsec v st) xs mo RNG A.
Proof.
  intros B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A v (K & X & F).
  split; [destruct K; constructor; assumption| split; [destruct X; constructor; assumption| destruct F; constructor; assumption]].
Qed.

Lemma held_nonneg : forall st xs nb c, 0 <= nb -> 0 <= held st xs nb c.
Proof.
  intros st xs nb c Hnb. unfold held, nbat. pose proof (nprim_nonneg c (achunks st ++ xs)).
  destruct (c =? K_BATCH_CLASS); lia.
Qed.

Lemma ahwx_of_acapx : forall st xs nb, acapx st xs nb -> HighWaterA.ahwx st xs nb.
Proof. intros st xs nb (_ & _ & _ & A4) c Hc. destruct (A4 c Hc) as (E & _). symmetry. exact E. Qed.

Lemma cnt_of_awf : forall st, awf st -> HwFaA.cnt_ok st.
Proof. intros st AW c Hc. exact (proj2 (proj2 (awf_cls st c AW Hc))). Qed.

Lemma secs_perm_chunks : forall s s' xc xc', Permutation (achunks s ++ xc) (achunks s' ++ xc') ->
  Permutation (secs s' (xr xc')) (secs s (xr xc)).
Proof.
  intros s s' xc xc' HP. unfold secs, asec_ranges, xr. rewrite <- !flat_map_app. apply Permutation_flat_map.
  apply Permutation_sym. exact HP.
Qed.

Lemma held_rkeep : forall s s1 xs nb c, rkeep s s1 -> held s1 xs nb c = held s xs nb c.
Proof. intros s s1 xs nb c RK. unfold held. rewrite (achunks_rkeep _ _ RK), (nbat_rkeep _ _ RK). reflexivity. Qed.

Lemma achunks_newbatch : forall b ch n x,
  Permutation (achunks b ++ [ch]) (achunks (set_qloc (a_qloc b ++ [mkABatch 1 n [ch]]) x b) ++ []).
Proof.
  intros b ch n x. unfold achunks. cbn [a_live a_qloc a_qglob set_qloc]. rewrite app_nil_r, <- app_assoc.
  apply Permutation_app_head. rewrite !flat_map_app. cbn [flat_map b_chunks app]. rewrite <- !app_assoc.
  apply Permutation_app_head. apply Permutation_app_comm.
Qed.

Lemma minv_strip_vm_only' : forall mo mo', minv (strip mo) -> vm_only mo mo' -> minv (strip mo') /\ m_halted mo' = m_halted mo.
Proof.
  intros mo mo' Hm Hv. split.
  - apply (minv_vm_only (strip mo) (strip mo')); [| exact Hm].
    unfold vm_only in Hv |- *. unfold strip. cbn.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    repeat split; first [ assumption | reflexivity | (intros; reflexivity) | idtac ].
  - exact (proj1 (proj2 (proj2 Hv))).
Qed.

Lemma mah_move : forall mo mo', vm_only mo mo' -> m_vm_materialized mo' = [] ->
  minvA mo /\ m_halted mo = None -> minvA mo' /\ m_halted mo' = None.
Proof.
  intros mo mo' V Hmat [[Hm _] Hh]. destruct (minv_strip_vm_only' mo mo' Hm V) as [Hm' Hh'].
  split; [split; assumption| rewrite Hh'; exact Hh].
Qed.

Lemma gpart_of_gtotalF : forall AV ATOP R (P : R -> Prop) t n, gtotal AV ATOP P t n -> HighWaterA.gpart AV ATOP P t.
Proof.
  intros AV ATOP R P t. induction t as [r|e kk IH]; intros n G; cbn [gtotal HighWaterA.gpart] in *; [exact G|].
  destruct n as [|n]; [destruct G|]. destruct G as [_ G]. intros a Ha. exact (IH a n (G a Ha)).
Qed.

Definition pop_after {R} (c : Z) (K : astate -> bool -> AM R) (st1 : astate) : AM R :=
  let size := size_of_class c in
  let r1 := get_cls st1 c in
  let new_cnt := (c_mapped_user r1 - c_allocated_user r1) / size in
  let total_freed := c_num_freed r1 + new_cnt in
  ensure_free_array st1 c total_freed (fun st2 ok =>
    if negb ok then K st2 false else
    let r2 := get_cls st2 c in
    K (put_cls c (cls_set_allocated_user (c_allocated_user r2 + new_cnt * size) (cls_set_num_freed total_freed r2)) st2) true).

Lemma pop_eq : forall R st c requested (K : astate -> bool -> AM R),
  populate_free_array st c requested K =
  (let size := size_of_class c in
   let r := get_cls st c in
   let total_user := c_allocated_user r + requested * size in
   if total_user <=? c_mapped_user r then pop_after c K st else
   let ums := rup (total_user - c_mapped_user r) K_USER_MAP in
   if K_FREEARR_OFF <? c_mapped_user r + ums then aundef_ (UCheck 705) (K st false)
   else if UWIN <? c_mapped_user r + ums + 64 then aundef_ (UCheck 706) (K st false)
   else
   let beg := region_beg st c + c_mapped_user r in
   ev (AMmap beg ums PROT_RW F_FIXED) (fun a =>
     if negb (fixed_answer_ok beg a) then aundef_ UBadAnswer (K st false)
     else if is_err a then K st false
     else pop_after c K (put_cls c (cls_set_mapped_user (c_mapped_user r + ums) r) st))).
Proof. reflexivity. Qed.

Section FreeWalk.
Variables (NMAX : nat) (ATOP : Z) (AV : list (Z * Z)) (B6 L6 B8 NL0 NA0 N0 Y0 : Z) (H : Z -> Z).
Variables (CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX lim VL k : Z).
Variable Phi : node -> Model -> Prop.
Variable M : Model -> Prop.
Hypothesis PH : forall n mo, M mo -> D17b.ASU.MokA.MokA.noNR n -> nsafeA NMAX n mo -> StepB.NF n mo -> D17b.ASU.MokA.MokA.roomA NMAX n mo ->
  Phi n mo.
Hypothesis MV : forall mo mo', vm_only mo mo' -> m_vm_materialized mo' = [] -> M mo -> M mo'.
Hypothesis CAP : CAPC H CARVE_MAX.
Hypothesis RM : ROOM_MAX NMAX NL0 NA0 N0 Y0 CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX lim.
Hypothesis LV : lim <= VL.
Hypothesis K0 : 0 <= k <= K_SEC.
Local Notation TSQ := (tsafeQ node nstepA Phi D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX)).
Local Notation INVX := (INVX B6 L6 B8 NL0 NA0 N0 Y0 k).
Local Notation room_at := (room_at NMAX NL0 NA0 k).
Local Notation gt := (gt AV ATOP).

Definition WS (s : astate) (xc : list achunk) (nb : Z) (mo : Model) (RNG : footprint) (A : alw) : Prop :=
  INVX s (xr xc) mo RNG A /\ M mo /\ vm_limit (m_vmmaps mo) = VL
  /\ addr_ok s /\ awf s /\ acapx s xc nb /\ HighWaterA.hw_ok H s /\ HwFaA.fa_ok s
  /\ 8 * a_nres s <= PTR_MAX /\ sec_totalx s (xr xc) <= SEC_MAX.

Lemma invx_mat : forall st xs mo RNG A, INVX st xs mo RNG A -> m_vm_materialized mo = [].
Proof. intros st xs mo RNG A (_ & X & _). exact (proj2 (mx_wf _ _ _ _ _ _ _ _ X)). Qed.

Lemma room_g : forall s xs mo, vm_limit (m_vmmaps mo) = VL ->
  (forall iv, In iv (secs s xs) -> 2 * page_size <= snd iv - fst iv) ->
  PCB H s -> 8 * a_nres s <= PTR_MAX -> sec_totalx s xs <= SEC_MAX -> 0 <= a_nres s -> room_at s xs mo.
Proof.
  intros s xs mo HV BG PC PW SW N0'.
  exact (room_of_within NMAX NL0 NA0 N0 Y0 CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX lim k s xs mo RM ltac:(lia)
           (conj (CAP s PC) (conj PW SW)) K0 N0' BG).
Qed.

Lemma room_ws : forall s xc nb mo RNG A, WS s xc nb mo RNG A -> room_at s (xr xc) mo.
Proof.
  intros s xc nb mo RNG A (HI & _ & HV & _ & AW & _ & HW & FA & PW & SW).
  apply room_g; [exact HV| | exact (pcb_w H s AW HW FA)| exact PW| exact SW| exact (proj1 AW)].
  destruct HI as (_ & X & _). exact (big_kext _ _ _ _ _ _ _ _ X).
Qed.

Lemma acct_ws : forall s xc nb mo RNG A, WS s xc nb mo RNG A -> acct_ok NMAX RNG A mo.
Proof.
  intros s xc nb mo RNG A W. pose proof (room_ws s xc nb mo RNG A W) as (R1 & R2).
  destruct W as ((Kk & X & F) & _).
  exact (acct_of_inv NMAX B6 L6 B8 NL0 NA0 N0 Y0 k s (xr xc) mo RNG A Kk X F R1 R2).
Qed.

Lemma good_fixed : forall a len, 0 < a < TWO64 - 4096 -> good_answer AV ATOP (AMmap a len PROT_RW F_FIXED) a.
Proof.
  intros a len Ha. cbn [good_answer]. replace (a =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  split; [reflexivity| apply no_errF; lia].
Qed.

Theorem walk_cd : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) (P : R -> Prop) s c xc nb xc' nb' mo RNG A
    (K : astate -> AM R),
  WS s xc nb mo RNG A -> 1 <= c <= 31 ->
  (forall c', held s xc nb c' = held s xc' nb' c' + (if c' =? c then 1 else 0)) ->
  Forall chunk_ok xc' -> nsecs xc' = nsecs xc -> 0 <= nb' -> xr xc' = xr xc ->
  gt P (cache_dealloc s c K) ->
  (forall mo' RNG' A', WS (cache_dealloc_st s c) xc' nb' mo' RNG' A' -> gt P (K (cache_dealloc_st s c)) ->
     TSQ RNG' A' (aembed ATOP (K (cache_dealloc_st s c))) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (cache_dealloc s c K)) mo (eQ Q).
Proof.
  intros R Q P s c xc nb xc' nb' mo RNG A K W Hc HH Hok Hns Hnb Exr G HK.
  pose proof W as (HI & HM & HV & AO & AW & AC & HW & FA & PW & SW).
  destruct (acapx_cache_dealloc s c xc nb xc' nb' AO AW Hc AC HH Hok Hns Hnb) as (AO' & AW' & AC' & _).
  pose proof (ahwx_of_acapx s xc nb AC) as AH.
  assert (NB0 : 0 <= nb) by exact (proj1 (proj2 (proj2 AC))).
  assert (FA' : HwFaA.fa_ok (cache_dealloc_st s c))
    by exact (proj2 (HwFaA.cf_cache_dealloc s c xc nb Hc NB0 AH (conj (cnt_of_awf s AW) FA))).
  assert (HW' : HighWaterA.hw_ok H (cache_dealloc_st s c))
    by exact (HighWaterA.hw_ok_mkeep H s _ (HighWaterA.mkeep_cache_dealloc s c) HW).
  pose proof (rkeep_cache_dealloc s c) as RK.
  assert (SE : secs (cache_dealloc_st s c) (xr xc') = secs s (xr xc)).
  { unfold secs, asec_ranges. rewrite (achunks_rkeep _ _ RK), Exr. reflexivity. }
  assert (NR' : a_nres (cache_dealloc_st s c) = a_nres s) by exact (proj2 (rkeep_nsec_cache_dealloc s c)).
  assert (WX : forall s1 mo1 RNG1 A1, INVX s1 (xr xc) mo1 RNG1 A1 -> same_core s1 (cache_dealloc_st s c) ->
                 secs s1 (xr xc) = secs s (xr xc) -> M mo1 -> vm_limit (m_vmmaps mo1) = VL ->
                 WS (cache_dealloc_st s c) xc' nb' mo1 RNG1 A1).
  { intros s1 mo1 RNG1 A1 HI1 SC1 SE1 HM1 HV1.
    refine (conj _ (conj HM1 (conj HV1 (conj AO' (conj AW' (conj AC' (conj HW' (conj FA' (conj _ _))))))))).
    - eapply invx_perm; [exact HI1| exact SC1|]. rewrite SE, SE1. apply Permutation_refl.
    - rewrite NR'. exact PW.
    - unfold sec_totalx. rewrite SE. exact SW. }
  assert (SE0 : forall s1, rkeep s s1 -> secs s1 (xr xc) = secs s (xr xc)).
  { intros s1 RK1. unfold secs, asec_ranges. rewrite (achunks_rkeep _ _ RK1). reflexivity. }
  assert (SCX : forall s1 r, same_core s s1 -> c_mapped_user r = c_mapped_user (get_cls s1 c) ->
                  c_mapped_free_array r = c_mapped_free_array (get_cls s1 c) -> same_core s (put_cls c r s1)).
  { intros s1 r SC1 U F. eapply core_trans; [exact SC1| apply core_put; assumption]. }
  pose proof (core_init_cache s) as SCI.
  assert (HI0 : INVX (init_cache s) (xr xc) mo RNG A).
  { eapply invx_perm; [exact HI| exact SCI|]. rewrite secs_init_cacheF. apply Permutation_refl. }
  unfold cache_dealloc_st in WX, HK. unfold cache_dealloc in G |- *. cbv zeta in WX, HK, G |- *.
  destruct (c_count (get_cls (init_cache s) c) =? max_count (init_cache s) c) eqn:E.
  2:{  
    apply HK; [| exact G].
    apply (WX s mo RNG A HI); [apply core_trans with (init_cache s); [exact SCI| apply core_put; reflexivity]| reflexivity|
                               exact HM| exact HV]. }
  apply Z.eqb_eq in E.
  unfold ensure_free_array in G |- *. cbv zeta in G |- *.
  set (s1 := init_cache s) in *. set (r := get_cls s1 c) in *.
  set (nf := c_num_freed r + max_count s1 c / 2) in *.
  destruct (nf * 4 <=? c_mapped_free_array r) eqn:E1.
  {  
    rewrite (ensure_st_have s1 c nf ltac:(apply Z.leb_le; exact E1)) in WX, HK. cbn [negb] in G |- *.
    apply HK; [| exact G].
    apply (WX s mo RNG A HI); [apply SCX; [exact SCI| reflexivity| reflexivity]| reflexivity| exact HM| exact HV]. }
  apply Z.leb_gt in E1.
  rewrite (ensure_st_grow s1 c nf E1) in WX, HK.
  destruct (K_FREEARR_MAX <? rup (nf * 4) K_FREEARR_MAP) eqn:E2.
  { exfalso. exact (gt_undef _ _ _ _ _ _ G). }
  apply Z.ltb_ge in E2.
  set (nm := rup (nf * 4) K_FREEARR_MAP) in *.
  set (sf := put_cls c (cls_set_mapped_free_array nm r) s1) in *.
  assert (NM1 : nf * 4 <= nm) by (apply rup_ge; unfold K_FREEARR_MAP; lia).
  assert (NM2 : nm mod K_FREEARR_MAP = 0) by (unfold nm, rup; rewrite Z.mod_mul; [reflexivity| unfold K_FREEARR_MAP; lia]).
  assert (Er : r = get_cls s c) by (unfold r, s1; apply get_cls_init_cache).
  assert (Emc : max_count s1 c = max_cached c) by (unfold s1; apply max_count_init_cache).
  pose proof (size_of_class_ge32 c Hc) as S32. pose proof (max_cached_range c) as MCR.
  assert (RKf : rkeep s sf) by (eapply rkeep_trans; [apply rkeep_init_cache| apply rkeep_put]).
  assert (NFB : nf <= ((H c + max_cached c / 2) * size_of_class c + K_USER_MAP) / size_of_class c + 8).
  { pose proof (AH c Hc) as A1. pose proof (held_nonneg s xc nb c NB0) as H0. pose proof (HW c Hc) as HWc.
    destruct (AW) as (_ & _ & _ & _ & _ & W6). destruct (W6 c Hc) as (CW1 & _).
    assert (C2 : c_count (get_cls s c) = max_cached c) by (rewrite <- Er, <- Emc; exact E).
    assert (MH : max_cached c / 2 <= max_cached c) by (apply Z.div_le_upper_bound; lia).
    assert (nf * size_of_class c <= (H c + max_cached c / 2) * size_of_class c + K_USER_MAP).
    { unfold nf. rewrite Emc, Er. nia. }
    assert (nf <= ((H c + max_cached c / 2) * size_of_class c + K_USER_MAP) / size_of_class c)
      by (apply Z.div_le_lower_bound; lia).
    lia. }
  assert (PCf : PCB H sf).
  { intros c' Hc'. unfold sf. destruct (Z.eq_dec c' c) as [->|NE].
    - rewrite get_put_eq. cbn [c_mapped_user c_mapped_free_array cls_set_mapped_free_array].
      pose proof (HwFaA.rup_fa nf ((H c + max_cached c / 2) * size_of_class c + K_USER_MAP) (size_of_class c)
                    ltac:(lia) NFB) as RF.
      pose proof (HW c Hc) as HWc. rewrite <- Er in HWc. unfold HwFaA.cls_carve_max. cbv zeta. fold nm in RF. lia.
    - rewrite get_put_ne by (intros Ec; apply NE; congruence). unfold s1. rewrite get_cls_init_cache.
      exact (pcb_w H s AW HW FA c' Hc'). }
  assert (SEf : secs sf (xr xc) = secs s (xr xc)) by exact (SE0 sf RKf).
  assert (NRf : a_nres sf = a_nres s) by exact (proj1 (proj2 (proj2 RKf))).
  assert (RS : room_at sf (xr xc) mo).
  { apply room_g; [exact HV| | exact PCf| rewrite NRf; exact PW| unfold sec_totalx; rewrite SEf; exact SW|
                   rewrite NRf; exact (proj1 AW)].
    rewrite SEf. destruct HI as (_ & X & _). exact (big_kext _ _ _ _ _ _ _ _ X). }
  pose proof AO as (O1 & O2 & _).
  pose proof AW as (_ & _ & _ & _ & _ & W6). destruct (W6 c Hc) as (_ & _ & V3 & _).
  assert (CB : 0 < region_beg s1 c + K_FREEARR_OFF + c_mapped_free_array r < TWO64 - 4096).
  { unfold s1. rewrite region_beg_init_cache. rewrite Er. rewrite Er in E1.
    unfold region_beg, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, TWO64 in *. lia. }
  unfold ev in G |- *. rewrite aembed_vis. cbn [aev_tree].
  eapply tsafeQ_ebind.
  { apply (D17b.ASU.MokA.MokStepC.step_freearr_w NMAX ATOP B6 L6 B8 NL0 NA0 N0 Y0 k Phi s1 (xr xc) mo RNG A c nm HI0
             (proj2 (addr_ok_ic s) AO) (awf_init_cache s AW) Hc (Z.lt_le_trans _ _ _ E1 NM1) NM2 E2 RS).
    exact (PH _ _ HM (nr_fixedF _ _ _)). }
  intros z RNG' A' mo' _ (Ez & HI' & LIM' & VO'). subst z. cbv beta.
  pose proof (gt_vis _ _ _ _ _ _ _ G (good_fixed _ (nm - c_mapped_free_array r) CB)) as G1. cbv beta in G1.
  rewrite fixed_answer_ok_self in G1 |- *. rewrite (no_errF (region_beg s1 c + K_FREEARR_OFF + c_mapped_free_array r) ltac:(lia)) in G1 |- *.
  cbn [negb] in G1 |- *.
  apply HK; [| exact G1].
  apply (WX sf mo' RNG' A' HI'); [apply core_put; reflexivity| exact SEf| exact (MV _ _ VO' (invx_mat _ _ _ _ _ HI') HM)|
                                  rewrite LIM'; exact HV].
Qed.

Theorem walk_ld : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) (P : R -> Prop) s mb ms n xc0 nb mo RNG A
    (K : astate -> AM R),
  WS s (CSec mb ms n :: xc0) nb mo RNG A -> gt P (large_dealloc s mb ms K) ->
  (forall mo' RNG' A', WS (large_dealloc_st s) xc0 nb mo' RNG' A' -> gt P (K (large_dealloc_st s)) ->
     TSQ RNG' A' (aembed ATOP (K (large_dealloc_st s))) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (large_dealloc s mb ms K)) mo (eQ Q).
Proof.
  intros R Q P s mb ms n xc0 nb mo RNG A K W G HK.
  pose proof (room_ws _ _ _ _ _ _ W) as (R1 & R2).
  pose proof W as (HI & HM & HV & AO & AW & AC & HW & FA & PW & SW).
  rewrite xr_sec in HI, SW, R1, R2.
  destruct (acapx_large_dealloc s mb ms n xc0 nb AO AW AC) as (AO' & AW' & AC').
  assert (BIG : 2 * page_size <= mb + ms - mb).
  { destruct HI as (_ & X & _). apply (big_kext _ _ _ _ _ _ _ _ X (mb, mb + ms)).
    unfold secs. apply in_app_iff. right. left. reflexivity. }
  assert (Hin : In (mb, mb + ms) (secs s ((mb, mb + ms) :: xr xc0))) by (unfold secs; apply in_app_iff; right; left; reflexivity).
  assert (UNMAP : forall RNG1 A1 mo1, INVX s ((mb, mb + ms) :: xr xc0) mo1 RNG1 A1 -> M mo1 ->
                    vm_limit (m_vmmaps mo1) = VL ->
                    (forall p, A1 p -> bv_unsigned p < rup (Z.shiftr mb 3 + SHADOW_OFF) PG
                                       \/ rdn (Z.shiftr (mb + ms) 3 + SHADOW_OFF) PG <= bv_unsigned p) ->
                    gt P (ev (AMunmap mb ms) (fun r =>
                        if r =? 0 then K (set_nsec (a_nsec s - 1) s)
                        else if is_err r then aundef_ USpin (K (set_nsec (a_nsec s - 1) s))
                        else aundef_ UBadAnswer (K (set_nsec (a_nsec s - 1) s)))) ->
                    TSQ RNG1 A1 (aembed ATOP (ev (AMunmap mb ms) (fun r =>
                        if r =? 0 then K (set_nsec (a_nsec s - 1) s)
                        else if is_err r then aundef_ USpin (K (set_nsec (a_nsec s - 1) s))
                        else aundef_ UBadAnswer (K (set_nsec (a_nsec s - 1) s))))) mo1 (eQ Q)).
  { intros RNG1 A1 mo1 HI1 HM1 L1 HA1 G1. unfold ev in G1 |- *. rewrite aembed_vis. cbn [aev_tree].
    eapply tsafeQ_ebind.
    - apply (step_unmap NMAX B6 L6 B8 NL0 NA0 N0 Y0 Phi k s (xr xc0) mo1 RNG1 A1 mb ms HI1 HA1).
      + split; [rewrite L1, <- HV; exact R1| exact R2].
      + intros N1 N2 N3. apply PH; [exact HM1| exact I| exact N1| exact N2| exact N3].
    - intros r RNG2 A2 mo2 _ (-> & HI2 & L2 & V2). cbn [Z.eqb].
      pose proof (gt_vis _ _ _ _ _ _ 0 G1 eq_refl) as G2. cbn beta iota in G2. cbn [Z.eqb] in G2.
      apply HK; [| exact G2].
      refine (conj _ (conj (MV _ _ V2 (invx_mat _ _ _ _ _ HI2) HM1) (conj (eq_trans L2 L1)
               (conj AO' (conj AW' (conj AC' (conj HW (conj FA (conj PW _))))))))).
      + apply invx_set_nsec. exact HI2.
      + change (sec_totalx (large_dealloc_st s) (xr xc0)) with (sec_totalx s (xr xc0)).
        rewrite sec_totalx_cons in SW. cbn [fst snd] in SW. unfold page_size in BIG. lia. }
  unfold large_dealloc, poison0, release_shadow in G |- *. cbv zeta in G |- *.
  destruct (rup (Z.shiftr mb 3 + SHADOW_OFF) PG <? rdn (Z.shiftr (mb + ms) 3 + SHADOW_OFF) PG) eqn:Hbe.
  - apply Z.ltb_lt in Hbe. unfold ev at 1. rewrite aembed_vis. cbn [aev_tree].
    pose proof (gt_vis _ _ _ _ _ _ 0 G I) as GU. cbv beta in GU.
    eapply tsafeQ_ebind.
    + exact (step_release NMAX B6 L6 B8 NL0 NA0 N0 Y0 Phi k s _ mo RNG A mb (mb + ms)
               ltac:(intros N1 N2 N3; apply PH; [exact HM| exact I| exact N1| exact N2| exact N3]) HI Hin Hbe (conj R1 R2)).
    + intros z RNG1 A1 mo1 _ (HI1 & L1 & HA1 & V1).
      apply UNMAP; [exact HI1| exact (MV _ _ V1 (invx_mat _ _ _ _ _ HI1) HM)| rewrite L1; exact HV| exact HA1| exact GU].
  - apply Z.ltb_ge in Hbe. apply UNMAP; [exact HI| exact HM| exact HV| | exact G].
    intros p _. lia.
Qed.

Theorem walk_rc : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) (P : R -> Prop) s ch xc0 nb mo RNG A
    (K : astate -> AM R),
  WS s (ch :: xc0) nb mo RNG A -> gt P (recycle_chunk s ch K) ->
  (forall mo' RNG' A', WS (recycle_chunk_st s ch) xc0 nb mo' RNG' A' -> gt P (K (recycle_chunk_st s ch)) ->
     TSQ RNG' A' (aembed ATOP (K (recycle_chunk_st s ch))) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (recycle_chunk s ch K)) mo (eQ Q).
Proof.
  intros R Q P s [c n|mb ms n] xc0 nb mo RNG A K W G HK; cbn [recycle_chunk recycle_chunk_st] in G, HK |- *.
  - pose proof W as (_ & _ & _ & _ & _ & AC & _).
    pose proof AC as (A1 & _ & A3 & _).
    apply Forall_app in A1 as [_ A12]. apply Forall_cons_iff in A12 as [Hc Hok].
    apply (walk_cd Q P s c (CPrim c n :: xc0) nb xc0 nb mo RNG A K W Hc); [| exact Hok| | exact A3| reflexivity|
                                                                          exact G| exact HK].
    + intros c'. unfold held. rewrite !nprim_app, nprim_cons. cbn [cprim].
      destruct (Z.eqb_spec c c'), (Z.eqb_spec c' c); cbv beta iota; lia.
    + rewrite nsecs_cons. cbn [csec]. lia.
  - exact (walk_ld Q P s mb ms n xc0 nb mo RNG A K W G HK).
Qed.

Theorem walk_rcs : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) (P : R -> Prop) l s xc0 nb mo RNG A
    (K : astate -> AM R),
  WS s (l ++ xc0) nb mo RNG A -> gt P (recycle_chunks s l K) ->
  (forall mo' RNG' A', WS (recycle_chunks_st s l) xc0 nb mo' RNG' A' -> gt P (K (recycle_chunks_st s l)) ->
     TSQ RNG' A' (aembed ATOP (K (recycle_chunks_st s l))) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (recycle_chunks s l K)) mo (eQ Q).
Proof.
  intros R Q P l. induction l as [|ch l IH]; intros s xc0 nb mo RNG A K W G HK;
    cbn [recycle_chunks recycle_chunks_st app] in W, G, HK |- *.
  - exact (HK mo RNG A W G).
  - apply (walk_rc Q P s ch (l ++ xc0) nb mo RNG A); [exact W| exact G|].
    intros mo1 RNG1 A1 W1 G1. exact (IH _ xc0 nb mo1 RNG1 A1 K W1 G1 HK).
Qed.

Theorem walk_dr : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) (P : R -> Prop) bs s xc0 nb0 mo RNG A
    (K : astate -> AM R),
  WS s (porder bs ++ xc0) (Z.of_nat (length bs) + nb0) mo RNG A -> 0 <= nb0 -> gt P (do_recycle s bs K) ->
  (forall mo' RNG' A', WS (do_recycle_st s bs) xc0 nb0 mo' RNG' A' -> gt P (K (do_recycle_st s bs)) ->
     TSQ RNG' A' (aembed ATOP (K (do_recycle_st s bs))) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (do_recycle s bs K)) mo (eQ Q).
Proof.
  intros R Q P bs. induction bs as [|b bs IH]; intros s xc0 nb0 mo RNG A K W Hnb G HK;
    cbn [do_recycle do_recycle_st porder app length] in W, G, HK |- *.
  - replace (Z.of_nat 0 + nb0) with nb0 in W by lia. exact (HK mo RNG A W G).
  - rewrite <- app_assoc in W.
    apply (walk_rcs Q P (rev (b_chunks b)) s (porder bs ++ xc0) (Z.of_nat (S (length bs)) + nb0) mo RNG A);
      [exact W| exact G|].
    intros mo1 RNG1 A1 W1 G1.
    pose proof W1 as (_ & _ & _ & _ & _ & AC1 & _).
    apply (walk_cd Q P _ K_BATCH_CLASS (porder bs ++ xc0) (Z.of_nat (S (length bs)) + nb0) (porder bs ++ xc0)
             (Z.of_nat (length bs) + nb0) mo1 RNG1 A1 _ W1 ltac:(unfold K_BATCH_CLASS; lia));
      [| exact (acapx_ok_tail _ _ _ AC1)| reflexivity| lia| reflexivity| exact G1|].
    + intros c'. unfold held. destruct (Z.eqb_spec c' K_BATCH_CLASS); cbv beta iota; lia.
    + intros mo2 RNG2 A2 W2 G2. exact (IH _ xc0 nb0 mo2 RNG2 A2 K W2 Hnb G2 HK).
Qed.

Lemma ws_move : forall s s' xc xc' nb nb' mo RNG A,
  WS s xc nb mo RNG A -> same_core s s' -> (forall c, get_cls s' c = get_cls s c) -> a_nsec s' = a_nsec s ->
  addr_ok s' -> awf s' -> Permutation (achunks s ++ xc) (achunks s' ++ xc') -> nbat s + nb = nbat s' + nb' ->
  0 <= nb' -> WS s' xc' nb' mo RNG A.
Proof.
  intros s s' xc xc' nb nb' mo RNG A (HI & HM & HV & AO & AW & AC & HW & FA & PW & SW) SC GC NS AO' AW' HP HB Hnb.
  pose proof (secs_perm_chunks s s' xc xc' HP) as PS.
  refine (conj _ (conj HM (conj HV (conj AO' (conj AW' (conj _ (conj _ (conj _ (conj _ _))))))))).
  - exact (invx_perm B6 L6 B8 NL0 NA0 N0 Y0 k s s' (xr xc) (xr xc') mo RNG A HI SC PS).
  - exact (acapx_move s s' xc nb xc' nb' GC NS HP HB Hnb AC).
  - intros c Hc. rewrite GC. exact (HW c Hc).
  - intros c Hc. rewrite GC. exact (FA c Hc).
  - destruct SC as (_ & _ & E3 & _). rewrite E3. exact PW.
  - unfold sec_totalx. rewrite (sum_perm _ _ (fun iv => snd iv - fst iv) PS). exact SW.
Qed.

Lemma ws_cls : forall s s1 c r' xc nb xc' nb' mo RNG A mo' RNG' A',
  WS s xc nb mo RNG A -> 1 <= c <= 31 -> rkeep s s1 -> (forall c0, get_cls s1 c0 = get_cls s c0) ->
  (forall c0, max_count s c0 <= max_count s1 c0) -> a_nsec s1 = a_nsec s -> addr_ok s1 ->
  INVX (put_cls c r' s1) (xr xc') mo' RNG' A' -> M mo' -> vm_limit (m_vmmaps mo') = VL ->
  Permutation (xr xc') (xr xc) -> Forall chunk_ok xc' -> nsecs xc' = nsecs xc -> 0 <= nb' ->
  (forall c0, c0 <> c -> held s xc' nb' c0 = held s xc nb c0) ->
  cls_wf (max_count s1 c) r' -> cls_cap r' (held s xc' nb' c) (size_of_class c) ->
  c_mapped_user r' <= (H c + max_cached c / 2) * size_of_class c + K_USER_MAP ->
  c_mapped_free_array r' <= 4 * (c_allocated_user r' / size_of_class c + 8) + K_FREEARR_MAP ->
  WS (put_cls c r' s1) xc' nb' mo' RNG' A'.
Proof.
  intros s s1 c r' xc nb xc' nb' mo RNG A mo' RNG' A' (HI & HM & HV & AO & AW & AC & HW & FA & PW & SW) Hc RK GC MC NS
    AO1 HI' HM' HV' PX Hok Hns Hnb HH WF CC HWc FAc.
  pose proof RK as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9).
  assert (ACH : achunks (put_cls c r' s1) = achunks s) by exact (achunks_rkeep _ _ RK).
  assert (HPC : forall xs nb0 c0, held (put_cls c r' s1) xs nb0 c0 = held s xs nb0 c0).
  { intros xs nb0 c0. unfold held. rewrite ACH. change (nbat (put_cls c r' s1)) with (nbat s1).
    rewrite (nbat_rkeep _ _ RK). reflexivity. }
  assert (GP : forall c0, c <> c0 -> get_cls (put_cls c r' s1) c0 = get_cls s c0).
  { intros c0 NE. rewrite get_put_ne by exact NE. apply GC. }
  refine (conj HI' (conj HM' (conj HV' (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
  - apply (proj2 (addr_ok_pc _ _ _)). exact AO1.
  - destruct AW as (W1 & W2 & W3 & W4 & W5 & W6). unfold awf.
    cbn [a_nres a_nsec a_qloc_bytes a_qglob_bytes a_ptr_array put_cls set_cls].
    rewrite K3, NS, K7, K9, K2. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact W5|].
    intros c0 Hc0. change (max_count (put_cls c r' s1) c0) with (max_count s1 c0).
    destruct (Z.eq_dec c c0) as [<-|NE]; [rewrite get_put_eq; exact WF|].
    rewrite (GP c0 NE). eapply cls_wf_mono; [apply MC| apply W6; exact Hc0].
  - destruct AC as (A1 & A2 & A3 & A4). split; [|split; [|split]].
    + rewrite ACH. apply Forall_app in A1 as [A11 _]. apply Forall_app. split; [exact A11| exact Hok].
    + rewrite ACH, nsecs_app, Hns. change (a_nsec (put_cls c r' s1)) with (a_nsec s1). rewrite NS.
      rewrite nsecs_app in A2. exact A2.
    + exact Hnb.
    + intros c0 Hc0. rewrite HPC. destruct (Z.eq_dec c c0) as [<-|NE]; [rewrite get_put_eq; exact CC|].
      rewrite (GP c0 NE), (HH c0 ltac:(intros E; apply NE; symmetry; exact E)). exact (A4 c0 Hc0).
  - intros c0 Hc0. destruct (Z.eq_dec c c0) as [<-|NE]; [rewrite get_put_eq; exact HWc|].
    rewrite (GP c0 NE). exact (HW c0 Hc0).
  - intros c0 Hc0. destruct (Z.eq_dec c c0) as [<-|NE]; [rewrite get_put_eq; exact FAc|].
    rewrite (GP c0 NE). exact (FA c0 Hc0).
  - change (a_nres (put_cls c r' s1)) with (a_nres s1). rewrite K3. exact PW.
  - assert (PS : Permutation (secs (put_cls c r' s1) (xr xc')) (secs s (xr xc))).
    { unfold secs, asec_ranges. rewrite ACH. apply Permutation_app_head. exact PX. }
    unfold sec_totalx. rewrite (sum_perm _ _ (fun iv => snd iv - fst iv) PS). exact SW.
Qed.

Theorem walk_rec : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) (P : R -> Prop) s min mo RNG A
    (K : astate -> AM R),
  WS s [] 0 mo RNG A -> 0 <= min ->
  a_qglob_bytes s = batches_bytes (a_qglob s) -> Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qglob s) ->
  gt P (recycle s min K) ->
  (forall mo' RNG' A', WS (recycle_st s min) [] 0 mo' RNG' A' -> gt P (K (recycle_st s min)) ->
     TSQ RNG' A' (aembed ATOP (K (recycle_st s min))) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (recycle s min K)) mo (eQ Q).
Proof.
  intros R Q P s min mo RNG A K W Hmin HB HF G HK.
  destruct (recycle_split s min) as [[rest b2] bs] eqn:ES.
  destruct (recycle_split_facts s min rest b2 bs ES Hmin HB HF) as (P1 & L1 & B1 & B2 & W1 & _).
  pose proof (bb_lb _ HF) as LB.
  assert (EQ : recycle s min K = do_recycle (set_qglob rest b2 s) bs K)
    by (rewrite recycle_eq by (rewrite ?ES; cbn [fst snd]; lia); rewrite ES; reflexivity).
  assert (EQS : recycle_st s min = do_recycle_st (set_qglob rest b2 s) bs) by (unfold recycle_st; rewrite ES; reflexivity).
  rewrite EQ in G |- *. rewrite EQS in HK.
  apply (walk_dr Q P bs (set_qglob rest b2 s) [] 0 mo RNG A K); [| lia| exact G| exact HK].
  rewrite Z.add_0_r.
  assert (PA : Permutation (achunks s ++ []) (achunks (set_qglob rest b2 s) ++ (porder bs ++ []))).
  { unfold achunks. cbn [a_live a_qloc a_qglob set_qglob]. rewrite !app_nil_r, !flat_map_app, <- !app_assoc.
    apply Permutation_app_head. apply Permutation_app_head. eapply Permutation_trans; [exact P1|].
    apply Permutation_app_head. apply Permutation_sym. apply porder_perm. }
  pose proof W as (_ & _ & _ & AO & AW & _).
  apply (ws_move s _ [] _ 0 _ mo RNG A W); [exact (core_refl s)| reflexivity| reflexivity| exact AO| | exact PA| | lia].
  - destruct AW as (W1' & W2' & W3' & W4' & W5' & W6').
    pose proof (bb_lb _ W1) as LB1.
    unfold awf. cbn [a_nres a_nsec a_qloc_bytes a_qglob_bytes a_ptr_array set_qglob]. unfold Q_BATCH_BYTES in *.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact W5'|]. intros c Hc. exact (W6' c Hc).
  - unfold nbat. cbn [a_qloc a_qglob set_qglob]. rewrite !length_app, L1. lia.
Qed.

Theorem walk_drain : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) (P : R -> Prop) s mo RNG A
    (K : astate -> AM R),
  WS s [] 0 mo RNG A -> qacc s -> gt P (drain s K) ->
  (forall mo' RNG' A', WS (drain_st s) [] 0 mo' RNG' A' -> gt P (K (drain_st s)) ->
     TSQ RNG' A' (aembed ATOP (K (drain_st s))) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (drain s K)) mo (eQ Q).
Proof.
  intros R Q P s mo RNG A K W (HL & HG & HF) G HK.
  assert (DE : drain s K = if Q_MAX <? a_qglob_bytes (drain_xfer s) then recycle (drain_xfer s) Q_MIN K
                           else K (drain_xfer s)) by reflexivity.
  rewrite DE in G |- *. revert G.
  assert (W1 : WS (drain_xfer s) [] 0 mo RNG A).
  { pose proof W as (_ & _ & _ & AO & AW & _).
    apply (ws_move s _ [] [] 0 0 mo RNG A W); [exact (core_refl s)| reflexivity| reflexivity| exact AO| | | | lia].
    - destruct AW as (W1 & W2 & W3 & W4 & W5 & W6). unfold awf, drain_xfer.
      cbn [a_nres a_nsec a_qloc_bytes a_qglob_bytes a_ptr_array set_qglob set_qloc].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact W5|]. intros c Hc. exact (W6 c Hc).
    - rewrite !app_nil_r. apply achunks_xfer.
    - rewrite nbat_xfer. lia. }
  apply Forall_app in HF as [HFl HFg].
  destruct (Z.ltb_spec Q_MAX (a_qglob_bytes (drain_xfer s))) as [OV|NO]; intros G.
  - rewrite (drain_st_rec s ltac:(unfold drain_xfer in OV; cbn [a_qglob_bytes set_qglob] in OV; exact OV)) in HK.
    apply (walk_rec Q P (drain_xfer s) Q_MIN mo RNG A K W1); [unfold Q_MIN; lia| | | exact G| exact HK].
    + unfold drain_xfer. cbn [a_qglob a_qglob_bytes set_qglob set_qloc]. rewrite bb_app. lia.
    + unfold drain_xfer. cbn [a_qglob set_qglob set_qloc]. apply Forall_app. split; assumption.
  - rewrite (drain_st_norec s ltac:(unfold drain_xfer in NO; cbn [a_qglob_bytes set_qglob] in NO; exact NO)) in HK.
    exact (HK mo RNG A W1 G).
Qed.

Theorem walk_pafter : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) (P : R -> Prop) s c xc nb mo RNG A
    (K : astate -> bool -> AM R),
  WS s xc nb mo RNG A -> 1 <= c <= 31 -> c_count (get_cls s c) = 0 -> gt P (pop_after c K s) ->
  (forall r' mo' RNG' A',
     c_num_freed r' = c_num_freed (get_cls s c)
                      + (c_mapped_user (get_cls s c) - c_allocated_user (get_cls s c)) / size_of_class c ->
     c_count r' = 0 -> WS (put_cls c r' s) xc nb mo' RNG' A' -> gt P (K (put_cls c r' s) true) ->
     TSQ RNG' A' (aembed ATOP (K (put_cls c r' s) true)) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (pop_after c K s)) mo (eQ Q).
Proof.
  intros R Q P s c xc nb mo RNG A K W Hc C0 G HK.
  pose proof W as (HI & HM & HV & AO & AW & AC & HW & FA & PW & SW).
  assert (NB0 : 0 <= nb) by exact (proj1 (proj2 (proj2 AC))).
  pose proof (size_of_class_ge32 c Hc) as S32. pose proof (max_cached_range c) as MCR.
  pose proof AW as (_ & _ & _ & _ & _ & W6). destruct (W6 c Hc) as (CW1 & CW2 & CW3 & CW4 & CW5 & CW6).
  pose proof AC as (_ & _ & _ & A4). destruct (A4 c Hc) as (CC1 & CC2 & CC3).
  pose proof (held_nonneg s xc nb c NB0) as H0.
  pose proof (HW c Hc) as HWc. pose proof (FA c Hc) as FAc.
  pose proof (carve_facts (c_mapped_user (get_cls s c) - c_allocated_user (get_cls s c)) (size_of_class c)
                ltac:(lia) ltac:(lia)) as (Q0 & Q1 & Q2).
  pose proof (max_count_le s c) as MCL.
  unfold pop_after, ensure_free_array in G |- *. cbv zeta in G |- *.
  set (r := get_cls s c) in *. set (size := size_of_class c) in *.
  set (nc :=(c_mapped_user r - c_allocated_user r) / size) in *.
  set (tf := c_num_freed r + nc) in *.
  set (u := (H c + max_cached c / 2) * size + K_USER_MAP) in *.
  assert (AL : c_allocated_user r = (c_num_freed r + held s xc nb c) * size) by (rewrite <- CC1, C0; ring).
  assert (HS0 : 0 <= held s xc nb c * size) by (clear - H0 S32; apply Z.mul_nonneg_nonneg; lia).
  assert (TFS : tf * size <= c_mapped_user r) by (clear - Q1 AL HS0; unfold tf; lia).
  assert (TFB : tf <= u / size + 8)
    by (assert (TFB0 : tf <= u / size) by (apply Z.div_le_lower_bound; [clear - S32; lia| clear - TFS HWc; lia]);
        clear - TFB0; lia).
  assert (TFA : tf <= (c_allocated_user r + nc * size) / size + 8)
    by (assert (TFA0 : tf <= (c_allocated_user r + nc * size) / size)
          by (apply Z.div_le_lower_bound; [clear - S32; lia| clear - AL HS0; unfold tf; lia]);
        clear - TFA0; lia).
  assert (TF0 : 0 <= tf) by (unfold tf; clear - CW2 Q0; lia).
  assert (WXIT : forall r' mo' RNG' A', INVX (put_cls c r' s) (xr xc) mo' RNG' A' -> M mo' -> vm_limit (m_vmmaps mo') = VL ->
            c_num_freed r' = tf -> c_count r' = 0 -> c_allocated_user r' = c_allocated_user r + nc * size ->
            c_mapped_user r' = c_mapped_user r -> 0 <= c_mapped_free_array r' ->
            c_mapped_free_array r' mod K_FREEARR_MAP = 0 -> c_mapped_free_array r' <= K_FREEARR_MAX ->
            c_mapped_free_array r' <= 4 * (c_allocated_user r' / size + 8) + K_FREEARR_MAP ->
            WS (put_cls c r' s) xc nb mo' RNG' A').
  { intros r' mo' RNG' A' HI' HM' HV' E1 E2 E3 E4 F1 F2 F3 F4.
    apply (ws_cls s s c r' xc nb xc nb mo RNG A mo' RNG' A' W Hc (rkeep_refl s) (fun _ => eq_refl) (fun _ => Z.le_refl _)
             eq_refl AO HI' HM' HV' (Permutation_refl _) (acapx_ok_tail _ _ _ AC) eq_refl NB0 (fun _ _ => eq_refl)).
    - unfold cls_wf. rewrite E1, E2, E3, E4. split; [clear - CW1 Q1; lia|]. split; [clear - TF0; lia|].
      split; [exact F1|]. split; [lia|]. split; [exact CW5| exact F2].
    - unfold cls_cap. rewrite E1, E2, E3, E4. split; [rewrite AL; unfold tf; fold size; ring|].
      split; [exact CC2| exact F3].
    - rewrite E4. exact HWc.
    - exact F4. }
  destruct (tf * 4 <=? c_mapped_free_array r) eqn:E1.
  {  
    cbn [negb] in G |- *.
    apply HK; [reflexivity| exact C0| | exact G].
    apply WXIT; [| exact HM| exact HV| reflexivity| exact C0| reflexivity| reflexivity| exact CW3| exact CW6| exact CC3|].
    - eapply invx_perm; [exact HI| apply core_put; reflexivity| apply Permutation_refl].
    - cbn [c_mapped_free_array c_allocated_user cls_set_allocated_user cls_set_num_freed].
      eapply HwFaA.fa_mono; [clear - S32; lia| | exact FAc]. clear - Q1; lia. }
  apply Z.leb_gt in E1.
  destruct (K_FREEARR_MAX <? rup (tf * 4) K_FREEARR_MAP) eqn:E2.
  { exfalso. exact (gt_undef _ _ _ _ _ _ G). }
  apply Z.ltb_ge in E2.
  set (nm := rup (tf * 4) K_FREEARR_MAP) in *.
  set (sf := put_cls c (cls_set_mapped_free_array nm r) s) in *.
  assert (NM1 : tf * 4 <= nm) by (apply rup_ge; unfold K_FREEARR_MAP; lia).
  assert (NM2 : nm mod K_FREEARR_MAP = 0) by (unfold nm, rup; rewrite Z.mod_mul; [reflexivity| unfold K_FREEARR_MAP; lia]).
  assert (PCf : PCB H sf).
  { intros c' Hc'. unfold sf. destruct (Z.eq_dec c' c) as [->|NE].
    - rewrite get_put_eq. cbn [c_mapped_user c_mapped_free_array cls_set_mapped_free_array].
      pose proof (HwFaA.rup_fa tf u size ltac:(lia) TFB) as RF. fold nm in RF.
      unfold HwFaA.cls_carve_max. cbv zeta. fold size. fold u. clear - RF HWc; lia.
    - rewrite get_put_ne by (intros Ec; apply NE; congruence). exact (pcb_w H s AW HW FA c' Hc'). }
  assert (RS : room_at sf (xr xc) mo).
  { apply room_g; [exact HV| | exact PCf| exact PW| exact SW| exact (proj1 AW)].
    destruct HI as (_ & X & _). exact (big_kext _ _ _ _ _ _ _ _ X). }
  pose proof AO as (O1 & O2 & _).
  assert (CB : 0 < region_beg s c + K_FREEARR_OFF + c_mapped_free_array r < TWO64 - 4096)
    by (clear - O1 O2 Hc CW3 CC3; unfold region_beg, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, TWO64 in *; lia).
  unfold ev in G |- *. rewrite aembed_vis. cbn [aev_tree].
  eapply tsafeQ_ebind.
  { apply (D17b.ASU.MokA.MokStepC.step_freearr_w NMAX ATOP B6 L6 B8 NL0 NA0 N0 Y0 k Phi s (xr xc) mo RNG A c nm HI AO AW Hc
             (Z.lt_le_trans _ _ _ E1 NM1) NM2 E2 RS).
    exact (PH _ _ HM (nr_fixedF _ _ _)). }
  intros z RNG' A' mo' _ (Ez & HI' & LIM' & VO'). subst z. cbv beta.
  pose proof (gt_vis _ _ _ _ _ _ _ G (good_fixed _ (nm - c_mapped_free_array r) CB)) as G1. cbv beta in G1.
  rewrite fixed_answer_ok_self in G1 |- *.
  rewrite (no_errF (region_beg s c + K_FREEARR_OFF + c_mapped_free_array r) ltac:(lia)) in G1 |- *.
  cbn [negb] in G1 |- *. unfold sf in G1, HI' |- *. rewrite get_put_eq, put_put in G1 |- *.
  apply HK; [reflexivity| exact C0| | exact G1].
  apply WXIT; [| exact (MV _ _ VO' (invx_mat _ _ _ _ _ HI') HM)| rewrite LIM'; exact HV| reflexivity| exact C0|
               reflexivity| reflexivity| | exact NM2| exact E2| ].
  - rewrite <- (put_put s c (cls_set_mapped_free_array nm r)).
    eapply invx_perm; [exact HI'| apply core_put; rewrite get_put_eq; reflexivity| apply Permutation_refl].
  - cbn [c_mapped_free_array cls_set_allocated_user cls_set_num_freed cls_set_mapped_free_array].
    unfold nm, rup. apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; unfold K_FREEARR_MAP; clear - TF0; lia.
  - cbn [c_mapped_free_array c_allocated_user cls_set_allocated_user cls_set_num_freed cls_set_mapped_free_array].
    exact (HwFaA.rup_fa tf (c_allocated_user r + nc * size) size ltac:(lia) TFA).
Qed.

Theorem walk_pop : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) (P : R -> Prop) s c req xc nb mo RNG A
    (K : astate -> bool -> AM R),
  WS s xc nb mo RNG A -> 1 <= c <= 31 -> c_count (get_cls s c) = 0 -> held s xc nb c <= H c -> 0 <= req ->
  c_num_freed (get_cls s c) + req <= max_cached c / 2 -> gt P (populate_free_array s c req K) ->
  (forall r' mo' RNG' A', c_num_freed (get_cls s c) + req <= c_num_freed r' -> c_count r' = 0 ->
     WS (put_cls c r' s) xc nb mo' RNG' A' -> gt P (K (put_cls c r' s) true) ->
     TSQ RNG' A' (aembed ATOP (K (put_cls c r' s) true)) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (populate_free_array s c req K)) mo (eQ Q).
Proof.
  intros R Q P s c req xc nb mo RNG A K W Hc C0 HHc Rq RQ G HK.
  pose proof W as (HI & HM & HV & AO & AW & AC & HW & FA & PW & SW).
  assert (NB0 : 0 <= nb) by exact (proj1 (proj2 (proj2 AC))).
  pose proof (size_of_class_ge32 c Hc) as S32. pose proof (max_cached_range c) as MCR.
  pose proof AW as (_ & _ & _ & _ & _ & W6). destruct (W6 c Hc) as (CW1 & CW2 & CW3 & CW4 & CW5 & CW6).
  pose proof AC as (_ & _ & _ & A4). destruct (A4 c Hc) as (CC1 & CC2 & CC3).
  pose proof (held_nonneg s xc nb c NB0) as H0.
  pose proof (HW c Hc) as HWc. pose proof (FA c Hc) as FAc.
  rewrite pop_eq in G |- *. cbv zeta in G |- *.
  set (r := get_cls s c) in *. set (size := size_of_class c) in *.
  set (u := (H c + max_cached c / 2) * size + K_USER_MAP) in *.
  assert (AL : c_allocated_user r = (c_num_freed r + held s xc nb c) * size) by (rewrite <- CC1, C0; ring).
  assert (TU : c_allocated_user r + req * size <= (H c + max_cached c / 2) * size)
    by (rewrite AL, <- Z.mul_add_distr_r; apply Z.mul_le_mono_nonneg_r; [clear - S32; lia| clear - RQ HHc; lia]).
  destruct (c_allocated_user r + req * size <=? c_mapped_user r) eqn:T.
  {  
    apply Z.leb_le in T.
    apply (walk_pafter Q P s c xc nb mo RNG A K W Hc C0 G).
    intros r' mo' RNG' A' F' C' W' G'. apply HK; [| exact C'| exact W'| exact G'].
    rewrite F'. fold r. fold size.
    assert (req <= (c_mapped_user r - c_allocated_user r) / size) by (apply Z.div_le_lower_bound; lia). lia. }
  apply Z.leb_gt in T.
  set (ums := rup (c_allocated_user r + req * size - c_mapped_user r) K_USER_MAP) in *.
  destruct (K_FREEARR_OFF <? c_mapped_user r + ums) eqn:E1.
  { exfalso. exact (gt_undef _ _ _ _ _ _ G). }
  destruct (UWIN <? c_mapped_user r + ums + 64) eqn:E2.
  { exfalso. exact (gt_undef _ _ _ _ _ _ G). }
  apply Z.ltb_ge in E1. apply Z.ltb_ge in E2.
  assert (U1 : c_allocated_user r + req * size - c_mapped_user r <= ums) by (apply rup_ge; unfold K_USER_MAP; lia).
  assert (U2 : ums mod K_USER_MAP = 0) by (unfold ums, rup; rewrite Z.mod_mul; [reflexivity| unfold K_USER_MAP; lia]).
  assert (U3 : ums <= c_allocated_user r + req * size - c_mapped_user r + K_USER_MAP - 1)
    by (apply rup_le; unfold K_USER_MAP; lia).
  set (sc := put_cls c (cls_set_mapped_user (c_mapped_user r + ums) r) s) in *.
  assert (MU : c_mapped_user r + ums <= u) by (unfold u; clear - U3 TU; lia).
  assert (PCc : PCB H sc).
  { intros c' Hc'. unfold sc. destruct (Z.eq_dec c' c) as [->|NE].
    - rewrite get_put_eq. cbn [c_mapped_user c_mapped_free_array cls_set_mapped_user].
      assert (D : c_allocated_user r / size <= u / size) by (apply Z.div_le_mono; [clear - S32; lia| clear - CW1 HWc; lia]).
      unfold HwFaA.cls_carve_max. cbv zeta. fold size. fold u. clear - MU FAc D; lia.
    - rewrite get_put_ne by (intros Ec; apply NE; congruence). exact (pcb_w H s AW HW FA c' Hc'). }
  assert (RS : room_at sc (xr xc) mo).
  { apply room_g; [exact HV| | exact PCc| exact PW| exact SW| exact (proj1 AW)].
    destruct HI as (_ & X & _). exact (big_kext _ _ _ _ _ _ _ _ X). }
  pose proof AO as (O1 & O2 & _).
  assert (CB : 0 < region_beg s c + c_mapped_user r < TWO64 - 4096)
    by (clear - O1 O2 Hc CW1 CC2; unfold region_beg, K_REGION, K_FREEARR_OFF, TWO64, UWIN in *; lia).
  unfold ev in G |- *. rewrite aembed_vis. cbn [aev_tree].
  eapply tsafeQ_ebind.
  { apply (D17b.ASU.MokA.MokStepC.step_carve_w NMAX ATOP B6 L6 B8 NL0 NA0 N0 Y0 k Phi s (xr xc) mo RNG A c ums HI AO AW Hc
             ltac:(clear - U1 T; lia) U2 E1 RS).
    exact (PH _ _ HM (nr_fixedF _ _ _)). }
  intros z RNG' A' mo' _ (Ez & HI' & LIM' & VO'). subst z. cbv beta.
  pose proof (gt_vis _ _ _ _ _ _ _ G (good_fixed _ ums CB)) as G1. cbv beta in G1.
  rewrite fixed_answer_ok_self in G1 |- *.
  rewrite (no_errF (region_beg s c + c_mapped_user r) ltac:(lia)) in G1 |- *.
  cbn [negb] in G1 |- *.
  assert (Wc : WS sc xc nb mo' RNG' A').
  { apply (ws_cls s s c _ xc nb xc nb mo RNG A mo' RNG' A' W Hc (rkeep_refl s) (fun _ => eq_refl) (fun _ => Z.le_refl _)
             eq_refl AO HI' (MV _ _ VO' (invx_mat _ _ _ _ _ HI') HM) ltac:(rewrite LIM'; exact HV) (Permutation_refl _)
             (acapx_ok_tail _ _ _ AC) eq_refl NB0 (fun _ _ => eq_refl)).
    - pose proof (max_count_le s c) as MCL.
      unfold cls_wf. cbn [c_mapped_user c_allocated_user c_num_freed c_mapped_free_array c_count cls_set_mapped_user].
      unfold ums, size, r in *.
      split; [clear - CW1 U1 T; lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [| exact CW6].
      rewrite Zplus_mod, CW5, U2. reflexivity.
    - unfold cls_cap. cbn [c_mapped_user c_allocated_user c_num_freed c_mapped_free_array c_count cls_set_mapped_user].
      split; [exact CC1|]. split; [unfold ums, size, r in *; lia| exact CC3].
    - cbn [c_mapped_user cls_set_mapped_user]. exact MU.
    - cbn [c_mapped_free_array c_allocated_user cls_set_mapped_user]. exact FAc. }
  apply (walk_pafter Q P sc c xc nb mo' RNG' A' K Wc Hc ltac:(unfold sc; rewrite get_put_eq; exact C0) G1).
  intros r' mo'' RNG'' A'' F' C' W' G'. unfold sc in F', W', G' |- *. rewrite put_put in W', G' |- *.
  apply HK; [| exact C'| exact W'| exact G'].
  rewrite F', get_put_eq. cbn [c_num_freed c_mapped_user c_allocated_user cls_set_mapped_user]. fold r. fold size.
  assert (req <= (c_mapped_user r + ums - c_allocated_user r) / size) by (apply Z.div_le_lower_bound; lia). lia.
Qed.

Theorem walk_ca : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) (P : R -> Prop) s xc nb mo RNG A
    (K : astate -> bool -> AM R),
  WS s xc nb mo RNG A -> held s xc nb K_BATCH_CLASS <= H K_BATCH_CLASS ->
  gt P (cache_alloc s K_BATCH_CLASS K) ->
  (forall s1 r' mo' RNG' A', (s1 = s \/ s1 = init_cache s) ->
     WS (put_cls K_BATCH_CLASS r' s1) xc (nb + 1) mo' RNG' A' -> gt P (K (put_cls K_BATCH_CLASS r' s1) true) ->
     TSQ RNG' A' (aembed ATOP (K (put_cls K_BATCH_CLASS r' s1) true)) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (cache_alloc s K_BATCH_CLASS K)) mo (eQ Q).
Proof.
  intros R Q P s xc nb mo RNG A K W HHB G HK.
  assert (KB : 1 <= K_BATCH_CLASS <= 31) by (unfold K_BATCH_CLASS; lia).
  pose proof batch_class_facts as (Bsz & Bmc & _).
  pose proof W as (HI & HM & HV & AO & AW & AC & HW & FA & PW & SW).
  pose proof AW as (_ & _ & _ & _ & _ & W6). destruct (W6 K_BATCH_CLASS KB) as (CW1 & CW2 & CW3 & CW4 & CW5 & CW6).
  assert (TK : forall b mo1 RNG1 A1 r', WS b xc nb mo1 RNG1 A1 ->
             c_num_freed r' + c_count r' + 1
               = c_num_freed (get_cls b K_BATCH_CLASS) + c_count (get_cls b K_BATCH_CLASS) ->
             c_allocated_user r' = c_allocated_user (get_cls b K_BATCH_CLASS) ->
             c_mapped_user r' = c_mapped_user (get_cls b K_BATCH_CLASS) ->
             c_mapped_free_array r' = c_mapped_free_array (get_cls b K_BATCH_CLASS) ->
             0 <= c_num_freed r' -> 0 <= c_count r' <= max_count b K_BATCH_CLASS ->
             WS (put_cls K_BATCH_CLASS r' b) xc (nb + 1) mo1 RNG1 A1).
  { intros b mo1 RNG1 A1 r' Wb E1 E2 E3 E4 E5 E6.
    pose proof Wb as (HIb & HMb & HVb & AOb & AWb & ACb & HWb & FAb & _).
    pose proof AWb as (_ & _ & _ & _ & _ & W6b). destruct (W6b K_BATCH_CLASS KB) as (B1 & B2 & B3 & B4 & B5 & B6').
    pose proof ACb as (_ & _ & NBb & A4b). destruct (A4b K_BATCH_CLASS KB) as (D1 & D2 & D3).
    apply (ws_cls b b K_BATCH_CLASS r' xc nb xc (nb + 1) mo1 RNG1 A1 mo1 RNG1 A1 Wb KB (rkeep_refl b) (fun _ => eq_refl)
             (fun _ => Z.le_refl _) eq_refl AOb).
    - eapply invx_perm; [exact HIb| apply core_put; [exact E3| exact E4]| apply Permutation_refl].
    - exact HMb.
    - exact HVb.
    - apply Permutation_refl.
    - exact (acapx_ok_tail _ _ _ ACb).
    - reflexivity.
    - lia.
    - intros c0 NE. unfold held. replace (c0 =? K_BATCH_CLASS) with false by (symmetry; apply Z.eqb_neq; exact NE).
      reflexivity.
    - unfold cls_wf. rewrite E2, E3, E4. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [exact B5| exact B6'].
    - unfold cls_cap. rewrite E2, E3, E4. split; [| split; [exact D2| exact D3]].
      assert (HB1 : held b xc (nb + 1) K_BATCH_CLASS = held b xc nb K_BATCH_CLASS + 1)
        by (unfold held; rewrite Z.eqb_refl; lia).
      rewrite HB1, <- D1. f_equal. clear - E1; lia.
    - rewrite E3. exact (HWb K_BATCH_CLASS KB).
    - rewrite E4, E2. exact (FAb K_BATCH_CLASS KB). }
  assert (W0 : WS (init_cache s) xc nb mo RNG A).
  { apply (ws_move s _ xc xc nb nb mo RNG A W (core_init_cache s) (get_cls_init_cache s)
             ltac:(unfold init_cache; destruct (a_cinit s); reflexivity) (proj2 (addr_ok_ic s) AO) (awf_init_cache s AW));
      [| rewrite (nbat_rkeep _ _ (rkeep_init_cache s)); lia| exact (proj1 (proj2 (proj2 AC)))].
    rewrite (achunks_rkeep _ _ (rkeep_init_cache s)). apply Permutation_refl. }
  unfold cache_alloc in G |- *. cbv zeta in G |- *. revert G.
  destruct (Z.ltb_spec 0 (c_count (get_cls s K_BATCH_CLASS))) as [Hpos|Hz]; intros G.
  {  
    apply (HK s _ mo RNG A (or_introl eq_refl)); [| exact G].
    apply TK; [exact W| cbn [c_num_freed c_count cls_set_count]; lia| reflexivity| reflexivity| reflexivity|
               exact CW2| cbn [c_count cls_set_count]; lia]. }
  assert (C0 : c_count (get_cls s K_BATCH_CLASS) = 0) by lia.
  rewrite !max_count_init_cache, !get_cls_init_cache in G |- *.
  assert (NH : max_cached K_BATCH_CLASS / 2 = 1) by (rewrite Bmc; reflexivity).
  revert G.
  destruct (Z.leb_spec (max_cached K_BATCH_CLASS / 2) (c_num_freed (get_cls s K_BATCH_CLASS))) as [Hle|Hgt]; intros G.
  {  
    revert G. destruct (Z.ltb_spec (c_num_freed (get_cls s K_BATCH_CLASS)) (max_cached K_BATCH_CLASS / 2)); [lia|].
    intros G.
    apply (HK (init_cache s) _ mo RNG A (or_intror eq_refl)); [| exact G].
    apply TK; [exact W0| rewrite get_cls_init_cache; cbn [c_num_freed c_count cls_set_count cls_set_num_freed]; lia|
               rewrite get_cls_init_cache; reflexivity| rewrite get_cls_init_cache; reflexivity|
               rewrite get_cls_init_cache; reflexivity| cbn [c_num_freed cls_set_count cls_set_num_freed]; lia|
               rewrite max_count_init_cache, Bmc; cbn [c_count cls_set_count cls_set_num_freed];
               split; vm_compute; intros Hx; discriminate Hx]. }
  apply (walk_pop Q P (init_cache s) K_BATCH_CLASS (max_cached K_BATCH_CLASS / 2 - c_num_freed (get_cls s K_BATCH_CLASS))
           xc nb mo RNG A _ W0 KB); [rewrite get_cls_init_cache; exact C0|
                                     rewrite (held_rkeep s (init_cache s) _ _ _ (rkeep_init_cache s)); exact HHB| lia|
                                     rewrite get_cls_init_cache; lia| exact G|].
  intros r'' mo' RNG' A' F'' C'' W'' G''. rewrite get_cls_init_cache in F''. cbv beta iota in G'' |- *.
  rewrite get_put_eq in G'' |- *. revert G''.
  destruct (Z.ltb_spec (c_num_freed r'') (max_cached K_BATCH_CLASS / 2)); [lia|]. intros G''.
  rewrite put_put in G'' |- *.
  apply (HK (init_cache s) _ mo' RNG' A' (or_intror eq_refl)); [| exact G''].
  rewrite <- (put_put (init_cache s) K_BATCH_CLASS r'').
  apply TK; [exact W''| rewrite get_put_eq; cbn [c_num_freed c_count cls_set_count cls_set_num_freed]; lia|
             rewrite get_put_eq; reflexivity| rewrite get_put_eq; reflexivity| rewrite get_put_eq; reflexivity|
             cbn [c_num_freed cls_set_count cls_set_num_freed]; lia|
             change (max_count (put_cls K_BATCH_CLASS r'' (init_cache s)) K_BATCH_CLASS)
               with (max_count (init_cache s) K_BATCH_CLASS);
             rewrite max_count_init_cache, Bmc; cbn [c_count cls_set_count cls_set_num_freed];
             split; vm_compute; intros Hx; discriminate Hx].
Qed.

Theorem walk_enq : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) (P : R -> Prop) s ch mo RNG A
    (K : astate -> AM R),
  WS s [ch] 0 mo RNG A -> qacc s -> 0 <= chunk_size ch -> held s [ch] 0 K_BATCH_CLASS <= H K_BATCH_CLASS ->
  gt P (enqueue s ch K) ->
  (forall s2 mo' RNG' A', WS s2 [] 0 mo' RNG' A' -> qacc s2 -> gt P (K s2) ->
     TSQ RNG' A' (aembed ATOP (K s2)) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (enqueue s ch K)) mo (eQ Q).
Proof.
  intros R Q P s ch mo RNG A K W (Q1 & Q2 & Q3) Hn HHB G HK.
  unfold enqueue in G |- *. cbv zeta in G |- *.
  assert (NB : gt P (cache_alloc s K_BATCH_CLASS (fun st1 ok =>
                 if negb ok then aundef_ USpin (K st1)
                 else K (set_qloc (a_qloc st1 ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]])
                                  (a_qloc_bytes st1 + chunk_size ch + Q_BATCH_BYTES) st1))) ->
               TSQ RNG A (aembed ATOP (cache_alloc s K_BATCH_CLASS (fun st1 ok =>
                 if negb ok then aundef_ USpin (K st1)
                 else K (set_qloc (a_qloc st1 ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]])
                                  (a_qloc_bytes st1 + chunk_size ch + Q_BATCH_BYTES) st1)))) mo (eQ Q)).
  { intros GN. apply (walk_ca Q P s [ch] 0 mo RNG A _ W HHB GN).
    intros s1 r' mo' RNG' A' E1 W' G'. cbn [negb] in G' |- *.
    set (b := put_cls K_BATCH_CLASS r' s1) in *.
    set (nbt := mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]).
    assert (RK : rkeep s b)
      by (unfold b; eapply rkeep_trans; [destruct E1 as [-> | ->]; [apply rkeep_refl| apply rkeep_init_cache]| apply rkeep_put]).
    pose proof RK as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9).
    pose proof W' as (_ & _ & _ & AOb & AWb & _).
    apply HK; [| | exact G'].
    - apply (ws_move b (set_qloc (a_qloc b ++ [nbt]) (a_qloc_bytes b + chunk_size ch + Q_BATCH_BYTES) b) [ch] []
               (0 + 1) 0 mo' RNG' A' W' (core_refl b) (fun _ => eq_refl) eq_refl AOb);
        [| apply achunks_newbatch| | lia].
      + destruct AWb as (W1 & W2 & W3 & W4 & W5 & W6). unfold awf.
        cbn [a_nres a_nsec a_qloc_bytes a_qglob_bytes a_ptr_array set_qloc].
        split; [lia|]. split; [lia|]. split; [unfold Q_BATCH_BYTES; lia|]. split; [lia|]. split; [exact W5|].
        intros c Hc. exact (W6 c Hc).
      + unfold nbat. cbn [a_qloc a_qglob set_qloc]. rewrite !length_app. cbn [length]. lia.
    - split; [|split].
      + cbn [a_qloc a_qloc_bytes set_qloc]. rewrite bb_app, K6, K7, Q1. cbn [nbt b_size batches_bytes fold_right]. lia.
      + cbn [a_qglob a_qglob_bytes set_qloc]. rewrite K8, K9. exact Q2.
      + cbn [a_qloc a_qglob set_qloc]. rewrite K6, K8. rewrite <- app_assoc.
        apply Forall_app in Q3 as [Q31 Q32]. apply Forall_app. split; [exact Q31|].
        constructor; [cbn [nbt b_size]; unfold Q_BATCH_BYTES in *; lia| exact Q32]. }
  revert G. destruct (rev (a_qloc s)) as [|b0 rl] eqn:ER; intros G; [exact (NB G)|].
  revert G. destruct (b_count b0 =? Q_BATCH) eqn:EF; intros G; [exact (NB G)|].
  assert (QL : a_qloc s = rev rl ++ [b0]) by (rewrite <- (rev_involutive (a_qloc s)), ER; reflexivity).
  set (b' := mkABatch (b_count b0 + 1) (b_size b0 + chunk_size ch) (ch :: b_chunks b0)).
  assert (PA : Permutation (achunks s ++ [ch]) (achunks (set_qloc (rev (b' :: rl)) (a_qloc_bytes s + chunk_size ch) s) ++ [])).
  { unfold achunks. cbn [a_live a_qloc a_qglob set_qloc rev]. rewrite QL, app_nil_r, <- app_assoc.
    apply Permutation_app_head. rewrite !flat_map_app. cbn [flat_map]. unfold b'. cbn [b_chunks].
    rewrite !app_nil_r, <- !app_assoc. cbn [app]. apply Permutation_app_head.
    rewrite app_assoc. apply Permutation_sym, Permutation_cons_append. }
  pose proof W as (_ & _ & _ & AO & AW & _).
  apply HK; [| | exact G].
  - apply (ws_move s (set_qloc (rev (b' :: rl)) (a_qloc_bytes s + chunk_size ch) s) [ch] [] 0 0 mo RNG A W
             (core_refl s) (fun _ => eq_refl) eq_refl AO); [| exact PA| | lia].
    + destruct AW as (W1 & W2 & W3 & W4 & W5 & W6). unfold awf.
      cbn [a_nres a_nsec a_qloc_bytes a_qglob_bytes a_ptr_array set_qloc].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact W5|]. intros c Hc. exact (W6 c Hc).
    + unfold nbat. cbn [a_qloc a_qglob set_qloc rev]. rewrite QL, !length_app. cbn [length]. lia.
  - split; [|split].
    + cbn [a_qloc a_qloc_bytes set_qloc rev]. rewrite Q1, QL, !bb_app. cbn [b' b_size batches_bytes fold_right]. lia.
    + exact Q2.
    + cbn [a_qloc a_qglob set_qloc rev]. rewrite QL in Q3. rewrite <- !app_assoc in Q3 |- *.
      apply Forall_app in Q3 as [Q31 Q32]. apply Forall_cons_iff in Q32 as [Q33 Q34].
      apply Forall_app. split; [exact Q31|]. constructor; [cbn [b' b_size]; lia| exact Q34].
Qed.

Theorem walk_afree : forall (P : astate -> Prop) (Q : astate -> footprint -> alw -> Model -> Prop) st ch p mo RNG A,
  WS st [] 0 mo RNG A -> qinv st -> (a_live st) !! p = Some ch -> 0 <= chunk_size ch <= Q_MAX ->
  held st [] 0 K_BATCH_CLASS <= H K_BATCH_CLASS -> gt P (afree st (Some p)) ->
  (forall s_f mo' RNG' A', WS s_f [] 0 mo' RNG' A' -> P s_f -> Q s_f RNG' A' mo') ->
  TSQ RNG A (aembed ATOP (afree st (Some p))) mo (eQ Q).
Proof.
  intros P Q st ch p mo RNG A W QI Hlive Hn HHB G HQ.
  assert (LEAF : forall s mo' RNG' A', WS s [] 0 mo' RNG' A' -> gt P (aret s) ->
                   TSQ RNG' A' (aembed ATOP (aret s)) mo' (eQ Q)).
  { intros s mo' RNG' A' Ws Gs. unfold aret in Gs |- *. rewrite aembed_ret. apply tsafeQ_ret_ok.
    - exact (acct_ws _ _ _ _ _ _ Ws).
    - exact (HQ s mo' RNG' A' Ws (gt_ret _ _ _ _ _ Gs)). }
  unfold afree in G |- *. rewrite Hlive in G |- *. cbv beta iota zeta in G |- *.
  destruct (chunk_size ch <=? Q_MAX) eqn:EQ; [|apply Z.leb_gt in EQ; lia].
  set (s1 := set_live (delete p (a_live st)) st) in *.
  assert (PL : Permutation (achunks st ++ []) (achunks s1 ++ [ch])).
  { unfold achunks, s1. cbn [a_live a_qloc a_qglob set_live]. rewrite app_nil_r.
    pose proof (map_to_list_delete (a_live st) p ch Hlive) as PM.
    apply (Permutation_map snd) in PM. cbn [map snd] in PM.
    rewrite <- app_assoc. eapply Permutation_trans; [apply Permutation_app_tail; apply Permutation_sym; exact PM|].
    cbn [app]. rewrite app_assoc. apply Permutation_cons_append. }
  pose proof W as (_ & _ & _ & AO & AW & _).
  assert (W1 : WS s1 [ch] 0 mo RNG A)
    by (apply (ws_move st s1 [] [ch] 0 0 mo RNG A W (core_refl st) (fun _ => eq_refl) eq_refl AO AW PL); [reflexivity| lia]).
  assert (QA1 : qacc s1) by exact (qinv_qacc st QI).
  assert (HH1 : held s1 [ch] 0 K_BATCH_CLASS <= H K_BATCH_CLASS).
  { unfold held. rewrite <- (nprim_perm _ _ _ PL). exact HHB. }
  apply (walk_enq Q P s1 ch mo RNG A _ W1 QA1 (proj1 Hn) HH1 G).
  intros s2 mo' RNG' A' W2 QA2 G2. cbv beta in G2 |- *. revert G2.
  destruct (Q_CACHE <? a_qloc_bytes s2); intros G2.
  - apply (walk_drain Q P s2 mo' RNG' A' (fun st3 => aret st3) W2 QA2 G2).
    intros mo3 RNG3 A3 W3 G3. exact (LEAF _ mo3 RNG3 A3 W3 G3).
  - exact (LEAF s2 mo' RNG' A' W2 G2).
Qed.

Theorem walk_top : forall (Q : astate -> footprint -> alw -> Model -> Prop) st mo RNG A p,
  WS st [] 0 mo RNG A -> akeep st -> HighWaterA.ahw st ->
  (forall ch, (a_live st) !! p = Some ch -> 0 <= chunk_size ch <= Q_MAX) ->
  cls_room (get_cls st K_BATCH_CLASS) -> held st [] 0 K_BATCH_CLASS <= H K_BATCH_CLASS ->
  (forall s_f mo' RNG' A', WS s_f [] 0 mo' RNG' A' ->
     (akeep s_f /\ incl (asec_ranges s_f) (asec_ranges st) /\ HighWaterA.ahw s_f /\ HighWaterA.hw_ok H s_f
      /\ HwFaA.fa_ok s_f)
     /\ ((addr_ok s_f /\ awf s_f /\ qinv s_f /\ acap s_f /\ incl (achunks s_f) (achunks st)
          /\ a_next s_f = a_next st /\ a_live s_f = delete p (a_live st)
          /\ a_qloc s_f = a_qloc (afree_qs st p) /\ a_qglob s_f = a_qglob (afree_qs st p))
         /\ (forall c, 1 <= c <= 31 -> carve_ok (size_of_class c) (get_cls st c) (get_cls s_f c))
         /\ a_nres s_f = a_nres st) ->
     Q s_f RNG' A' mo') ->
  TSQ RNG A (aembed ATOP (afree st (Some p))) mo (eQ Q).
Proof.
  intros Q st mo RNG A p W AK AH HSZ CR HB HQ.
  destruct ((a_live st) !! p) as [ch|] eqn:Hlive.
  2:{ unfold afree. rewrite Hlive. rewrite aembed_aundef_. apply tsafeQ_ret_unr. exact (acct_ws _ _ _ _ _ _ W). }
  pose proof AK as (AO & AW & QI & AC & _).
  pose proof W as (_ & _ & _ & _ & _ & _ & HW & FA & _).
  destruct (HwFaA.hw_free_fa AV ATOP st p ch H AK AH HW FA Hlive (HSZ ch eq_refl) CR HB) as [n1 G1].
  destruct (afree_total_x AV ATOP st p ch AO AW QI AC Hlive (HSZ ch eq_refl) CR) as [n2 G2].
  pose proof (HighWaterA.gpart_and AV ATOP _ _ _ _ n1 G1 (gpart_of_gtotalF _ _ _ _ _ n2 G2)) as GG.
  apply (walk_afree _ Q st ch p mo RNG A W QI Hlive (HSZ ch eq_refl) HB (ex_intro _ n1 GG)).
  intros s_f mo' RNG' A' W' Pf. exact (HQ s_f mo' RNG' A' W' Pf).
Qed.

End FreeWalk.

Definition FPRE_W (NMAX : nat) (B6 L6 B8 NL0 NA0 N0 Y0 : Z) (H : Z -> Z) (LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX : Z)
    (st : astate) (mo : Model) (RNG : footprint) (A : alw) (k : Z) (p : aptr) : Prop :=
  ROOM_MAX NMAX NL0 NA0 N0 Y0 CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX LIM /\ LIM <= vm_limit (m_vmmaps mo)
  /\ 0 <= k <= K_SEC
  /\ akeep st /\ HighWaterA.ahw st /\ HighWaterA.hw_ok H st /\ HwFaA.fa_ok st
  /\ minvA mo /\ m_halted mo = None
  /\ (forall ch, (a_live st) !! p = Some ch -> 0 <= chunk_size ch <= Q_MAX)
  /\ cls_room (get_cls st K_BATCH_CLASS) /\ held st [] 0 K_BATCH_CLASS <= H K_BATCH_CLASS
  /\ 8 * a_nres st <= PTR_MAX /\ sec_total st <= SEC_MAX
  /\ kall B6 L6 B8 NL0 N0 Y0 st mo /\ mok_finvy NA0 k st [] mo RNG A.

Theorem afree_safe_w : forall {rc : runConstT} NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX,
  CAPC H CARVE_MAX ->
  D17b.ASU.MokA.MokRulesA.AFREE_SAFE_X NMAX B6 L6 B8 NL0 NA0 N0 Y0 H
    (FPRE_W NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX).
Proof.
  intros rc NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX CAP.
  unfold D17b.ASU.MokA.MokRulesA.AFREE_SAFE_X.
  intros st mo RNG A k p (RM & LIM0 & K0 & AK & AH & HW & FA & MI & HH0 & HSZ & CR & HB & PW & SW & KA & FI).
  pose proof AK as (AO & AW & QI & AC & NF).
  assert (PH : forall n mo0, (minvA mo0 /\ m_halted mo0 = None) -> D17b.ASU.MokA.MokA.noNR n -> nsafeA NMAX n mo0 ->
                 StepB.NF n mo0 -> D17b.ASU.MokA.MokA.roomA NMAX n mo0 -> D17b.ASU.MokA.MokA.PhiA NMAX n mo0).
  { intros n mo0 [Mi Hh] NR S Fn Rn. unfold D17b.ASU.MokA.MokA.PhiA. tauto. }
  apply (walk_top NMAX ATOP [] B6 L6 B8 NL0 NA0 N0 Y0 H CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX LIM
           (vm_limit (m_vmmaps mo)) k (D17b.ASU.MokA.MokA.PhiA NMAX) (fun mo0 => minvA mo0 /\ m_halted mo0 = None) PH mah_move CAP RM
           LIM0 K0); [| exact AK| exact AH| exact HSZ| exact CR| exact HB|].
  - unfold WS. split; [exact (conj (proj1 KA) (conj (proj2 KA) FI))|].
    split; [exact (conj MI HH0)|]. split; [reflexivity|]. split; [exact AO|]. split; [exact AW|]. split; [exact AC|].
    split; [exact HW|]. split; [exact FA|]. split; [exact PW| exact SW].
  - intros s_f mo' RNG' A' W' ((AK' & _ & AH' & HW' & FA') & XP).
    destruct W' as (HI' & [MI' HH'] & HV' & _).
    pose proof XP as ((_ & _ & _ & _ & _ & _ & HL & _) & _).
    unfold D17b.ASU.MokA.MokRulesA.fpost.
    refine (conj (conj (proj1 HI') (proj1 (proj2 HI'))) (conj (proj2 (proj2 HI')) (conj AK' (conj AH' (conj HW'
              (conj HV' (conj MI' (conj HH' (conj FA' (conj _ (conj _ XP))))))))))).
    + rewrite HL. apply lookup_delete_eq.
    + intros q Hq. rewrite HL. apply lookup_delete_ne. congruence.
Qed.
