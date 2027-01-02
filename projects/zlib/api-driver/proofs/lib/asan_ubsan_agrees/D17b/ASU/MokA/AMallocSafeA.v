                                                                  
                                                                                                             
                                                                                                               
                                                                       
                                                                                       
                                                                               
From Stdlib Require Import ZArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanQTot AsanQTotM AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Gap StepB.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokKernA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokInvXA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokStepB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokStepC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokStepD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import AMallocKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require Import AMallocStA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HwFaA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokRulesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Decode NodesMm04.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

                                                                                              
Definition large_post (st : astate) : astate :=
  if a_nsec st =? a_nres st then set_nres (a_nres st + K_CHUNKS_BLOCK) (set_nsec (a_nsec st + 1) st)
  else set_nsec (a_nsec st + 1) st.

                                                                                                
Lemma large_inv : forall H st ch, akeep st -> HighWaterA.ahw st -> HighWaterA.hw_ok H st -> csec ch = true ->
  akeep (fin_st (large_post st) ch) /\ HighWaterA.ahw (fin_st (large_post st) ch)
  /\ HighWaterA.hw_ok H (fin_st (large_post st) ch).
Proof.
  intros H st ch AK AH HW CS. pose proof AK as (AO & AW & Q & AC & NF).
  assert (NF' : nfresh (large_post st)) by (unfold large_post; destruct (_ =? _); exact NF).
  assert (ACH : achunks (large_post st) = achunks st) by (unfold large_post; destruct (_ =? _); reflexivity).
  pose proof (achunks_finish (large_post st) ch NF') as P. rewrite ACH, app_nil_r in P.
  assert (HELD : forall c, held (fin_st (large_post st) ch) [] 0 c = held st [] 0 c).
  { intros c. unfold held. rewrite !app_nil_r.
    assert (NB : nbat (fin_st (large_post st) ch) = nbat st) by (unfold large_post; destruct (_ =? _); reflexivity).
    rewrite NB. f_equal. unfold fin_st. rewrite <- (nprim_perm c _ _ P), nprim_app.
    destruct ch; [discriminate CS|]. rewrite nprim_cons, nprim_nil. cbn [cprim]. lia. }
  assert (GC : forall c, get_cls (fin_st (large_post st) ch) c = get_cls st c)
    by (intros c; unfold large_post; destruct (_ =? _); reflexivity).
  assert (CI : a_cinit (fin_st (large_post st) ch) = a_cinit st) by (unfold large_post; destruct (_ =? _); reflexivity).
  split; [| split].
  - split; [unfold large_post; destruct (_ =? _); exact AO|].
    split.
    { destruct AW as (W1 & W2 & W3 & W4 & W5 & W6). unfold awf.
      assert (R1 : 0 <= a_nres (fin_st (large_post st) ch) /\ 0 <= a_nsec (fin_st (large_post st) ch)
                   /\ 0 <= a_qloc_bytes (fin_st (large_post st) ch) /\ 0 <= a_qglob_bytes (fin_st (large_post st) ch)
                   /\ a_ptr_array (fin_st (large_post st) ch) mod PG = 0)
        by (unfold large_post; destruct (_ =? _); cbn; unfold K_CHUNKS_BLOCK, PG in *; repeat split; lia).
      destruct R1 as (R1 & R2 & R3 & R4 & R5).
      refine (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 _))))).
      intros c Hc. unfold max_count. rewrite CI, GC. exact (W6 c Hc). }
    split; [unfold large_post; destruct (_ =? _); exact Q|].
    split; [| exact (nfresh_finish _ _ NF')].
    destruct AC as (A1 & A2 & A3 & A4).
    split.
    { rewrite app_nil_r. apply Forall_forall. intros x Hx. unfold fin_st in Hx.
      apply (Permutation_in _ (Permutation_sym P)) in Hx. apply in_app_or in Hx as [Hx|[<-|[]]].
      - rewrite Forall_forall in A1. apply A1. rewrite app_nil_r. exact Hx.
      - destruct ch; [discriminate CS| exact I]. }
    split.
    { rewrite app_nil_r. unfold fin_st. rewrite <- (nsecs_perm _ _ P), nsecs_app.
      rewrite app_nil_r in A2. destruct ch; [discriminate CS|]. unfold nsecs at 2. cbn [List.filter csec length].
      unfold large_post. destruct (_ =? _); cbn [a_nsec set_next set_live set_nres set_nsec]; lia. }
    split; [lia|].
    intros c Hc. rewrite HELD, GC. exact (A4 c Hc).
  - intros c Hc. rewrite HELD, GC. exact (AH c Hc).
  - intros c Hc. rewrite GC. exact (HW c Hc).
Qed.

                                                                        
Lemma big_of_place : forall B6 L6 B8 N0 Y0 st xs mo, mok_kext B6 L6 B8 N0 Y0 st xs mo ->
  forall iv, In iv (secs st xs) -> 2 * page_size <= snd iv - fst iv.
Proof.
  intros B6 L6 B8 N0 Y0 st xs mo X [mb e] Hi.
  destruct (mx_place _ _ _ _ _ _ _ _ X mb e Hi) as (_ & _ & _ & _ & _ & P6). cbn [fst snd]. unfold page_size. lia.
Qed.

                                                 
Lemma nr_fixed : forall a len p, D17b.ASU.MokA.MokA.noNR (NMmap a len p F_FIXED).
Proof. intros a len p. exact f_fixed_nr. Qed.

                                                                                 
Lemma invx_mat : forall B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A, INVX B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A ->
  m_vm_materialized mo = [].
Proof. intros B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A (_ & X & _). exact (proj2 (mx_wf _ _ _ _ _ _ _ _ X)). Qed.
Arguments invx_mat {B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A} _.

                                                                                                  
Lemma minvA_move : forall mo mo', vm_only mo mo' -> m_vm_materialized mo' = [] ->
  minvA mo /\ m_halted mo = None -> minvA mo' /\ m_halted mo' = None.
Proof.
                                                                               
                                       
  intros mo mo' V Mt [[Mi _] Hh].
  assert (S : minv (strip mo') /\ m_halted mo' = m_halted mo).
  { split.
    - apply (minv_vm_only (strip mo) (strip mo')); [| exact Mi].
      unfold vm_only in V |- *. unfold strip. cbn.
      repeat match goal with H : _ /\ _ |- _ => destruct H end.
      repeat split; first [ assumption | reflexivity | (intros; reflexivity) | idtac ].
    - exact (proj1 (proj2 (proj2 V))). }
  destruct S as [Mi' Hh']. split; [split; [exact Mi'| exact Mt]| rewrite Hh'; exact Hh].
Qed.

                                                                              
Lemma pcb_of : forall H st, akeep st -> HighWaterA.hw_ok H st -> HwFaA.fa_ok st -> PCB H st.
Proof. intros H st AK HW F c Hc. exact (HwFaA.cls_carved_le H st c AK HW F Hc). Qed.

                                                                                           
Lemma nf_bound : forall H st c, 1 <= c <= 31 -> HighWaterA.ahw st -> 0 <= c_count (get_cls st c) ->
  HighWaterA.hw_ok H st ->
  c_num_freed (get_cls st c) + (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)) / size_of_class c
  <= ((H c + max_cached c / 2) * size_of_class c + K_USER_MAP) / size_of_class c + 8.
Proof.
  intros H st c Hc AH C0 HW.
  pose proof (HwFaA.nf_le_alloc st [] 0 c Hc (Z.le_refl 0) AH C0) as NA.
  pose proof (size_of_class_ge32 c Hc) as S32.
  pose proof (Z.mul_div_le (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)) (size_of_class c)
                ltac:(lia)) as MD.
  specialize (HW c Hc).
  assert (L : c_num_freed (get_cls st c) + (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)) / size_of_class c
              <= ((H c + max_cached c / 2) * size_of_class c + K_USER_MAP) / size_of_class c)
    by (apply Z.div_le_lower_bound; lia).
  lia.
Qed.

                                                                                        
Lemma fa_put_same : forall st c r, HwFaA.fa_ok st -> c_mapped_free_array r = c_mapped_free_array (get_cls st c) ->
  c_allocated_user r = c_allocated_user (get_cls st c) -> HwFaA.fa_ok (put_cls c r st).
Proof.
  intros st c r F E1 E2 c' Hc'. destruct (Z.eq_dec c' c) as [->|NE].
  - rewrite get_put_eq, E1, E2. exact (F c Hc').
  - rewrite get_put_ne by (intros E; apply NE; congruence). exact (F c' Hc').
Qed.

Lemma fa_init_cache : forall st, HwFaA.fa_ok st -> HwFaA.fa_ok (init_cache st).
Proof. intros st F c Hc. rewrite get_cls_init_cache. exact (F c Hc). Qed.

Lemma fa_large : forall st ch, HwFaA.fa_ok st -> HwFaA.fa_ok (fin_st (large_post st) ch).
Proof. intros st ch F c Hc. unfold large_post. destruct (_ =? _); exact (F c Hc). Qed.

Lemma fold_add_app : forall l l', fold_right Z.add 0 (l ++ l') = fold_right Z.add 0 l + fold_right Z.add 0 l'.
Proof. intros l l'. induction l as [|x l IH]; cbn [app fold_right]; lia. Qed.

Lemma sec_totalx_one : forall st a b, sec_totalx st [(a, b)] = sec_totalx st [] + (b - a).
Proof.
  intros st a b. unfold sec_totalx, secs. rewrite app_nil_r, map_app, fold_add_app. cbn [map fold_right fst snd]. lia.
Qed.

Section Safe.
Variables (NMAX : nat) (ATOP : Z) (RESV : list (Z * Z)) (B6 L6 B8 NL0 NA0 N0 Y0 : Z) (H : Z -> Z).
Variables (CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX : Z).
                                                                                                                 
                                                                                                  
Variable Phi : node -> Model -> Prop.
Variable M : Model -> Prop.
Hypothesis PH : forall n mo, M mo -> D17b.ASU.MokA.MokA.noNR n -> nsafeA NMAX n mo -> StepB.NF n mo -> D17b.ASU.MokA.MokA.roomA NMAX n mo ->
  Phi n mo.
Hypothesis MV : forall mo mo', vm_only mo mo' -> m_vm_materialized mo' = [] -> M mo -> M mo'.
Local Notation TSQ := (tsafeQ node nstepA Phi D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX)).
Local Notation INVX k := (INVX B6 L6 B8 NL0 NA0 N0 Y0 k).
Local Notation room_at k := (room_at NMAX NL0 NA0 k).
Local Notation ROOM := (ROOM_MAX NMAX NL0 NA0 N0 Y0 CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX).
Hypothesis CAP : CAPC H CARVE_MAX.
                                                                                      
                                                                                                    
Hypothesis HMB : NodesMm04.LMm.task_unmapped_base + Decode.mmap_len RMAP_MAX <= AsanPlanCore.APC.MBASE_MIN.
Local Notation BIG := (big_of_place B6 L6 B8 N0 Y0).

                                                                                      
Lemma room0 : forall lim k st mo, ROOM lim -> lim <= vm_limit (m_vmmaps mo) -> 0 <= k <= K_SEC ->
  akeep st -> PCB H st ->
  8 * a_nres st <= PTR_MAX -> sec_totalx st [] <= SEC_MAX ->
  (forall iv, In iv (secs st []) -> 2 * page_size <= snd iv - fst iv) ->
  room_at k st [] mo.
Proof using CAP.
  intros lim k st mo RM LIM K0 AK PC PW SW BG.
  pose proof (CAP st PC) as W1.
  destruct AK as (_ & (A1 & _) & _).
  exact (room_of_within NMAX NL0 NA0 N0 Y0 CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX lim k st [] mo RM LIM
           (conj W1 (conj PW SW)) K0 A1 BG).
Qed.

Lemma acct0 : forall lim k st mo RNG A, ROOM lim -> lim <= vm_limit (m_vmmaps mo) -> 0 <= k <= K_SEC ->
  akeep st -> PCB H st ->
  8 * a_nres st <= PTR_MAX -> sec_totalx st [] <= SEC_MAX -> INVX k st [] mo RNG A -> acct_ok NMAX RNG A mo.
Proof using CAP.
  intros lim k st mo RNG A RM LIM K0 AK PC PW SW (K & X & F).
  destruct (room0 lim k st mo RM LIM K0 AK PC PW SW (BIG st [] mo X)) as (R1 & R2).
  exact (acct_of_inv NMAX B6 L6 B8 NL0 NA0 N0 Y0 k st [] mo RNG A K X F R1 R2).
Qed.

                                                                                                  
Lemma fixed_self : forall a, fixed_answer_ok a a = true.
Proof using . intros a. unfold fixed_answer_ok. rewrite Z.eqb_refl, orb_true_r. reflexivity. Qed.

Lemma no_err : forall a, 0 <= a < TWO64 - 4096 -> is_err a = false.
Proof using . intros a Ha. unfold is_err. apply Z.ltb_ge. lia. Qed.

                                                                                                                  
                     
Lemma ensure_safe : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) lim k st c nf (K : astate -> bool -> AM R)
    mo RNG A,
  ROOM lim -> lim <= vm_limit (m_vmmaps mo) -> 0 <= k <= K_SEC ->
  akeep st -> HighWaterA.hw_ok H st -> PCB H st ->
  8 * a_nres st <= PTR_MAX -> sec_totalx st [] <= SEC_MAX -> 1 <= c <= 31 -> 0 <= nf ->
                                                                                                  
  nf <= ((H c + max_cached c / 2) * size_of_class c + K_USER_MAP) / size_of_class c + 8 ->
  INVX k st [] mo RNG A -> M mo ->
  forall AV (P : R -> Prop), HighWaterA.gpart AV ATOP P (ensure_free_array st c nf K) ->
  (forall st2 ok mo' RNG' A', INVX k st2 [] mo' RNG' A' -> nfresh st2 -> acct_ok NMAX RNG' A' mo' ->
     vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) -> M mo' -> HighWaterA.gpart AV ATOP P (K st2 ok) ->
     TSQ RNG' A' (aembed ATOP (K st2 ok)) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (ensure_free_array st c nf K)) mo (eQ Q).
Proof using CAP MV PH.
  intros R Q lim k st c nf K mo RNG A RM LIM K0 AK HW PC PW SW Hc Hnf NFB HI HM AV P G HK.
  pose proof (acct0 lim k st mo RNG A RM LIM K0 AK PC PW SW HI) as ACC.
  pose proof AK as (AO & AW & _ & _ & NF).
  unfold ensure_free_array in G |- *. cbv zeta in G |- *.
  destruct (nf * 4 <=? c_mapped_free_array (get_cls st c)) eqn:E1.
  { apply HK; [exact HI| exact NF| exact ACC| reflexivity| exact HM| exact G]. }
  apply Z.leb_gt in E1.
  destruct (K_FREEARR_MAX <? rup (nf * 4) K_FREEARR_MAP) eqn:E2.
  { rewrite aembed_aundef_. apply tsafeQ_ret_unr. exact ACC. }
  apply Z.ltb_ge in E2.
  set (nm := rup (nf * 4) K_FREEARR_MAP) in *.
  assert (NM1 : nf * 4 <= nm) by (apply rup_ge; unfold K_FREEARR_MAP; lia).
  assert (NM2 : nm mod K_FREEARR_MAP = 0).
  { unfold nm, rup. rewrite Z.mod_mul; [reflexivity| unfold K_FREEARR_MAP; lia]. }
  set (sf := put_cls c (cls_set_mapped_free_array nm (get_cls st c)) st).
  assert (MG : mgrow (get_cls st c) (cls_set_mapped_free_array nm (get_cls st c)))
    by (apply mgrow_fa; [exact AK| exact Hc| clear - E1 NM1; lia| exact NM2| exact E2]).
  assert (RS : room_at k sf [] mo).
  { apply (room0 lim k sf mo RM LIM K0).
    - exact (akeep_putm st c _ AK Hc MG).
    -                                                                                        
      intros c' Hc'. unfold sf. destruct (Z.eq_dec c' c) as [->|NE].
      + rewrite get_put_eq. cbn [c_mapped_user c_mapped_free_array cls_set_mapped_free_array].
        pose proof (size_of_class_ge32 c Hc) as S32.
        pose proof (HwFaA.rup_fa nf ((H c + max_cached c / 2) * size_of_class c + K_USER_MAP) (size_of_class c)
                      ltac:(lia) NFB) as RF.
        pose proof (HW c Hc) as HWc. unfold HwFaA.cls_carve_max. cbv zeta. fold nm in RF. lia.
      + rewrite get_put_ne by (intros E; apply NE; congruence). exact (PC c' Hc').
    - exact PW.
    - exact SW.
    - destruct HI as (_ & X & _). exact (BIG st [] mo X). }
  unfold ev. rewrite aembed_vis. cbn [aev_tree].
  eapply tsafeQ_ebind.
  { apply (step_freearr NMAX ATOP B6 L6 B8 NL0 NA0 N0 Y0 k Phi st [] mo RNG A c nm HI AK Hc ltac:(clear - E1 NM1; lia) NM2 E2 RS
             (PH _ _ HM (nr_fixed _ _ _))). }
  intros z RNG' A' mo' ACC' (Ez & HI' & LIM' & VO'). subst z. cbv beta.
  rewrite fixed_self. cbn [negb].
  destruct AO as (O1 & O2 & _).
  pose proof AW as (_ & _ & _ & _ & _ & W6). destruct (W6 c Hc) as (_ & _ & V3 & _).
  assert (CB : 0 < region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c) < TWO64 - 4096)
    by (unfold region_beg, K_REGION, K_FREEARR_OFF in *; unfold K_FREEARR_MAX in E2; clear - O1 O2 Hc V3 E1 NM1 E2; lia).
  rewrite no_err by lia.
                                                                         
  assert (GOOD : good_answer AV ATOP (AMmap (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c))
                                       (nm - c_mapped_free_array (get_cls st c)) PROT_RW F_FIXED)
                   (region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c))).
  { unfold good_answer. cbv beta iota.
    match goal with |- context [?a =? 0] => replace (a =? 0) with false by (symmetry; apply Z.eqb_neq; lia) end.
    split; [reflexivity| apply no_err; lia]. }
  pose proof (G _ GOOD) as G1. cbv beta in G1. rewrite fixed_self in G1. cbn [negb] in G1.
  rewrite no_err in G1 by lia.
  apply HK; [exact HI'| exact NF| exact ACC'| exact LIM'| exact (MV _ _ VO' (invx_mat HI') HM)| exact G1].
Qed.

                                                                         
Local Ltac after_k HK :=
  let st2 := fresh "st2" in let ok := fresh "ok" in let mo2 := fresh "mo2" in let RNG2 := fresh "RNG2" in
  let A2 := fresh "A2" in let HI2 := fresh "HI2" in let NF2 := fresh "NF2" in let ACC2 := fresh "ACC2" in
  let G2 := fresh "G2" in let L2 := fresh "L2" in let M2 := fresh "M2" in
  intros st2 ok mo2 RNG2 A2 HI2 NF2 ACC2 L2 M2 G2; destruct ok; cbn [negb] in G2 |- *;
  [ apply HK; [eapply invx_perm; [exact HI2| apply core_put; reflexivity| apply Permutation_refl]| exact NF2| exact ACC2
              | congruence| exact M2| exact G2]
  | apply HK; [exact HI2| exact NF2| exact ACC2| congruence| exact M2| exact G2] ].

                                                                                                               
                                                                                            
Lemma populate_safe : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) lim k st c req
    (K : astate -> bool -> AM R) mo RNG A,
  ROOM lim -> lim <= vm_limit (m_vmmaps mo) -> 0 <= k <= K_SEC ->
  akeep st -> HighWaterA.ahw st -> HighWaterA.hw_ok H st -> HwFaA.fa_ok st ->
  8 * a_nres st <= PTR_MAX -> sec_totalx st [] <= SEC_MAX -> 1 <= c <= 31 ->
  c_count (get_cls st c) = 0 -> held st [] 0 c <= H c -> 0 <= req ->
  c_num_freed (get_cls st c) + req <= max_cached c / 2 ->
  INVX k st [] mo RNG A -> M mo ->
  forall AV (P : R -> Prop), HighWaterA.gpart AV ATOP P (populate_free_array st c req K) ->
  (forall st2 ok mo' RNG' A', INVX k st2 [] mo' RNG' A' -> nfresh st2 -> acct_ok NMAX RNG' A' mo' ->
     vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) -> M mo' -> HighWaterA.gpart AV ATOP P (K st2 ok) ->
     TSQ RNG' A' (aembed ATOP (K st2 ok)) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (populate_free_array st c req K)) mo (eQ Q).
Proof using CAP MV PH.
  intros R Q lim k st c req K mo RNG A RM LIM K0 AK AH HW FA PW SW Hc C0 HH R0 R1 HI HM AV P G HK.
  pose proof (pcb_of H st AK HW FA) as PC.
  pose proof (acct0 lim k st mo RNG A RM LIM K0 AK PC PW SW HI) as ACC.
  pose proof AK as (AO & AW & _ & AC & NF).
  pose proof AW as (_ & _ & _ & _ & _ & W6). destruct (W6 c Hc) as (V1 & V2 & V3 & V4 & V5 & V6).
  pose proof AC as (_ & _ & _ & A4). destruct (A4 c Hc) as (_ & C2 & _).
  assert (SZ : 0 < size_of_class c) by (pose proof (size_of_class_ge32 c Hc); lia).
  unfold populate_free_array in G |- *. cbv zeta in G |- *.
  destruct (c_allocated_user (get_cls st c) + req * size_of_class c <=? c_mapped_user (get_cls st c)) eqn:T.
  {                               
    refine (ensure_safe Q lim k st c _ _ mo RNG A RM LIM K0 AK HW PC PW SW Hc _
              (nf_bound H st c Hc AH ltac:(lia) HW) HI HM AV P G _); [| after_k HK].
    assert (0 <= (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)) / size_of_class c)
      by (apply Z.div_pos; lia). lia. }
  apply Z.leb_gt in T.
  set (ums := rup (c_allocated_user (get_cls st c) + req * size_of_class c - c_mapped_user (get_cls st c)) K_USER_MAP)
    in *.
  destruct (K_FREEARR_OFF <? c_mapped_user (get_cls st c) + ums) eqn:E1.
  { rewrite aembed_aundef_. apply tsafeQ_ret_unr. exact ACC. }
  destruct (UWIN <? c_mapped_user (get_cls st c) + ums + 64) eqn:E2.
  { rewrite aembed_aundef_. apply tsafeQ_ret_unr. exact ACC. }
  apply Z.ltb_ge in E1. apply Z.ltb_ge in E2.
  assert (U1 : c_allocated_user (get_cls st c) + req * size_of_class c - c_mapped_user (get_cls st c) <= ums)
    by (apply rup_ge; unfold K_USER_MAP; lia).
  assert (U2 : ums mod K_USER_MAP = 0).
  { unfold ums, rup. rewrite Z.mod_mul; [reflexivity| unfold K_USER_MAP; lia]. }
  set (sc := put_cls c (cls_set_mapped_user (c_mapped_user (get_cls st c) + ums) (get_cls st c)) st).
  assert (MG : mgrow (get_cls st c) (cls_set_mapped_user (c_mapped_user (get_cls st c) + ums) (get_cls st c)))
    by (apply mgrow_user; [exact AK| exact Hc| clear - T U1; lia| exact U2| clear - E2; lia]).
  assert (AKc : akeep sc) by exact (akeep_putm st c _ AK Hc MG).
  assert (AHc : HighWaterA.ahw sc) by exact (ahw_putm st c _ AH MG).
  assert (HWc : HighWaterA.hw_ok H sc).
  { apply (hw_ok_carve H st c req ums HW Hc SZ); [| exact HH| exact R0| exact R1| reflexivity].
    pose proof (AH c Hc) as E. rewrite C0 in E. clear - E; lia. }
  assert (FAc : HwFaA.fa_ok sc)
    by exact (fa_put_same st c (cls_set_mapped_user (c_mapped_user (get_cls st c) + ums) (get_cls st c)) FA
                eq_refl eq_refl).
  pose proof (pcb_of H sc AKc HWc FAc) as PCc.
  assert (C0c : 0 <= c_count (get_cls sc c)) by (unfold sc; rewrite get_put_eq; cbn [c_count cls_set_mapped_user]; lia).
  assert (RS : room_at k sc [] mo).
  { apply (room0 lim k sc mo RM LIM K0 AKc PCc PW SW). destruct HI as (_ & X & _). exact (BIG st [] mo X). }
  unfold ev. rewrite aembed_vis. cbn [aev_tree].
  eapply tsafeQ_ebind.
  { apply (step_carve NMAX ATOP B6 L6 B8 NL0 NA0 N0 Y0 k Phi st [] mo RNG A c ums HI AK Hc ltac:(clear - T U1; lia) U2 E1 RS
             (PH _ _ HM (nr_fixed _ _ _))). }
  intros z RNG' A' mo' ACC' (Ez & HI' & LIM' & VO'). subst z. cbv beta.
  rewrite fixed_self. cbn [negb].
  destruct AO as (O1 & O2 & _).
  assert (CB : 0 < region_beg st c + c_mapped_user (get_cls st c) < TWO64 - 4096)
    by (unfold region_beg, K_REGION, K_FREEARR_OFF in *; clear - O1 O2 Hc V1 E1 T U1; lia).
  rewrite no_err by lia.
                                                                         
  assert (GOOD : good_answer AV ATOP (AMmap (region_beg st c + c_mapped_user (get_cls st c)) ums PROT_RW F_FIXED)
                   (region_beg st c + c_mapped_user (get_cls st c))).
  { unfold good_answer. cbv beta iota.
    match goal with |- context [?a =? 0] => replace (a =? 0) with false by (symmetry; apply Z.eqb_neq; lia) end.
    split; [reflexivity| apply no_err; lia]. }
  pose proof (G _ GOOD) as G1. cbv beta in G1. rewrite fixed_self in G1. cbn [negb] in G1.
  rewrite no_err in G1 by lia.
  refine (ensure_safe Q lim k sc c _ _ mo' RNG' A' RM ltac:(rewrite LIM'; exact LIM) K0 AKc HWc PCc PW SW Hc _
            (nf_bound H sc c Hc AHc C0c HWc) HI' (MV _ _ VO' (invx_mat HI') HM) AV P G1 _); [| after_k HK].
  unfold sc. rewrite get_put_eq. cbn [c_mapped_user c_allocated_user c_num_freed cls_set_mapped_user].
  assert (D0 : 0 <= (c_mapped_user (get_cls st c) + ums - c_allocated_user (get_cls st c)) / size_of_class c)
    by (apply Z.div_pos; [clear - V1 T U1; lia| exact SZ]). first [exact (Z.add_nonneg_nonneg _ _ V2 D0) | (clear - V2 D0; lia)].
Qed.

                                                            
Lemma secs_init_cache : forall st xs, Permutation (secs (init_cache st) xs) (secs st xs).
Proof using . intros st xs. unfold init_cache. destruct (a_cinit st); apply Permutation_refl. Qed.

Lemma held_init_cache : forall st c, held (init_cache st) [] 0 c = held st [] 0 c.
Proof using . intros st c. unfold init_cache. destruct (a_cinit st); reflexivity. Qed.

                                                                     
Lemma invx_take_fin : forall k st c r n mo RNG A, nfresh st -> INVX k st [] mo RNG A ->
  c_mapped_user r = c_mapped_user (get_cls st c) -> c_mapped_free_array r = c_mapped_free_array (get_cls st c) ->
  INVX k (fin_st (put_cls c r st) (CPrim c n)) [] mo RNG A.
Proof using .
  intros k st c r n mo RNG A NF HI U F. apply invx_finish_prim; [exact NF|].
  eapply invx_perm; [exact HI| apply core_put; [exact U| exact F]| apply Permutation_refl].
Qed.

                                                                                  
Lemma prim_safe : forall lim k st c n mo RNG A,
  ROOM lim -> lim <= vm_limit (m_vmmaps mo) -> 0 <= k <= K_SEC ->
  akeep st -> HighWaterA.ahw st -> HighWaterA.hw_ok H st -> HwFaA.fa_ok st ->
  8 * a_nres st <= PTR_MAX -> sec_totalx st [] <= SEC_MAX -> 1 <= c <= 31 -> held st [] 0 c <= H c ->
  INVX k st [] mo RNG A -> M mo ->
  forall AV (P : astate * option aptr -> Prop),
  HighWaterA.gpart AV ATOP P (cache_alloc st c (fun st1 ok => if ok then aret (fin_st st1 (CPrim c n), Some (a_next st1))
                                                              else aret (st1, None))) ->
  TSQ RNG A (aembed ATOP (cache_alloc st c (fun st1 ok => if ok then aret (fin_st st1 (CPrim c n), Some (a_next st1))
                                                         else aret (st1, None)))) mo
    (eQ (fun p RNG' A' mo' => INVX k (fst p) [] mo' RNG' A' /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo)
                              /\ M mo' /\ P p)).
Proof using CAP MV PH.
  intros lim k st c n mo RNG A RM LIM K0 AK AH HW FA PW SW Hc HH HI HM AV P G.
  pose proof (acct0 lim k st mo RNG A RM LIM K0 AK (pcb_of H st AK HW FA) PW SW HI) as ACC.
  pose proof AK as (AO & AW & _ & AC & NF).
  pose proof AW as (_ & _ & _ & _ & _ & W6). destruct (W6 c Hc) as (V1 & V2 & V3 & V4 & V5 & V6).
  unfold cache_alloc in G |- *. cbv zeta in G |- *.
  destruct (0 <? c_count (get_cls st c)) eqn:HC.
  {            
    cbv beta iota. unfold aret. rewrite aembed_ret. apply tsafeQ_ret_ok; [exact ACC|]. cbn [fst].
    split; [apply invx_take_fin; [exact NF| exact HI| reflexivity| reflexivity]
           | split; [reflexivity| split; [exact HM| exact G]]]. }
  apply Z.ltb_ge in HC. assert (C0 : c_count (get_cls st c) = 0) by lia.
  pose proof (akeep_init_cache st AK) as AK1. pose proof (ahw_init_cache st AH) as AH1.
  pose proof (hw_ok_init_cache H st HW) as HW1.
  assert (HI1 : INVX k (init_cache st) [] mo RNG A)
    by (eapply invx_perm; [exact HI| apply core_init_cache| apply secs_init_cache]).
  pose proof (nfresh_init_cache st NF) as NF1.
  rewrite max_count_init_cache in G |- *. rewrite !get_cls_init_cache in G |- *.
  assert (MC : 0 <= max_cached c / 2) by (apply Z.div_pos; [first [(clear - Hc; unfold max_cached; lia) | (unfold max_cached; lia)]| clear - Hc; lia]).
  destruct (max_cached c / 2 <=? c_num_freed (get_cls st c)) eqn:HN.
  {                         
    cbv beta iota in G |- *. rewrite ?get_cls_init_cache in G |- *.
    destruct (c_num_freed (get_cls st c) <? max_cached c / 2) eqn:HT.
    { apply Z.leb_le in HN. apply Z.ltb_lt in HT. lia. }
    cbv beta iota. unfold aret. rewrite aembed_ret. apply tsafeQ_ret_ok; [exact ACC|]. cbn [fst].
    split; [apply invx_take_fin; [exact NF1| exact HI1| |]; rewrite get_cls_init_cache; reflexivity
           | split; [reflexivity| split; [exact HM| exact G]]]. }
  apply Z.leb_gt in HN.
  assert (PW1 : 8 * a_nres (init_cache st) <= PTR_MAX) by (unfold init_cache; destruct (a_cinit st); exact PW).
  assert (SW1 : sec_totalx (init_cache st) [] <= SEC_MAX) by (unfold init_cache; destruct (a_cinit st); exact SW).
  refine (populate_safe _ lim k (init_cache st) c (max_cached c / 2 - c_num_freed (get_cls st c)) _ mo RNG A RM LIM K0
            AK1 AH1 HW1 (fa_init_cache st FA) PW1 SW1 Hc _ _ _ _ HI1 HM AV P G _);
    [rewrite get_cls_init_cache; exact C0| rewrite held_init_cache; exact HH| lia| rewrite get_cls_init_cache; lia|].
  intros st2 ok mo' RNG' A' HI2 NF2 ACC2 L2 M2 G2. destruct ok; cbv beta iota in G2 |- *.
  - destruct (c_num_freed (get_cls st2 c) <? max_cached c / 2) eqn:HT.
    { rewrite aembed_aundef_. apply tsafeQ_ret_unr. exact ACC2. }
    unfold aret. rewrite aembed_ret. apply tsafeQ_ret_ok; [exact ACC2|]. cbn [fst].
    split; [apply invx_take_fin; [exact NF2| exact HI2| reflexivity| reflexivity]
           | split; [exact L2| split; [exact M2| exact G2]]].
  - unfold aret. rewrite aembed_ret. apply tsafeQ_ret_ok; [exact ACC2|]. cbn [fst].
    split; [exact HI2| split; [exact L2| split; [exact M2| exact G2]]].
Qed.

                                                                                                                   
Lemma large_safe : forall {R} (Q : R -> footprint -> alw -> Model -> Prop) lim k st n
    (K : astate -> option achunk -> AM R) mo RNG A,
  ROOM lim -> lim <= vm_limit (m_vmmaps mo) -> 0 <= k -> k + 1 <= K_SEC ->
  akeep st -> HighWaterA.ahw st -> HighWaterA.hw_ok H st -> HwFaA.fa_ok st -> 64512 < n <= 2^40 -> sec_room st ->
                                                                                                      
  8 * (a_nres st + K_CHUNKS_BLOCK) <= PTR_MAX -> sec_totalx st [] + sec_map_size n <= SEC_MAX ->
  sec_map_size n <= RMAP_MAX ->
  INVX k st [] mo RNG A -> M mo ->
  (forall st1 mb mo' RNG' A', INVX (k + 1) st1 [(mb, mb + sec_map_size n)] mo' RNG' A' -> nfresh st1 ->
     acct_ok NMAX RNG' A' mo' -> st1 = large_post st -> vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) -> M mo' ->
                                                          
     mmap_answer_ok ATOP (sec_map_size n) mb = true -> is_err mb = false ->
     avoids_all mb (sec_map_size n) (RESV ++ asec_ranges st) = true ->
     TSQ RNG' A' (aembed ATOP (K st1 (Some (CSec mb (sec_map_size n) n)))) mo' (eQ Q)) ->
  TSQ RNG A (aembed ATOP (large_alloc ATOP RESV st n K)) mo (eQ Q).
Proof using CAP HMB MV PH.
  intros R Q lim k st n K mo RNG A RM LIM K0 KS AK AH HW FA Hn SR PWL SWL RL HI HM HK.
  pose proof (sec_map_size_bounds n Hn) as LB.
  assert (PW : 8 * a_nres st <= PTR_MAX) by (unfold K_CHUNKS_BLOCK in PWL; lia).
  assert (SW : sec_totalx st [] <= SEC_MAX) by lia.
  pose proof (pcb_of H st AK HW FA) as PC.
  pose proof (acct0 lim k st mo RNG A RM LIM ltac:(lia) AK PC PW SW HI) as ACC.
  pose proof (CAP st PC) as CT.
  pose proof AK as (AO & AW & _ & AC & NF).
  pose proof AW as (W1 & W2 & _ & _ & W5 & _).
  destruct SR as (S1 & S2).
  set (len := sec_map_size n) in *.
  assert (L4 : len mod 4096 = 0).
  { unfold len, sec_map_size, rup, PG. rewrite Z.add_mod by lia. rewrite Z.mod_mul by lia. reflexivity. }
                                                                                                                        
  assert (SECX : forall z, sec_totalx st [(z, z + len)] <= SEC_MAX) by (intros z; rewrite sec_totalx_one; lia).
  assert (GAP : (N0 + Z.of_nat (length (secs st [])) + 1) * (len + 4095) + (Y0 + sec_totalx st [])
                <= Gap.CEIL - Gap.FLOOR).
  { destruct HI as (_ & X & _).
    exact (gap_of_room NMAX NL0 NA0 N0 Y0 CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX lim B6 L6 B8 st mo len RM X SW
             ltac:(lia)). }
  assert (NR0 : 8 * a_nres st <= PTR_MAX) by exact PW.
  assert (BIGx : forall z, forall iv, In iv (secs st [(z, z + len)]) -> 2 * page_size <= snd iv - fst iv).
  { intros z iv Hi. unfold secs in Hi. apply in_app_or in Hi as [Hi|[<-|[]]].
    - destruct HI as (_ & X & _). apply (BIG st [] mo X). unfold secs. rewrite app_nil_r. exact Hi.
    - cbn [fst snd]. unfold page_size. lia. }
  unfold large_alloc. cbv zeta. fold len. unfold ev. rewrite aembed_vis. cbn [aev_tree].
  eapply tsafeQ_ebind.
  assert (ANR : D17b.ASU.MokA.MokA.noNR (NMmap 0 len PROT_RW F_ANON)) by (unfold D17b.ASU.MokA.MokA.noNR; vm_compute; reflexivity).
  { apply (step_largemap NMAX ATOP B6 L6 B8 NL0 NA0 N0 Y0 Phi k st [] mo RNG A len (PH _ _ HM ANR) HI ltac:(lia) L4);
      [| exact GAP| exact (mb_cap_of len RMAP_MAX ltac:(lia) ltac:(lia) RL HMB)].
    intros z. cbn [app].
    apply (room_of_within NMAX NL0 NA0 N0 Y0 CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX lim (k + 1) st [(z, z + len)] mo
             RM LIM);
      [split; [exact CT| split; [exact NR0| exact (SECX z)]]| lia| exact W1| exact (BIGx z)]. }
  intros z RNG' A' mo' ACC' (HI' & LIM' & VO'). cbn [app] in HI'. cbv beta.
  pose proof (MV _ _ VO' (invx_mat HI') HM) as HM'.
                                                      
  assert (ZP : 0 < z /\ z + len <= 2 ^ 47).
  { destruct HI' as (_ & X' & _).
    assert (IN : In (z, z + len) (secs st [(z, z + len)])) by (unfold secs; apply in_or_app; right; left; reflexivity).
    destruct (mx_place _ _ _ _ _ _ _ _ X' z (z + len) IN) as (P1 & _ & _ & P4 & _).
    destruct (mx_resv _ _ _ _ _ _ _ _ X') as (_ & _ & _ & _ & _ & _ & _ & T2). lia. }
  destruct (mmap_answer_ok ATOP len z) eqn:MA; cbn [negb];
    [| rewrite aembed_aundef_; apply tsafeQ_ret_unr; exact ACC'].
  assert (NE : is_err z = false) by (apply no_err; unfold TWO64; lia).
  rewrite NE. cbv iota.
  destruct (avoids_all z len (RESV ++ asec_ranges st)) eqn:AA; cbn [negb];
    [| rewrite aembed_aundef_; apply tsafeQ_ret_unr; exact ACC'].
  cbv iota.
  destruct (a_nsec st =? a_nres st) eqn:EN.
  -                                                       
    destruct (K_PTRARR_RESERVE <? 8 * (a_nres st + K_CHUNKS_BLOCK)) eqn:EP.
    { apply Z.ltb_lt in EP. lia. }
    cbv iota. rewrite aembed_vis. cbn [aev_tree].
    eapply tsafeQ_ebind.
    { apply (step_ptrcommit NMAX ATOP B6 L6 B8 NL0 NA0 N0 Y0 (k + 1) Phi st [(z, z + len)] mo' RNG' A' HI' AK S2);
        [| exact (PH _ _ HM' (nr_fixed _ _ _))].
      apply (room_of_within NMAX NL0 NA0 N0 Y0 CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX lim (k + 1) _ [(z, z + len)] mo'
               RM ltac:(rewrite LIM'; exact LIM));
        [| lia| cbn [a_nres set_nres set_nsec]; unfold K_CHUNKS_BLOCK; lia| exact (BIGx z)].
      split; [exact CT|]. split.
      - first [exact PWL| cbn [a_nres set_nres set_nsec]; lia].
      - exact (SECX z). }
    intros z' RNG2 A2 mo2 ACC2 (Ez & HI2 & LIM2 & VO2). subst z'. cbv beta.
    rewrite fixed_self. cbn [negb].
    destruct AO as (O1 & O2 & O3 & O4).
    rewrite no_err by (unfold K_PTRARR_RESERVE, K_CHUNKS_BLOCK in *; lia).
    apply HK; [exact HI2| exact NF| exact ACC2| unfold large_post; rewrite EN; reflexivity| congruence
              | exact (MV _ _ VO2 (invx_mat HI2) HM')| exact MA| exact NE| exact AA].
  -                                     
    apply HK; [| exact NF| exact ACC'| unfold large_post; rewrite EN; reflexivity| exact LIM'| exact HM'
              | exact MA| exact NE| exact AA].
    eapply invx_perm; [exact HI'| | apply Permutation_refl].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros c. split; reflexivity.
Qed.
End Safe.

                                                                                               
Definition alive_ok (st : astate) (n : Z) (p : astate * option aptr) : Prop :=
  (forall q, snd p = Some q -> a_live st !! q = None /\ exists ch, a_live (fst p) !! q = Some ch /\ chunk_size ch = n)
  /\ (forall q, (forall q', snd p = Some q' -> q <> q') -> a_live (fst p) !! q = a_live st !! q).

Lemma alive_fin : forall st s1 ch n, nfresh s1 -> a_live s1 = a_live st -> chunk_size ch = n ->
  alive_ok st n (fin_st s1 ch, Some (a_next s1)).
Proof.
  intros st s1 ch n NF EL CS. split.
  - intros q Eq. cbn [snd] in Eq. injection Eq as <-. split.
    + rewrite <- EL. destruct (a_live s1 !! a_next s1) eqn:E; [apply NF in E; lia| exact E].
    + exists ch. split; [unfold fin_st; cbn [fst a_live set_next set_live]; apply lookup_insert_eq| exact CS].
  - intros q Hq. cbn [fst snd] in Hq |- *. unfold fin_st. cbn [a_live set_next set_live].
    rewrite lookup_insert_ne by (intros E; apply (Hq (a_next s1) eq_refl); symmetry; exact E). rewrite EL. reflexivity.
Qed.

Lemma gpart_of_gtotal : forall AV ATOP R (P : R -> Prop) t n, gtotal AV ATOP P t n -> HighWaterA.gpart AV ATOP P t.
Proof.
  intros AV ATOP R P t. induction t as [r|e k IH]; intros n Ht; cbn [gtotal HighWaterA.gpart] in *; [exact Ht|].
  destruct n as [|n]; [destruct Ht|]. destruct Ht as [_ Hall]. intros a Ha. exact (IH a n (Hall a Ha)).
Qed.

Lemma gpart_conj : forall AV ATOP R (P Q : R -> Prop) t, HighWaterA.gpart AV ATOP P t -> HighWaterA.gpart AV ATOP Q t ->
  HighWaterA.gpart AV ATOP (fun r => P r /\ Q r) t.
Proof.
  intros AV ATOP R P Q t. induction t as [r|e k IH]; cbn [HighWaterA.gpart]; [tauto|].
  intros HP HQ a Ha. exact (IH a (HP a Ha) (HQ a Ha)).
Qed.

                                              
Lemma alive_prim : forall AV ATOP st c n, 0 <= c_count (get_cls st c) -> nfresh st ->
  HighWaterA.gpart AV ATOP (alive_ok st n)
    (cache_alloc st c (fun st1 ok => if ok then aret (fin_st st1 (CPrim c n), Some (a_next st1)) else aret (st1, None))).
Proof.
  intros AV ATOP st c n C0 NF. apply HighWaterA.cache_alloc_part; [exact C0|].
  intros st1 r' E1 _. cbv beta iota. unfold aret. cbn [HighWaterA.gpart].
  destruct E1 as [-> | ->].
  - exact (alive_fin st (put_cls c r' st) (CPrim c n) n NF eq_refl eq_refl).
  - apply alive_fin; [exact (nfresh_init_cache st NF)| unfold init_cache; destruct (a_cinit st); reflexivity
                      | reflexivity].
Qed.

                                                                                                                
                                                          
Lemma kinc_eq : forall n, kinc n = if is_primary n then 0 else 1.
Proof. intros n. reflexivity. Qed.

Lemma kinc_large : forall n, is_primary n = false -> kinc n = 1.
Proof. intros n E. rewrite kinc_eq, E. reflexivity. Qed.

                                                     
Lemma sec_map_size_nonneg : forall n, is_primary n = false -> 0 <= sec_map_size n.
Proof.
  intros n E. unfold sec_map_size, needed_size. rewrite E. unfold is_primary in E. apply Z.leb_gt in E.
  assert (0 <= rz_size n) by (unfold rz_size; apply Z.shiftl_nonneg; lia).
  unfold rup, PG, K_MAX_SIZE in *.
  assert (0 <= (needed0 n + rz_size n + 4096 - 1) / 4096) by (apply Z.div_pos; lia). lia.
Qed.

                                                                                               
Lemma phiA_of : forall NMAX n mo, (minvA mo /\ m_halted mo = None) -> D17b.ASU.MokA.MokA.noNR n -> nsafeA NMAX n mo ->
  StepB.NF n mo -> D17b.ASU.MokA.MokA.roomA NMAX n mo -> D17b.ASU.MokA.MokA.PhiA NMAX n mo.
Proof. intros NMAX n mo [Mi Hh] NR S F R. unfold D17b.ASU.MokA.MokA.PhiA. tauto. Qed.

                                                                                                                
                                                                                                                  
Definition PRE_W (NMAX : nat) (B6 L6 B8 NL0 NA0 N0 Y0 : Z) (H : Z -> Z) (LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX : Z)
    (st : astate) (mo : Model) (RNG : footprint) (A : alw) (k n : Z) : Prop :=
  ROOM_MAX NMAX NL0 NA0 N0 Y0 CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX LIM /\ LIM <= vm_limit (m_vmmaps mo)
  /\ 0 <= k /\ k + kinc n <= K_SEC
  /\ akeep st /\ HighWaterA.ahw st /\ HighWaterA.hw_ok H st /\ HwFaA.fa_ok st /\ 0 <= n <= 2 ^ 32
  /\ minvA mo /\ m_halted mo = None
  /\ (is_primary n = true -> cls_room (get_cls st (class_id (needed_size n)))
                             /\ held st [] 0 (class_id (needed_size n)) <= H (class_id (needed_size n)))
  /\ (is_primary n = false -> sec_room st /\ sec_map_size n <= RMAP_MAX)
  /\ 8 * (a_nres st + K_CHUNKS_BLOCK) <= PTR_MAX
  /\ sec_total st + (if is_primary n then 0 else sec_map_size n) <= SEC_MAX
  /\ kall B6 L6 B8 NL0 N0 Y0 st mo /\ mok_finvy NA0 k st [] mo RNG A.

                                                                           
Lemma needed_size_le : forall n, 0 <= n <= 2 ^ 32 -> needed_size n <= 2 ^ 40.
Proof.
  intros n Hn. unfold needed_size, needed0, rounded_size. pose proof (rup_le (Z.max n 8) 8 ltac:(lia)).
  pose proof (rz_log_range n) as Hrl.
  assert (0 <= rz_size n <= 2048).
  { unfold rz_size. rewrite Z.shiftl_mul_pow2 by lia. change 2048 with (16 * 2^7).
    split; [apply Z.mul_nonneg_nonneg; [lia| apply Z.pow_nonneg; lia]|].
    apply Z.mul_le_mono_nonneg_l; [lia| apply Z.pow_le_mono_r; lia]. }
  destruct (is_primary n); lia.
Qed.

                                                                                                                         
Definition apost_w (B6 L6 B8 NL0 NA0 N0 Y0 : Z) (H : Z -> Z) (st : astate) (mo : Model) (k n k' : Z)
    (r : astate * option aptr) (RNG' : footprint) (A' : alw) (mo' : Model) : Prop :=
  k <= k' <= k + D17b.ASU.MokA.MokInvA.kinc n
  /\ D17b.ASU.MokA.MokInvA.kall B6 L6 B8 NL0 N0 Y0 (fst r) mo' /\ D17b.ASU.MokA.MokInvA.mok_finvy NA0 k' (fst r) [] mo' RNG' A'
  /\ akeep (fst r) /\ HighWaterA.ahw (fst r) /\ HighWaterA.hw_ok H (fst r)
  /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) /\ minvA mo' /\ m_halted mo' = None
  /\ HwFaA.fa_ok (fst r)
  /\ (forall p, snd r = Some p ->
        (a_live st) !! p = None /\ exists ch, (a_live (fst r)) !! p = Some ch /\ chunk_size ch = n)
  /\ (forall q, (forall p, snd r = Some p -> q <> p) -> (a_live (fst r)) !! q = (a_live st) !! q).

                                                                                                  
                         
Theorem amalloc_safe_w2 : forall {rc : runConstT} NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX
    K_SEC RMAP_MAX,
  CAPC H CARVE_MAX ->
  NodesMm04.LMm.task_unmapped_base + Decode.mmap_len RMAP_MAX <= AsanPlanCore.APC.MBASE_MIN ->                                 
  forall st mo RNG A k n,
    PRE_W NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX st mo RNG A k n ->
    tsafeQ node nstepA (D17b.ASU.MokA.MokA.PhiA NMAX) D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX) RNG A
      (aembed ATOP (amalloc ATOP RESV st n)) mo
      (eQ (fun r RNG' A' mo' => (exists k', apost_w B6 L6 B8 NL0 NA0 N0 Y0 H st mo k n k' r RNG' A' mo')
                                /\ AsanQTotM.amalloc_post (RESV ++ asec_ranges st) ATOP st n r)).
Proof.
  intros rc NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX CAP HMB.
  intros st mo RNG A k n
    (RM & LIM0 & K0 & KS & AK & AH & HW & FA & Hn & MI & HH0 & HP & HL & PWL & SWL & KA & FI).
  pose proof (phiA_of NMAX) as PH.
  assert (HI : INVX B6 L6 B8 NL0 NA0 N0 Y0 k st [] mo RNG A) by exact (conj (proj1 KA) (conj (proj2 KA) FI)).
  assert (KN : 0 <= kinc n) by (unfold kinc; destruct (AsanCtrl.is_primary n); lia).
  assert (KI : 0 <= k <= K_SEC) by lia.
  pose proof AK as (_ & AW & _ & _ & NF).
  assert (PW : 8 * a_nres st <= PTR_MAX) by (unfold K_CHUNKS_BLOCK in PWL; lia).
  assert (SW : sec_totalx st [] <= SEC_MAX).
  { unfold sec_total in SWL. destruct (is_primary n) eqn:E; cbv iota in SWL; [lia|].
    pose proof (sec_map_size_nonneg n E). lia. }
  assert (SWP : is_primary n = false -> sec_totalx st [] + sec_map_size n <= SEC_MAX).
  { intros E. unfold sec_total in SWL. rewrite E in SWL. cbv iota in SWL. exact SWL. }
  pose proof (needed_size_le n Hn) as NS.
  unfold amalloc. cbv zeta.
  assert (SZE : ((2 ^ 40 <? n) || (2 ^ 40 <? needed_size n)) = false).
  { apply Bool.orb_false_iff. split; apply Z.ltb_ge; lia. }
  rewrite SZE.
  destruct (is_primary n) eqn:HPm.
  -                      
    destruct (HP eq_refl) as (CR & HH).
    pose proof (primary_class_facts n ltac:(lia) HPm) as F. cbv zeta in F. destruct F as (F1 & _).
    set (c := class_id (needed_size n)) in *.
    set (AV := RESV ++ asec_ranges st).
    pose proof AW as (_ & _ & _ & _ & _ & W6). destruct (W6 c ltac:(lia)) as (_ & _ & _ & V4 & _).
                                                                                                           
                      
    assert (G : HighWaterA.gpart AV ATOP
                  (fun p => ((akeep (fst p) /\ (HighWaterA.ahw (fst p) /\ HighWaterA.hw_ok H (fst p))) /\ alive_ok st n p)
                            /\ (HwFaA.fa_ok (fst p) /\ AsanQTotM.amalloc_post AV ATOP st n p))
                  (cache_alloc st c (fun st1 ok => if ok then aret (fin_st st1 (CPrim c n), Some (a_next st1))
                                                   else aret (st1, None)))).
    { apply gpart_conj; [apply gpart_conj; [apply gpart_conj|]| apply gpart_conj].
      - pose proof (gpart_of_gtotal AV ATOP _ _ _ _
                      (amalloc_keeps AV ATOP RESV st n AK ltac:(lia) (fun _ => CR)
                         (fun E => ltac:(rewrite HPm in E; discriminate))))
          as G1.
        unfold amalloc in G1. cbv zeta in G1. rewrite SZE, HPm in G1. exact G1.
      - assert (CC : 0 <= c_count (get_cls st c)) by lia.
        pose proof (HighWaterA.amalloc_part AV ATOP RESV st n H AH HW NF ltac:(lia) (fun _ => conj CC HH)) as G2.
        unfold amalloc in G2. cbv zeta in G2. rewrite SZE, HPm in G2. exact G2.
      - exact (alive_prim AV ATOP st c n ltac:(lia) NF).
      - pose proof (HwFaA.amalloc_cf_part AV ATOP RESV st n AW AH FA ltac:(lia)) as G4.
        unfold amalloc in G4. cbv zeta in G4. rewrite SZE, HPm in G4. exact G4.
      - pose proof (gpart_of_gtotal AV ATOP _ _ _ _
                      (amalloc_keeps_x AV ATOP RESV st n AK Hn (fun _ => CR)
                         (fun E => ltac:(rewrite HPm in E; discriminate))))
          as G5.
        unfold amalloc in G5. cbv zeta in G5. rewrite SZE, HPm in G5. exact G5. }
    eapply tsafeQ_epost_mono.
    { exact (prim_safe NMAX ATOP B6 L6 B8 NL0 NA0 N0 Y0 H CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX (D17b.ASU.MokA.MokA.PhiA NMAX)
               (fun mo => minvA mo /\ m_halted mo = None) PH minvA_move CAP LIM k st c n mo RNG A RM LIM0 KI AK AH HW
               FA PW SW ltac:(lia) HH HI (conj MI HH0) AV _ G). }
    intros [st' o] RNG' A' mo' _
      ((K' & X' & F') & LM' & (MI' & HH') & (((AK' & AH' & HW') & (AL1 & AL2)) & (FA' & AP'))).
    split; [| exact AP'].
    exists k. unfold apost_w. cbn [fst snd].
    split; [lia|]. split; [exact (conj K' X')|]. split; [exact F'|]. split; [exact AK'|]. split; [exact AH'|].
    split; [exact HW'|]. split; [exact LM'|]. split; [exact MI'|]. split; [exact HH'|]. split; [exact FA'|].
    split; [exact AL1| exact AL2].
  -                    
    pose proof (kinc_large n HPm) as K1.
    assert (N64 : 64512 < n).
    { destruct (Z_lt_le_dec n 70000) as [L7|L7]; [| lia].
      rewrite (is_primary_iff n ltac:(lia)) in HPm. apply Z.leb_gt in HPm. exact HPm. }
    destruct (HL eq_refl) as (SR & RL).
    eapply tsafeQ_epost_mono.
    { apply (large_safe NMAX ATOP RESV B6 L6 B8 NL0 NA0 N0 Y0 H CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX (D17b.ASU.MokA.MokA.PhiA NMAX)
               (fun mo => minvA mo /\ m_halted mo = None) PH minvA_move CAP HMB
               (fun p RNG' A' mo' => INVX B6 L6 B8 NL0 NA0 N0 Y0 (k + 1) (fst p) [] mo' RNG' A'
                                     /\ (akeep (fst p) /\ HighWaterA.ahw (fst p) /\ HighWaterA.hw_ok H (fst p))
                                     /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo)
                                     /\ (minvA mo' /\ m_halted mo' = None)
                                     /\ HwFaA.fa_ok (fst p)
                                     /\ alive_ok st n p
                                     /\ AsanQTotM.amalloc_post (RESV ++ asec_ranges st) ATOP st n p) LIM k st n _ mo RNG A
               RM LIM0 K0 ltac:(rewrite K1 in KS; lia) AK AH HW FA ltac:(lia) SR PWL (SWP eq_refl) RL HI (conj MI HH0)).
      intros st1 mb mo' RNG' A' HI1 NF1 ACC1 E1 L1 M1 MA NE AA. cbv beta iota. unfold poison0, aret. rewrite aembed_ret.
      apply tsafeQ_ret_ok; [exact ACC1|]. cbn [fst].
      split; [exact (invx_finish_sec B6 L6 B8 NL0 NA0 N0 Y0 (k + 1) st1 mb (sec_map_size n) n mo' RNG' A' NF1 HI1)|].
      subst st1. split; [exact (large_inv H st (CSec mb (sec_map_size n) n) AK AH HW eq_refl)|].
      split; [exact L1|]. split; [exact M1|]. split; [exact (fa_large st _ FA)|].
      split; [apply alive_fin; [exact NF1| unfold large_post; destruct (_ =? _); reflexivity| reflexivity]|].
                                                                                              
      unfold AsanQTotM.amalloc_post. cbn [fst snd].
      assert (EQS : forall c, get_cls (fin_st (large_post st) (CSec mb (sec_map_size n) n)) c = get_cls st c)
        by (intros c; unfold large_post; destruct (_ =? _); reflexivity).
      split; [exact (proj1 (large_inv H st (CSec mb (sec_map_size n) n) AK AH HW eq_refl))|].
      split; [intros c Hc; rewrite EQS; apply carve_ok_same; reflexivity|].
      split.
      { unfold large_post. destruct (a_nsec st =? a_nres st) eqn:EQ;
          cbn [fin_st a_nres set_next set_live set_nres set_nsec].
        - apply Z.eqb_eq in EQ. lia.
        - lia. }
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      exists (CSec mb (sec_map_size n) n).
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      split; [reflexivity|].
      split; [intros E; rewrite HPm in E; discriminate|].
      intros _. exists mb. split; [reflexivity|]. split; [exact MA|]. split; [exact NE| exact AA]. }
    intros [st' o] RNG' A' mo' _ ((K' & X' & F') & (AK' & AH' & HW') & LM' & (MI' & HH') & FA' & (AL1 & AL2) & AP').
    split; [| exact AP'].
    exists (k + 1). unfold apost_w. cbn [fst snd].
    split; [lia|]. split; [exact (conj K' X')|]. split; [exact F'|]. split; [exact AK'|]. split; [exact AH'|].
    split; [exact HW'|]. split; [exact LM'|]. split; [exact MI'|]. split; [exact HH'|]. split; [exact FA'|].
    split; [exact AL1| exact AL2].
Qed.

                                                                                           
Theorem amalloc_safe_w : forall {rc : runConstT} NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX
    K_SEC RMAP_MAX,
  CAPC H CARVE_MAX ->
  NodesMm04.LMm.task_unmapped_base + Decode.mmap_len RMAP_MAX <= AsanPlanCore.APC.MBASE_MIN ->                                 
  D17b.ASU.MokA.MokRulesA.AMALLOC_SAFE_X NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H
    (PRE_W NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX).
Proof.
  intros rc NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX CAP HMB.
  unfold D17b.ASU.MokA.MokRulesA.AMALLOC_SAFE_X. intros st mo RNG A k n HPRE.
  eapply tsafeQ_epost_mono; [exact (amalloc_safe_w2 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX
                                      K_SEC RMAP_MAX CAP HMB st mo RNG A k n HPRE)|].
  intros r RNG' A' mo' _ [(k' & Hk) AP]. exists k'. unfold D17b.ASU.MokA.MokRulesA.apost. unfold apost_w in Hk.
  destruct Hk as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12).
  exact (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 (conj E6 (conj E7 (conj E8 (conj E9 (conj E10 (conj E11
           (conj E12 AP)))))))))))).
Qed.
