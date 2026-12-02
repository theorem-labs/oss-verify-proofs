                     
                                                        
                                                                 
                     
                                                                                                               
                                                                                                                     
                                                                                          
                                                                                                    
                                                                                                                 
                                      
                                                                                  
                                                                                                                     
                                                                                                              
                                                                                         
                                                                                           
                                                                                      
                                                                              
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlanSound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require AsanCeil.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase ALayout AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase A_j2pLay A_j2pRep4 A_j2pRep5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pHeap A_j2pRep1 AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStartA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

                                                                                                                           
                       
                                                                                                                           
                                                     
Lemma ledger_den_in : forall V l maps b n k, ledger_den V l maps -> In (LMap b n k) l -> In (wa (zv V b), wa n) maps.
Proof.
  intros V l. induction l as [|e l IH]; intros maps b n k HD HI; [destruct HI|].
  destruct HI as [->|HI].
  - destruct HD as (maps' & -> & _). left. reflexivity.
  - destruct e as [b' n' k'|n'].
    + destruct HD as (maps' & -> & HD'). right. exact (IH _ _ _ _ HD' HI).
    + destruct HD as [HD'|(iv & maps' & -> & _ & HD')]; [exact (IH _ _ _ _ HD' HI)| right; exact (IH _ _ _ _ HD' HI)].
Qed.

                                                                            
Fixpoint ledger_nsum (l : list lentry) : Z :=
  match l with
  | [] => 0
  | LMap _ n _ :: l' => n + ledger_nsum l'
  | LFog n :: l' => n + ledger_nsum l'
  end.

Definition lentry_szok (e : lentry) : bool :=
  match e with LMap _ n _ => (0 <=? n) && (n <? 2 ^ 64) | LFog n => 0 <=? n end.

Lemma live_bytes_app : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a s] l1 IH]; intros l2; cbn [app live_bytes]; [lia| rewrite IH; lia]. Qed.

Lemma live_bytes_nonneg : forall l, 0 <= live_bytes l.
Proof. induction l as [|[a s] l IH]; cbn [live_bytes]; [lia| pose proof (bv_unsigned_in_range _ s); lia]. Qed.

                                                                                               
Lemma ledger_den_size : forall V l maps, forallb lentry_szok l = true -> ledger_den V l maps ->
  (length maps <= length l)%nat /\ live_bytes maps <= ledger_nsum l.
Proof.
  intros V l. induction l as [|e l IH]; intros maps OK HD.
  - cbn in HD. subst maps. cbn. lia.
  - cbn [forallb] in OK. apply andb_prop in OK as [OKe OK].
    destruct e as [b n k|n]; cbn [lentry_szok] in OKe.
    + apply andb_prop in OKe as [O1 O2]. apply Z.leb_le in O1. apply Z.ltb_lt in O2.
      destruct HD as (maps' & -> & HD'). destruct (IH maps' OK HD') as [L1 L2].
      cbn [length live_bytes ledger_nsum snd]. rewrite wa_unsigned by lia. lia.
    + apply Z.leb_le in OKe.
      destruct HD as [HD'|(iv & maps' & -> & HS & HD')].
      * destruct (IH maps OK HD') as [L1 L2]. cbn [length ledger_nsum]. lia.
      * destruct (IH maps' OK HD') as [L1 L2]. destruct iv as [a s]. cbn [snd] in HS.
        cbn [length live_bytes ledger_nsum]. lia.
Qed.

                                                               
Lemma ivs_sep_seps : forall l, ivs_sep l -> AsanPlanSound.APS.seps l.
Proof.
  induction l as [|p l IH]; intros H; constructor.
  - apply Forall_forall. intros q Hq. apply In_nth_error in Hq as [j Hj].
    exact (H 0%nat (S j) p q ltac:(lia) eq_refl Hj).
  - apply IH. intros i j p' q' Hij Hi Hj. exact (H (S i) (S j) p' q' ltac:(lia) Hi Hj).
Qed.

                                                                                
Lemma region_free_of_none : forall (l : list (word * word)) (lo n : word), 0 < bv_unsigned n ->
  (forall a sz, In (a, sz) l -> 0 < bv_unsigned sz) ->
  (forall x : word, bv_unsigned lo <= bv_unsigned x < bv_unsigned lo + bv_unsigned n -> ~ in_ivs (bv_unsigned x) l) ->
  region_free l lo n = true.
Proof.
  intros l lo n Hn HP HN. apply region_free_intro. intros a sz Hin.
  destruct (iv_overlap lo n a sz) eqn:E; [|reflexivity]. exfalso.
  unfold iv_overlap in E. apply andb_prop in E as [E1 E2]. apply Z.ltb_lt in E1. apply Z.ltb_lt in E2.
  pose proof (HP a sz Hin) as Hs.
  pose proof (bv_unsigned_in_range _ lo) as Rlo. pose proof (bv_unsigned_in_range _ a) as Ra.
  unfold bv_modulus in Rlo, Ra. change (Z.of_N 64) with 64 in Rlo, Ra.
  set (x := Z.max (bv_unsigned lo) (bv_unsigned a)).
  assert (Ex : bv_unsigned (Z_to_bv 64 x) = x).
  { rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|]. unfold bv_modulus, x. change (Z.of_N 64) with 64. lia. }
  apply (HN (Z_to_bv 64 x)); rewrite Ex; [unfold x; lia|].
  exists (a, sz). split; [exact Hin|]. cbn [fst snd]. unfold x. lia.
Qed.

                                                                                                                 
Lemma carved_init : forall sb pa a, D17b.ASU.MokA.MokInvA.carved (ainit sb pa) a <-> D17b.ASU.MokA.MokInvA.in_rng a (sb + K_SPACE_SIZE) 0x1000.
Proof.
  intros sb pa a. unfold D17b.ASU.MokA.MokInvA.carved. split.
  - intros [(c & Hc & [H|H])|H]; [| |exact H];
      unfold get_cls in H; cbn [ainit a_cls] in H; rewrite lookup_empty in H; cbn in H; unfold D17b.ASU.MokA.MokInvA.in_rng in H; lia.
  - intros H. right. exact H.
Qed.

Lemma ptr_init : forall sb pa a, ~ D17b.ASU.MokA.MokInvA.ptr_committed (ainit sb pa) a.
Proof. intros sb pa a H. unfold D17b.ASU.MokA.MokInvA.ptr_committed, D17b.ASU.MokA.MokInvA.in_rng in H. cbn [ainit a_ptr_array a_nres] in H. lia. Qed.

Lemma carved_total_init : forall sb pa, D17b.ASU.MokA.MokInvA.carved_total (ainit sb pa) = 4096.
Proof. intros. reflexivity. Qed.

Lemma secs_init : forall sb pa, D17b.ASU.MokA.MokInvA.secs (ainit sb pa) [] = [].
Proof. intros. reflexivity. Qed.

Lemma sec_totalx_init : forall sb pa, D17b.ASU.MokA.MokInvA.sec_totalx (ainit sb pa) [] = 0.
Proof. intros. reflexivity. Qed.

                                            
                                            
Definition res_end_of (l : list (word * word)) : Z :=
  fold_right (fun iv m => Z.max m (bv_unsigned (fst iv) + bv_unsigned (snd iv))) 0 l.
Definition res_end : Z := res_end_of (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs).

Lemma res_end_of_ge : forall l a sz, In (a, sz) l -> bv_unsigned a + bv_unsigned sz <= res_end_of l.
Proof.
  induction l as [|[a' sz'] l IH]; intros a sz H; [destruct H|].
  cbn [res_end_of fold_right fst snd]. destruct H as [E|H].
  - inversion E; subst. lia.
  - specialize (IH a sz H). unfold res_end_of in IH. lia.
Qed.

                                                  
Lemma res_below : forall a sz, In (a, sz) (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs) -> bv_unsigned a + bv_unsigned sz <= res_end.
Proof. intros a sz H. exact (res_end_of_ge _ a sz H). Qed.

                                                                      
Lemma region_free_res : forall lo n : word, res_end <= bv_unsigned lo -> region_free (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs) lo n = true.
Proof.
  intros lo n H. apply region_free_intro. intros a sz Hin. pose proof (res_below a sz Hin).
  unfold iv_overlap. replace (bv_unsigned lo <? bv_unsigned a + bv_unsigned sz) with false
    by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

                                                                                       
                                                                                                                   
Lemma region_free_of_disj : forall (l : list (word * word)) (iv : word * word) (lo n : word),
  Forall (fun q => bv_unsigned (fst iv) + bv_unsigned (snd iv) <= bv_unsigned (fst q)
                  \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst iv)) l ->
  bv_unsigned (fst iv) <= bv_unsigned lo -> bv_unsigned lo + bv_unsigned n <= bv_unsigned (fst iv) + bv_unsigned (snd iv) ->
  region_free l lo n = true.
Proof.
  intros l iv lo n HF H1 H2. apply region_free_intro. intros a sz Hin.
  pose proof (proj1 (Forall_forall _ _) HF _ Hin) as D. cbn [fst snd] in D.
  unfold iv_overlap. apply Bool.andb_false_iff.
  destruct D as [D|D]; first [left; apply Z.ltb_ge; lia | right; apply Z.ltb_ge; lia].
Qed.

                                                                      
Ltac inled := unfold asan_ledger; repeat (first [left; reflexivity | right]).

                                                                                                                           
                             
                                                                                                                           
Section InvStart.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - stack_max_size.
  Hypothesis HFIT : bv_unsigned (en_sp en) + entry_stack_span (in_argv inp) (in_envp inp) <= 2 ^ 47.
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (D17b.ASU.AsanTopDefs.L_start en V).
  Local Notation st0 := (D17b.ASU.A_j2pRep1.jst LL).

                                               
  Definition B6s : Z := Eval cbv [zv D17b.ASU.MokA.MokStartA.sp_base] in zv V D17b.ASU.MokA.MokStartA.sp_base.
  Definition L6s : Z := Eval cbv [D17b.ASU.MokA.MokStartA.sp_size] in D17b.ASU.MokA.MokStartA.sp_size.
  Definition B8s : Z := Eval cbv [D17b.ASU.A_j2pBase.jV Nat.eqb] in 4096 * D17b.ASU.A_j2pBase.jV 0 V 239%nat.
  Lemma B6s_is : B6s = 4096 * V 208%nat.
  Proof. reflexivity. Qed.
  Lemma L6s_is : L6s = 137439023104.
  Proof. reflexivity. Qed.
  Lemma B8s_is : B8s = 4096 * V 226%nat.
  Proof. reflexivity. Qed.
  Definition NL0s : Z := asan_eager.
  Definition N0s : Z := Z.of_nat (length (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo))).
  Definition Y0s : Z := live_bytes (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)).

                                                            
  Hypothesis SP_NOACC : forall a, B6s <= a < B6s + L6s ->
    (D17b.ASU.MokA.MokInvA.in_rng a (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 <-> ~ in_ivs a (vm_noaccess (m_vmmaps mo))).
  Hypothesis SP_NOLAZY : forall a, D17b.ASU.MokA.MokInvA.in_rng a (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 ->
    page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo) = false.
  Hypothesis LAZY_OWNED : forall p, page_in_ranges p (m_vm_lazy mo) = true ->
    exists b s, In (b, s) (vm_maps (m_vmmaps mo)) /\ bv_unsigned b < bv_unsigned p + page_size /\ bv_unsigned p < bv_unsigned b + bv_unsigned s.
  Hypothesis NOACC_POS : forall a n, In (a, n) (vm_noaccess (m_vmmaps mo)) -> 0 < bv_unsigned n.
                                                             
  Hypothesis LAZY_AL : forall q, In q (m_vm_lazy mo) -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0.

  Lemma st0_eq : st0 = ainit (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg LL) B8s.
  Proof. reflexivity. Qed.

                                                                      
                                             
                       
  Lemma start_n0y0 : 0 <= N0s <= 2 ^ 12 /\ 0 <= Y0s <= 2 ^ 45.
  Proof.
    pose proof (j_mod _ _ _ _ _ _ J) as AM.
                                                                                                                     
                               
    destruct (D17b.ASU.MainEntry.am_reserved _ _ _ _ AM) as (rx & RES & _ & RXN & RXB).
    pose proof (D17b.ASU.MainEntry.am_maps _ _ _ _ AM) as MAPS.
    assert (OK : forallb lentry_szok asan_ledger = true) by (vm_compute; reflexivity).
    destruct (ledger_den_size V _ _ OK MAPS) as [LN LB].
    let x := eval vm_compute in (length asan_ledger) in
      assert (L18 : length asan_ledger = x) by (vm_compute; reflexivity).
    let x := eval vm_compute in (ledger_nsum asan_ledger) in
      assert (YL : ledger_nsum asan_ledger = x) by (vm_compute; reflexivity).
    let x := eval vm_compute in (length (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs)) in
      assert (L4 : length (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs) = x) by (vm_compute; reflexivity).
    assert (YR : live_bytes (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs) <= 2 ^ 23) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (SX : forall l, live_bytes l = AsanPlanSound.APS.sum_sizes l).
    { induction l as [|[a s] l IH]; cbn [live_bytes AsanPlanSound.APS.sum_sizes fst snd]; [reflexivity| rewrite IH; reflexivity]. }
    rewrite <- SX in RXB.
    pose proof (live_bytes_nonneg (segments_reserved D17b.DUAU.Tr2.AsanW.AImg.asegs)) as YR0.
    pose proof (live_bytes_nonneg rx) as YX0.
    pose proof (live_bytes_nonneg (vm_maps (m_vmmaps mo))) as Y0.
    rewrite L18 in LN. rewrite YL in LB.
    unfold N0s, Y0s. rewrite RES, !live_bytes_app, !app_length, L4.
    unfold AsanPlanCore.APC.RESX_N, AsanPlanCore.APC.RESX_BYTES in *. lia.
  Qed.

  Lemma kall_start : D17b.ASU.MokA.MokInvA.kall B6s L6s B8s NL0s N0s Y0s st0 (D17b.ASU.AsanTopDefs.demat mo).
  Proof.
    pose proof (j_mod _ _ _ _ _ _ J) as AM.
    pose proof (D17b.ASU.MainEntry.am_maps _ _ _ _ AM) as MAPS. pose proof (D17b.ASU.MainEntry.am_kinds _ _ _ _ AM) as KINDS.
    pose proof (j_alayout_ok en inp w V m mo J HAT D17b.ASU.A_j2pHeap.A_J2P_U D17b.ASU.A_j2pHeap.A_J2P_U_len) as AO.
    pose proof (j_space_ok en inp w V m mo J HAT D17b.ASU.A_j2pHeap.A_J2P_U) as (SAL & SO1 & SO2).
    pose proof (j_space en V D17b.ASU.A_j2pHeap.A_J2P_U) as SB.
    pose proof (j_v208 en inp w V m mo J) as (B208 & B209).
    pose proof (j_usp en inp w V m mo J) as (U1 & U2).
    pose proof (D17b.ASU.MainEntry.am_top _ _ _ _ AM) as TOP.
    pose proof (D17b.DUAU.Tr2.AsanW.ALayout.ao_res _ AO) as Ores. pose proof (D17b.DUAU.Tr2.AsanW.ALayout.ao_res_hi _ AO) as Oreshi.
    pose proof (D17b.DUAU.Tr2.AsanW.ALayout.ao_ptr _ AO) as Optr. unfold D17b.DUAU.Tr2.AsanW.ALayout.aobj, D17b.DUAU.Tr2.AsanW.ABase.sclr, D17b.DUAU.Tr2.AsanW.ABase.iclr in Ores, Optr.
    assert (Eres : D17b.DUAU.Tr2.AsanW.ALayout.al_res (jL usp V D17b.ASU.A_j2pHeap.A_J2P_U) = 4096 * V 208%nat) by reflexivity.
    assert (Eptr : D17b.DUAU.Tr2.AsanW.ABase.al_ptr_array (jL usp V D17b.ASU.A_j2pHeap.A_J2P_U) = 4096 * V 226%nat) by reflexivity.
    rewrite Eres in Ores, Oreshi. rewrite Eptr in Optr.
    unfold D17b.DUAU.Tr2.AsanW.ABase.AIMG_LO, D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, D17b.DUAU.Tr2.AsanW.ABase.KLS in Ores, Optr.
    assert (EB6 : bv_unsigned (Z_to_bv 64 B6s) = B6s).
    { unfold B6s. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity| unfold bv_modulus; change (Z.of_N 64) with 64; lia]. }
    assert (EB8 : bv_unsigned (Z_to_bv 64 B8s) = B8s).
    { unfold B8s. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity| unfold bv_modulus; change (Z.of_N 64) with 64; lia]. }
    assert (Isp : In (LMap (ZMul (ZLit 4096) (ZV 208)) 137439023104 AsanPlan.AP.KRW) asan_ledger) by inled.
    assert (Ipa : In (LMap (ZMul (ZLit 4096) (ZV 226)) 8388608 AsanPlan.AP.KNONELAZY) asan_ledger) by inled.
    assert (Ilo : In (LMap (ZLit 2147446784) 268435456 AsanPlan.AP.KRWLAZY) asan_ledger) by inled.
    assert (Ihi : In (LMap (ZLit 2201439137792) 15392894357504 AsanPlan.AP.KRWLAZY) asan_ledger) by inled.
    assert (Igp : In (LMap (ZLit 2415882240) 2199023255552 AsanPlan.AP.KNONELAZY) asan_ledger) by inled.
    pose proof (ledger_den_in _ _ _ _ _ _ MAPS Isp) as Msp. pose proof (ledger_den_in _ _ _ _ _ _ MAPS Ipa) as Mpa.
    pose proof (ledger_den_in _ _ _ _ _ _ MAPS Ilo) as Mlo. pose proof (ledger_den_in _ _ _ _ _ _ MAPS Ihi) as Mhi.
    pose proof (ledger_den_in _ _ _ _ _ _ MAPS Igp) as Mgp.
    pose proof (proj1 (Forall_forall _ _) KINDS _ Ipa) as Kpa. pose proof (proj1 (Forall_forall _ _) KINDS _ Ilo) as Klo.
    pose proof (proj1 (Forall_forall _ _) KINDS _ Ihi) as Khi.
    cbn [lentry_kind_ok zv] in Kpa, Klo, Khi. cbn [zv] in Msp, Mpa, Mlo, Mhi, Mgp.
    change (m_vmmaps (D17b.ASU.AsanTopDefs.demat mo)) with (m_vmmaps mo).
    change (m_vm_lazy (D17b.ASU.AsanTopDefs.demat mo)) with (m_vm_lazy mo).
    unfold D17b.ASU.A_j2pRep1.jst, D17b.ASU.AsanTopDefs.L_start. rewrite Eptr.
    split.
    -            
      unfold D17b.ASU.MokA.MokInvA.mok_kinv. constructor.
      + exact Msp.
      + cbn [ainit a_space_beg]. rewrite SB. unfold B6s, L6s, K_SPACE_SIZE. lia.
      + split; [exact Mpa| reflexivity].
      + intros a Ha. rewrite carved_init. apply SP_NOACC. exact Ha.
      + intros a Ha. split; [intros H; exfalso; exact (ptr_init _ _ _ H)|].
        intros Hn. exfalso. apply Hn. exists (wa (4096 * V 226%nat), wa 8388608). split; [exact Kpa|].
        cbn [fst snd]. unfold wa. fold B8s. rewrite EB8.
        rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; change (Z.of_N 64) with 64; lia).
        unfold K_PTRARR_RESERVE in Ha. exact Ha.
      + intros a [Hc|Hp]; [rewrite carved_init in Hc; exact (SP_NOLAZY a Hc)| exfalso; exact (ptr_init _ _ _ Hp)].
      + intros mb e Hin. rewrite secs_init in Hin. destruct Hin.
      + rewrite carved_total_init, sec_totalx_init. cbn [ainit a_nres].
        change (nonlazy_bytes (D17b.ASU.AsanTopDefs.demat mo)) with (nonlazy_bytes mo).
        pose proof (D17b.ASU.MainEntry.am_nonlazy _ _ _ _ AM). unfold NL0s. lia.
    -             
      constructor.
      + cbn [ainit a_space_beg]. exact SAL.
      + exact (ivs_sep_seps _ (D17b.ASU.MainEntry.am_sep _ _ _ _ AM)).
      +                                                                                 
                                                                                              
        pose proof (D17b.ASU.MainEntry.am_mres _ _ _ _ AM) as MRES.
        pose proof (proj1 (Forall_forall _ _) MRES _ Msp) as D6. pose proof (proj1 (Forall_forall _ _) MRES _ Mpa) as D8.
        unfold alloc_top, stack_max_size. rewrite TOP.
        unfold B6s, B8s, L6s, K_PTRARR_RESERVE, Gap.CEIL in *.
                                                                            
                                                                                                                        
        pose proof (D17b.ASU.A_j2pFldC.pfact_find V _ (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104
                      (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608)))
                      140737496743936) (D17b.ASU.A_j2pFldC.j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)) as DS6.
        pose proof (D17b.ASU.A_j2pFldC.pfact_find V _ (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608
                      (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608)))
                      140737496743936) (D17b.ASU.A_j2pFldC.j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)) as DS8.
        cbn [pfact_ok zv] in DS6, DS8.
        pose proof (j_Vsp _ _ _ _ _ _ J) as SPv. pose proof (j_V _ _ _ _ _ _ J 6%nat) as BV6.
        pose proof (j_V _ _ _ _ _ _ J 0%nat) as BV0. pose proof (j_V _ _ _ _ _ _ J 10%nat) as BV10.
        assert (BV6' : 16 * V 6%nat <= 4095) by (rewrite (j_V6 _ _ _ _ _ _ J); Z.div_mod_to_equations; lia).
        assert (TOP6 : 4096 * V 208%nat + 137439023104 <= usp - 8388608)
          by (clear - DS6 SPv U1 U2 B208 B209 BV6 BV6' BV0 BV10; Z.div_mod_to_equations; lia).
        assert (TOP8 : 4096 * V 226%nat + 8388608 <= usp - 8388608)
          by (clear - DS8 SPv U1 U2 Optr BV6 BV6' BV0 BV10; Z.div_mod_to_equations; lia).
        pose proof (j_V _ _ _ _ _ _ J 208%nat) as BV208. pose proof (j_V _ _ _ _ _ _ J 226%nat) as BV226.
        split; [lia|]. split; [lia|].
        split; [apply (region_free_of_disj _ _ _ _ D6); cbn [fst snd]; rewrite !Z_to_bv_unsigned, !bv_wrap_small; first [solve [clear - BV208 BV226 B208 B209 TOP6 TOP8 U1 U2; lia] | solve [clear - BV208 BV226 B208 B209 TOP6 TOP8 U1 U2; unfold bv_modulus; change (Z.of_N 64) with 64; lia] | lia | (unfold bv_modulus; change (Z.of_N 64) with 64; lia)]|].
        split; [apply (region_free_of_disj _ _ _ _ D8); cbn [fst snd]; rewrite !Z_to_bv_unsigned, !bv_wrap_small; first [solve [clear - BV208 BV226 B208 B209 TOP6 TOP8 U1 U2; lia] | solve [clear - BV208 BV226 B208 B209 TOP6 TOP8 U1 U2; unfold bv_modulus; change (Z.of_N 64) with 64; lia] | lia | (unfold bv_modulus; change (Z.of_N 64) with 64; lia)]|].
        split; [clear - TOP6; lia|]. split; [clear - TOP8; lia|].
        split; [exact (D17b.ASU.MainEntry.am_mbase _ _ _ _ AM)| clear - U1 U2; lia].
      + split.
        * intros ib Hib. cbn in Hib. destruct Hib as [<-|[<-|[]]].
          all: cbn [fst snd].
          1: (split; [assumption|]); (split; [first [ solve [apply (region_free_of_disj _ _ _ _ (proj1 (Forall_forall _ _) (D17b.ASU.MainEntry.am_mres _ _ _ _ AM) _ Mlo));
                                     cbn [fst snd]; vm_compute; first [discriminate | lia]]
                            | solve [apply (region_free_of_disj _ _ _ _ (proj1 (Forall_forall _ _) (D17b.ASU.MainEntry.am_mres _ _ _ _ AM) _ Mhi));
                                     cbn [fst snd]; vm_compute; first [discriminate | lia]] ]|]);                
            (apply region_free_of_none; [vm_compute; reflexivity| exact NOACC_POS|]);
            unfold LOW_SHADOW_ADDR, LOW_SHADOW_LEN, HIGH_SHADOW_ADDR, HIGH_SHADOW_LEN;
            intros x Hx; rewrite Z_to_bv_unsigned, bv_wrap_small in Hx by (unfold bv_modulus; change (Z.of_N 64) with 64; lia);
            rewrite Z_to_bv_unsigned, bv_wrap_small in Hx by (unfold bv_modulus; change (Z.of_N 64) with 64; lia);
            first [ exact (proj1 (Klo x ltac:(lia))) | exact (proj1 (Khi x ltac:(lia))) ].
          1: (split; [assumption|]); (split; [first [ solve [apply (region_free_of_disj _ _ _ _ (proj1 (Forall_forall _ _) (D17b.ASU.MainEntry.am_mres _ _ _ _ AM) _ Mlo));
                                     cbn [fst snd]; vm_compute; first [discriminate | lia]]
                            | solve [apply (region_free_of_disj _ _ _ _ (proj1 (Forall_forall _ _) (D17b.ASU.MainEntry.am_mres _ _ _ _ AM) _ Mhi));
                                     cbn [fst snd]; vm_compute; first [discriminate | lia]] ]|]);                
            (apply region_free_of_none; [vm_compute; reflexivity| exact NOACC_POS|]);
            unfold LOW_SHADOW_ADDR, LOW_SHADOW_LEN, HIGH_SHADOW_ADDR, HIGH_SHADOW_LEN;
            intros x Hx; rewrite Z_to_bv_unsigned, bv_wrap_small in Hx by (unfold bv_modulus; change (Z.of_N 64) with 64; lia);
            rewrite Z_to_bv_unsigned, bv_wrap_small in Hx by (unfold bv_modulus; change (Z.of_N 64) with 64; lia);
            first [ exact (proj1 (Klo x ltac:(lia))) | exact (proj1 (Khi x ltac:(lia))) ].
        * exact Mgp.
      + intros mb e Hin. rewrite secs_init in Hin. destruct Hin.
      + rewrite secs_init, sec_totalx_init. cbn [length].
        change (m_vmmaps (D17b.ASU.AsanTopDefs.demat mo)) with (m_vmmaps mo). unfold N0s, Y0s. lia.
      + split; [|reflexivity]. unfold BackingAlgebra.model_ivs_wf.
        change (m_vmmaps (D17b.ASU.AsanTopDefs.demat mo)) with (m_vmmaps mo).
        change (m_vm_lazy (D17b.ASU.AsanTopDefs.demat mo)) with (m_vm_lazy mo).
        pose proof (D17b.ASU.MainEntry.am_bounds _ _ _ _ AM) as BD. pose proof (D17b.ASU.MainEntry.am_noaccess_wf _ _ _ _ AM) as NW.
        pose proof (D17b.ASU.MainEntry.am_lazy_bounds _ _ _ _ AM) as LB.
        split; [|split; [|split]].
        * intros q Hq. pose proof (proj1 (Forall_forall _ _) BD q Hq) as Bq. cbv beta in Bq.
          unfold BackingAlgebra.iv_wf, BackingAlgebra.B, BackingAlgebra.S. destruct Bq as (_ & _ & _ & _ & _ & Bq). lia.
        * intros q Hq. exact (proj1 (Forall_forall _ _) NW q Hq).
        * intros q Hq. pose proof (proj1 (Forall_forall _ _) LB q Hq) as Bq. cbv beta in Bq.
          unfold BackingAlgebra.iv_wf, BackingAlgebra.B, BackingAlgebra.S. destruct Bq as (_ & Bq). lia.
        * unfold AsanCeil.init_sp_ok, sp_window_lo. rewrite TOP. lia.
      + cbn [ainit a_nres]. reflexivity.
      + unfold noaccess_pages_owned. intros a n Hin. split; [exact (NOACC_POS a n Hin)|].
        intros x Hx. destruct (D17b.ASU.MainEntry.am_noaccess_sub _ _ _ _ AM x (ex_intro _ (a, n) (conj Hin Hx))) as ([b s] & Hb & Hbx).
        exists b, s. split; [exact Hb|]. cbn [fst snd] in Hbx. unfold page_round_down_Z, page_size.
        Z.div_mod_to_equations. lia.
      + exact LAZY_OWNED.
      +                                  
        rewrite secs_init. split; [constructor| intros mb e []].
      +          
        exact LAZY_AL.
  Qed.

                                                                                
  Lemma finvy_start : D17b.ASU.MokA.MokInvA.mok_finvy D17b.ASU.MokA.MokStartA.A0_PAGES 0 st0 [] (D17b.ASU.AsanTopDefs.demat mo)
                        (D17b.ASU.MokA.MokStartA.RNG0s en V mo) (D17b.ASU.MokA.MokStartA.A0s en V).
  Proof.
    unfold D17b.ASU.A_j2pRep1.jst. constructor.
    - exact (D17b.ASU.MokA.MokStartA.footprint_ok_nw (m_vm_lazy mo) (D17b.ASU.MokA.MokStartA.A0s en V)).
    - destruct (D17b.ASU.MokA.MokStartA.a0_pages en inp w V m mo J) as (Lp & ND & LEN & IN).
      exists Lp. split; [exact ND|]. split; [intros p Hp; left; exact (IN p Hp)|].
      rewrite secs_init, carved_total_init. cbn [ainit a_nres length]. unfold page_size, K_CHUNKS_BLOCK.
      Z.div_mod_to_equations. lia.
    -                                                     
      exact (D17b.ASU.MokA.MokStartA.rng0_nw en V mo).
  Qed.

                                                                          
  Theorem inv_core_start : forall (H : Z -> Z) (OWNA : list (aptr * Z) -> PStateA -> Model -> Prop),
    OWNA [] (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo) -> (forall c, 0 <= H c) ->
    OWNA [] (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo)
    /\ D17b.ASU.MokA.MokInvA.kall B6s L6s B8s NL0s N0s Y0s (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) (D17b.ASU.AsanTopDefs.demat mo)
    /\ HighWaterA.ahw (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) /\ HighWaterA.hw_ok H (psa_m (D17b.ASU.AsanTopDefs.s0A LL)).
  Proof.
    intros H OWNA HO HH. change (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) with st0.
    destruct (HighWaterA.hw_init (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg LL) B8s) as [HW1 HW2].
    split; [exact HO|]. split; [exact kall_start|]. split; [exact HW1| exact (HW2 H HH)].
  Qed.

                                    
  Lemma secs_st0 : D17b.ASU.MokA.MokInvA.secs (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) [] = [].
  Proof. reflexivity. Qed.

                                    
  Lemma room_start : forall NMAX : nat, asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    nonlazy_bytes (D17b.ASU.AsanTopDefs.demat mo) + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps (D17b.ASU.AsanTopDefs.demat mo)).
  Proof.
    intros NMAX HL. pose proof (D17b.ASU.MainEntry.am_nonlazy _ _ _ _ (j_mod _ _ _ _ _ _ J)).
    change (nonlazy_bytes (D17b.ASU.AsanTopDefs.demat mo)) with (nonlazy_bytes mo).
    change (vm_limit (m_vmmaps (D17b.ASU.AsanTopDefs.demat mo))) with (vm_limit (m_vmmaps mo)). unfold page_size. lia.
  Qed.

                                                                                                 
                                     
  Theorem inv_core_full : forall (NMAX : nat) (K_SEC : Z) (H : Z -> Z)
      (OWNA : list (aptr * Z) -> PStateA -> Model -> Prop),
    OWNA [] (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo) -> (forall c, 0 <= H c) -> 0 <= K_SEC ->
    asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    OWNA [] (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo)
    /\ D17b.ASU.MokA.MokInvA.kall B6s L6s B8s NL0s N0s Y0s (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) (D17b.ASU.AsanTopDefs.demat mo)
    /\ HighWaterA.ahw (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) /\ HighWaterA.hw_ok H (psa_m (D17b.ASU.AsanTopDefs.s0A LL))
    /\ D17b.ASU.MokA.MokInvA.secs (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) [] = [] /\ 0 <= D17b.ASU.MokA.MokInvA.carved_total (psa_m (D17b.ASU.AsanTopDefs.s0A LL))
    /\ 0 <= a_nres (psa_m (D17b.ASU.AsanTopDefs.s0A LL))
    /\ 0 <= D17b.ASU.MokA.MokStartA.A0_PAGES /\ 0 <= K_SEC
    /\ nonlazy_bytes (D17b.ASU.AsanTopDefs.demat mo) + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps (D17b.ASU.AsanTopDefs.demat mo)).
  Proof.
    intros NMAX K_SEC H OWNA HO HH HK HL.
    destruct (inv_core_start H OWNA HO HH) as (HO' & HK1 & HW1 & HW2).
    split; [exact HO'|]. split; [exact HK1|]. split; [exact HW1|]. split; [exact HW2|].
    split; [exact secs_st0|].
    change (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) with st0. unfold D17b.ASU.A_j2pRep1.jst.
    rewrite carved_total_init. cbn [ainit a_nres].
    split; [lia|]. split; [lia|]. split; [unfold D17b.ASU.MokA.MokStartA.A0_PAGES; vm_compute; discriminate|].
    split; [exact HK| exact (room_start NMAX HL)].
  Qed.

                                                                      
  Theorem inv_fp_start : forall NMAX : nat,
    D17b.ASU.MokA.MokStartA.A0_PAGES <= Z.of_nat NMAX -> asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    D17b.ASU.MokA.MokInvA.mok_finvy D17b.ASU.MokA.MokStartA.A0_PAGES 0 (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) [] (D17b.ASU.AsanTopDefs.demat mo)
      (D17b.ASU.MokA.MokStartA.RNG0s en V mo) (D17b.ASU.MokA.MokStartA.A0s en V)
    /\ ITreeAU2.acct_ok NMAX (D17b.ASU.MokA.MokStartA.RNG0s en V mo) (D17b.ASU.MokA.MokStartA.A0s en V) (D17b.ASU.AsanTopDefs.demat mo).
  Proof.
    intros NMAX HN HL. change (psa_m (D17b.ASU.AsanTopDefs.s0A LL)) with st0.
    split; [exact finvy_start| exact (D17b.ASU.MokA.MokStartA.acct_startA en inp w V m mo J NMAX HN HL)].
  Qed.

                                                           
  Theorem inv_start : forall (NMAX : nat) (K_SEC : Z) (H : Z -> Z) (OWNA : list (aptr * Z) -> PStateA -> Model -> Prop),
    OWNA [] (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo) -> (forall c, 0 <= H c) -> 0 <= K_SEC ->
    D17b.ASU.MokA.MokStartA.A0_PAGES <= Z.of_nat NMAX -> asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    D17b.ASU.MokA.MokLogicA.INV NMAX B6s L6s B8s NL0s D17b.ASU.MokA.MokStartA.A0_PAGES N0s Y0s K_SEC H OWNA []
      (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo) (D17b.ASU.MokA.MokStartA.RNG0s en V mo) (D17b.ASU.MokA.MokStartA.A0s en V) 0.
  Proof.
    intros NMAX K_SEC H OWNA HO HH HK HN HL.
    destruct (inv_core_start H OWNA HO HH) as (HO' & HK1 & HW1 & HW2).
    destruct (inv_fp_start NMAX HN HL) as (HF & HA).
    unfold D17b.ASU.MokA.MokLogicA.INV. split; [exact HO'|]. split; [exact HK1|]. split; [exact HF|]. split; [exact HA|].
    split; [exact HW1|]. split; [exact HW2| lia].
  Qed.
End InvStart.
