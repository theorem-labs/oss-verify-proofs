                                                                                                                    
                                                                                                                       
                                                                                                                   
                                                                                                                   
                                                                                                                    
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState ITree Nodes Decode MmapComplete NodesMm04.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 MmXfer NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require MainExport.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokInvA MokKernA MokInvXA MokStepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require StepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlan AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

                                                                           
Definition grant_post (r n : word) (mo : Model) : Model :=
  with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps mo)) ((r, n) :: vm_maps (m_vmmaps mo)) (vm_noaccess (m_vmmaps mo))
                            (vm_start_brk (m_vmmaps mo)) (vm_brk (m_vmmaps mo)) (vm_limit (m_vmmaps mo))
                            (vm_mmap_base (m_vmmaps mo)) (vm_init_sp (m_vmmaps mo))) mo.

Lemma f_anon_nr : mmap_noreserve_b (Z_to_bv 64 F_ANON) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma region_free_app_split : forall l1 l2 a n, region_free (l1 ++ l2) a n = region_free l1 a n && region_free l2 a n.
Proof. induction l1 as [|[b s] l1 IH]; intros l2 a n; cbn; [reflexivity|]. rewrite IH, andb_assoc. reflexivity. Qed.

                                    
Lemma nstep_mmap_anon_rw : forall len mo rsp mo' evs, 0 < len < 2^64 ->
  nstep (NMmap 0 len PROT_RW F_ANON) mo rsp mo' evs ->
  (rsp = mkEffectU (eff_ret rsp) [] [] [] [] [] /\ errno_ret_in mmap_errnos (eff_ret rsp) = true /\ mo' = mo)
  \/ (rsp = mkEffectU (eff_ret rsp) [] [(eff_ret rsp, Z_to_bv 64 (mmap_len len))] [] [] []
      /\ bv_unsigned (eff_ret rsp) mod page_size = 0 /\ 0 < bv_unsigned (eff_ret rsp)
      /\ bv_unsigned (eff_ret rsp) + mmap_len len <= alloc_top (m_vmmaps mo)
      /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (eff_ret rsp) (Z_to_bv 64 (mmap_len len)) = true
      /\ mo' = grant_post (eff_ret rsp) (Z_to_bv 64 (mmap_len len)) mo).
Proof.
  intros len mo rsp mo' evs Hlen H.
                                                                                                                           
  apply (proj1 (nstep_mmap_iff 0 len PROT_RW F_ANON mo rsp mo' evs ltac:(vm_compute; reflexivity))) in H.
  destruct H as [H _]. unfold check_mmap in H.
  assert (O1 : negb (mmap_off_aligned_b (Z_to_bv 64 0)) = false) by (vm_compute; reflexivity).
  assert (O2 : negb (mmap_anon_b (Z_to_bv 64 F_ANON)) = false) by (vm_compute; reflexivity).
  assert (O3 : w_is0 (Z_to_bv 64 len) = false) by (rewrite w_is0_lit by lia; apply Z.eqb_neq; lia).
  assert (O4 : mmap_modeled_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 F_ANON) (Z_to_bv 64 0) = true) by (vm_compute; reflexivity).
  rewrite O1, O2, O3, O4 in H. cbv iota beta in H.
  assert (NZ : page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) = mmap_len len) by (rewrite unsigned_lit by lia; reflexivity).
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret].
  destruct ws; [|discriminate]. destruct us; [|destruct zs; discriminate]. destruct cs; [|destruct zs; discriminate].
  destruct ci; [|destruct zs; discriminate].
  destruct (errno_ret_in mmap_errnos r) eqn:Herr.
  - destruct zs; [|discriminate]. injection H as <- _. left. split; [reflexivity|]. split; reflexivity.
  - right. cbv zeta in H. rewrite NZ in H.
                                                                                                                      
                                                                                      
    match type of H with (if place_declined_b ?k ?v ?a ?n then _ else _) = _ =>
      destruct (place_declined_b k v a n); [discriminate|] end.
    match type of H with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
    injection H as <- _.
    apply andb_prop in E as [E E6]. apply andb_prop in E as [E E5].
    apply listNN_eqb_eq in E6. subst zs.
    assert (Hp : 0 < mmap_len len) by (unfold mmap_len, page_round_up_Z, page_size; Z.div_mod_to_equations; lia).
    assert (Ha : mmap_len len mod page_size = 0) by (unfold mmap_len, page_round_up_Z, page_size; Z.div_mod_to_equations; lia).
    destruct (Placement.linux_place_is_admissible _ _ _ _ _ Hp Ha E) as (E1 & E2 & E3 & E4).
    split; [reflexivity|]. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|].
    unfold grant_post, with_mmap_backing. rewrite f_anon_nr. reflexivity.
Qed.

                                 
Lemma iv_count_le_S : forall P e, BackingAlgebra.iv_count P e <= BackingAlgebra.S e.
Proof.
  intros P e. unfold BackingAlgebra.iv_count. pose proof (BackingAlgebra.zcount_le_len P (BackingAlgebra.B e) (Z.to_nat (BackingAlgebra.S e))).
  pose proof (BackingAlgebra.S_range e). rewrite Z2Nat.id in H by lia. exact H.
Qed.

Lemma grant_nonlazy : forall r n mo, BackingAlgebra.model_ivs_wf mo -> bv_unsigned r + bv_unsigned n <= 2^64 ->
  nonlazy_bytes (grant_post r n mo) <= nonlazy_bytes mo + bv_unsigned n.
Proof.
  intros r n mo (Wm & Wn & Wl & Wsp) Hhi.
  assert (Wm' : BackingAlgebra.ivs_wf (vm_maps (m_vmmaps (grant_post r n mo)))).
  { apply BackingAlgebra.ivs_wf_cons; [apply BackingAlgebra.iv_wf_intro; exact Hhi| exact Wm]. }
  pose proof (vm_backing_used_split mo) as S1. pose proof (vm_backing_used_split (grant_post r n mo)) as S2.
  rewrite (BackingAlgebra.vm_backing_used_sem_maps mo Wm) in S1.
  rewrite (BackingAlgebra.vm_backing_used_sem_maps _ Wm') in S2.
  change (vm_maps (m_vmmaps (grant_post r n mo))) with ((r, n) :: vm_maps (m_vmmaps mo)) in S2.
  change (vm_noaccess (m_vmmaps (grant_post r n mo))) with (vm_noaccess (m_vmmaps mo)) in S2.
  change (m_vm_lazy (grant_post r n mo)) with (m_vm_lazy mo) in S2.
  change (m_vm_materialized (grant_post r n mo)) with (m_vm_materialized mo) in S2.
  cbn [BackingAlgebra.sum_count] in S2.
  lazymatch type of S2 with context [BackingAlgebra.iv_count ?P (r, n)] => pose proof (iv_count_le_S P (r, n)) as Z1 end.
  unfold BackingAlgebra.S in Z1. cbn [snd] in Z1. lia.
Qed.

Lemma page_in_grant : forall z len y, 0 <= z -> z mod 4096 = 0 -> len mod 4096 = 0 -> z <= y < z + len ->
  z <= y / 4096 * 4096 /\ y / 4096 * 4096 + 4096 <= z + len.
Proof.
  intros z len y H0 H1 H2 H3. pose proof (Z.div_mod y 4096 ltac:(lia)). pose proof (Z.mod_pos_bound y 4096 ltac:(lia)).
  pose proof (Z.div_mod z 4096 ltac:(lia)). pose proof (Z.div_mod len 4096 ltac:(lia)).
  assert (z / 4096 <= y / 4096) by (apply Z.div_le_mono; lia).
  assert (y / 4096 < z / 4096 + len / 4096) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.

Lemma shad_add : forall z len, 0 <= z -> z mod 4096 = 0 -> 0 <= len -> shad (z + len) = shad z + shlen len.
Proof.
  intros z len H0 H1 H2.
  assert (H8 : z mod 8 = 0).
  { pose proof (Z.div_mod z 4096 ltac:(lia)). rewrite H1, Z.add_0_r in H. rewrite H, Z.mul_comm.
    replace 4096 with (512 * 8) by reflexivity. rewrite Z.mul_assoc. apply Z_mod_mult. }
  pose proof (shad_diff z (z + len) H0 H8 ltac:(lia)). unfold shlen. rewrite Z.shiftr_div_pow2 by lia.
  change (2^3) with 8. replace (z + len - z) with len in H by lia. lia.
Qed.

Lemma secs_app1 : forall st xs iv, secs st (xs ++ [iv]) = secs st xs ++ [iv].
Proof. intros. unfold secs. rewrite app_assoc. reflexivity. Qed.

Lemma fold_add_c : forall (l : list Z) c, fold_right Z.add c l = fold_right Z.add 0 l + c.
Proof. induction l as [|x l IH]; intros c; cbn [fold_right]; [lia| rewrite IH; lia]. Qed.

Lemma sec_totalx_app1 : forall st xs z len, sec_totalx st (xs ++ [(z, z + len)]) = sec_totalx st xs + len.
Proof.
  intros. unfold sec_totalx. rewrite secs_app1, map_app, fold_right_app. cbn [map fold_right fst snd].
  rewrite fold_add_c. lia.
Qed.

Lemma secs_len_app1 : forall st xs iv, length (secs st (xs ++ [iv])) = (length (secs st xs) + 1)%nat.
Proof. intros. rewrite secs_app1, length_app. reflexivity. Qed.

                                                                                                                   
                                                                                                                     
                                                                                                                    
                                                                             
Lemma mbase_le_top : forall h, AsanPlan.AP.MBASE_MIN <= bv_unsigned (vm_mmap_base h) -> Gap.CEIL <= alloc_top h ->
  AsanPlanCore.APC.MBASE_MIN <= mmap_top h.
Proof.
  intros h HB HC.
  assert (E : AsanPlan.AP.MBASE_MIN = AsanPlanCore.APC.MBASE_MIN) by reflexivity.
  assert (MC : (AsanPlanCore.APC.MBASE_MIN <=? Gap.CEIL) = true) by (vm_compute; reflexivity).
  apply Z.leb_le in MC.
  assert (CM : (Gap.CEIL mod page_size =? 0) = true) by (vm_compute; reflexivity).
  apply Z.eqb_eq in CM.
  assert (PS : 0 < page_size) by (unfold page_size; lia).
  assert (D : Gap.CEIL / page_size <= alloc_top h / page_size) by (apply Z.div_le_mono; lia).
  pose proof (Z.div_mod Gap.CEIL page_size ltac:(lia)) as DM.
  assert (R : Gap.CEIL / page_size * page_size <= alloc_top h / page_size * page_size)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  unfold mmap_top, page_round_down_Z. apply Z.min_glb; lia.
Qed.

Lemma mb_cap_of : forall len cap, 0 < len -> len mod 4096 = 0 -> len <= cap ->
  LMm.task_unmapped_base + mmap_len cap <= AsanPlanCore.APC.MBASE_MIN ->
  LMm.task_unmapped_base + mmap_len len <= AsanPlanCore.APC.MBASE_MIN.
Proof.
  intros len cap H0 Ha Hc Hm. rewrite (mmap_len_aligned len) by lia.
  pose proof (mmap_len_bound cap ltac:(lia)) as B. lia.
Qed.

               
Section LargeMap.
Variables (NMAX : nat) (ATOP B6 L6 B8 NL0 NA0 N0 Y0 : Z).
Variable Phi : node -> Model -> Prop.                                                              
Local Notation TSQ := (tsafeQ node nstepA Phi D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX)).

Theorem step_largemap : forall k st xs mo RNG A len,
  (nsafeA NMAX (NMmap 0 len PROT_RW F_ANON) mo -> StepB.NF (NMmap 0 len PROT_RW F_ANON) mo -> D17b.ASU.MokA.MokA.roomA NMAX (NMmap 0 len PROT_RW F_ANON) mo -> Phi (NMmap 0 len PROT_RW F_ANON) mo) ->
  INVX B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A ->
  8192 <= len < 2^47 -> len mod 4096 = 0 ->
  (forall z, room_at NMAX NL0 NA0 (k + 1) st (xs ++ [(z, z + len)]) mo) ->
  (N0 + Z.of_nat (length (secs st xs)) + 1) * (len + 4095) + (Y0 + sec_totalx st xs) <= Gap.CEIL - Gap.FLOOR ->
  LMm.task_unmapped_base + mmap_len len <= AsanPlanCore.APC.MBASE_MIN ->                                                    
  TSQ RNG A (enode (NMmap 0 len PROT_RW F_ANON) (adec_mmap ATOP len PROT_RW)) mo
    (eQ (fun z RNG' A' mo' => INVX B6 L6 B8 NL0 NA0 N0 Y0 (k + 1) st (xs ++ [(z, z + len)]) mo' RNG' A' /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) /\ vm_only mo mo')).
Proof.
  intros k st xs mo RNG A len HPhi (K & X & F) Hl0 Hll Hroom HGap HMB.
  destruct (Hroom 0) as [R1 R2].
  rewrite sec_totalx_app1 in R1.
  pose proof (mx_wf _ _ _ _ _ _ _ _ X) as [Hwf Hmat]. pose proof Hwf as (Wm & Wn & Wl & Wsp).
  pose proof (mx_seps _ _ _ _ _ _ _ _ X) as Hseps.
  destruct (mx_resv _ _ _ _ _ _ _ _ X) as (H6 & H8 & RF6 & RF8 & T6 & T8 & MBF & TOPB).
  pose proof (alloc_top_room (m_vmmaps mo)) as TR. unfold two_pow_64, stack_max_size in TR.
  assert (ML : mmap_len len = len) by (apply mmap_len_aligned; lia).
  assert (NZ : page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) = len) by (rewrite unsigned_lit by lia; exact ML).
  pose proof (mk_nonlazy _ _ _ _ _ _ _ K) as NL.
  assert (PSZ : 0 <= Z.of_nat NMAX * page_size) by (unfold page_size; lia).
  assert (ACC : acct_ok NMAX RNG A mo).
  { apply (acct_of_inv NMAX B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A K X F); [lia|].
    unfold shadow_pages_boundy, shadow_pages_boundx in *. rewrite sec_totalx_app1, secs_len_app1 in R2.
    assert (D1 : (carved_total st + 8 * a_nres st + sec_totalx st xs) / 8 / page_size
                 <= (carved_total st + 8 * a_nres st + (sec_totalx st xs + len)) / 8 / page_size)
      by (apply Z.div_le_mono; [unfold page_size; lia|]; apply Z.div_le_mono; lia).
    set (q1 := (carved_total st + 8 * a_nres st + sec_totalx st xs) / 8 / page_size) in *; set (q2 := (carved_total st + 8 * a_nres st + (sec_totalx st xs + len)) / 8 / page_size) in *; set (q3 := a_nres st / K_CHUNKS_BLOCK) in *; clearbody q1 q2 q3; clear - R2 D1; lia. }
  assert (NF0 : StepB.NF (NMmap 0 len PROT_RW F_ANON) mo).
  { cbn [StepB.NF]. intros rsp0 mo0 evs0 Hst0.
    destruct (errno_of (eff_ret rsp0)) as [e0|] eqn:He; [exfalso| reflexivity].
    assert (MOD : mmap_modeled_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 F_ANON) (Z_to_bv 64 0) = true) by (vm_compute; reflexivity).
    assert (TOPX : LMm.task_unmapped_base + mmap_len len <= mmap_top (m_vmmaps mo))
      by (pose proof (mbase_le_top (m_vmmaps mo) MBF (proj1 TOPB)); lia).
    destruct (nstep_mmap_rw_err_refusable 0 len PROT_RW F_ANON ltac:(lia) mo rsp0 mo0 evs0 e0 MOD TOPX Hst0 He) as (_ & RR & _ & _).
    destruct (mx_count _ _ _ _ _ _ _ _ X) as [C1 C2].
    pose proof (Gap.length_filter_le Gap.in_band_b (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo))) as LF.
    pose proof (Gap.vm_gap_available_intro_N (m_vmmaps mo) len (N0 + Z.of_nat (length (secs st xs))) len
                  (Y0 + sec_totalx st xs) ltac:(lia) ltac:(lia) ltac:(lia) C2 ltac:(lia)) as GAP.
    rewrite <- ML in GAP.
    rewrite (grant_refusable_false_intro (Z_to_bv 64 F_ANON) mo (mmap_len len) f_anon_nr
               ltac:(rewrite (vm_backing_used_canon mo Hmat), ML; lia) GAP) in RR. discriminate. }
  apply tsafeQ_enode; [exact ACC| |].
  -                                                        
    apply HPhi; [split| exact NF0 | cbn [D17b.ASU.MokA.MokA.roomA]; right; rewrite NZ; lia].
    + cbn [nsafeA0]. unfold mmap_safeA_b. pose proof (nsafe_mmap_rw_null len mo) as X0. cbn [nsafe] in X0.
      change PROT_RW with (PROT_READ + PROT_WRITE). change F_ANON with (MAP_PRIVATE + MAP_ANONYMOUS). exact X0.
    + cbn [nslack]. rewrite NZ. split; [| split].
      * right. left. lia.
      * left. unfold mmap_fixed_repl. rewrite repl_commit by (first [exact f_anon_nr | lia]).
        pose proof (commit_nonlazy 0 len mo ltac:(lia) ltac:(lia) ltac:(lia) Hwf Hmat Hseps). lia.
      * left. unfold mmap_fixed_span_repl.
        pose proof (mk_nonlazy_span_le mo F_ANON 0 len Hwf Hmat f_anon_nr ltac:(lia) ltac:(lia) ltac:(lia)). lia.
  -                   
    intros rsp mo' evs Hst. apply nstepA_nstep_mmap in Hst; [| exact f_anon_nr].
    pose proof Hst as VMO. apply nstep_mm_vm_only in VMO; [destruct VMO as [VMO _]| exact f_anon_nr].
    destruct (nstep_mmap_anon_rw len mo rsp mo' evs ltac:(lia) Hst) as [(Ersp & Herr & ->)|(Ersp & G1 & G2 & G3 & G4 & ->)].
    +                                                           
      apply errno_ret_in_true in Herr as (e0 & He0 & Hr). destruct He0 as [<- | []].
      assert (RU : bv_unsigned (eff_ret rsp) mod page_size <> 0).
      { rewrite Hr. rewrite errno_ret_unsigned by (unfold ENOMEM; lia). intros E. vm_compute in E. discriminate. }
      exists (fpnw (m_vm_lazy mo) A), A. split; [| split; [| split]].
      * unfold D17b.ASU.MokA.MokA.fstepS2, D17b.DUAU.Tr2.AsanW.AProto.fstepS, fstepA. split; [split|split].
        -- exact (fpnw_le _ _ A A _ (my_fp _ _ _ _ _ _ _ F) (my_nw _ _ _ _ _ _ _ F) (fun p H => H) (alw_le_refl A)).
        -- intros _ Hal. exfalso. exact (RU Hal).
        -- intros _ _ Hal. exfalso. exact (RU Hal).
        -- apply fpnw_bw.
      * cbn [D17b.ASU.MokA.MokA.alw_stepA]. apply alw_le_refl.
      * destruct ACC as (_ & C2 & C3). split; [apply footprint_ok_fpnw| split; assumption].
      * intros x Hx. exfalso. rewrite Ersp in Hx. unfold adec_mmap in Hx. change (PROT_RW =? 0) with false in Hx.
        cbv iota in Hx. unfold dec_mmap in Hx. rewrite Hr, errno_of_errno_ret in Hx by (unfold ENOMEM; lia). discriminate.
    +                   
      set (r := eff_ret rsp) in *. set (z := bv_unsigned r) in *.
      rewrite ML in G3, G4 |- *.
      assert (Er : Z_to_bv 64 z = r) by (apply Z_to_bv_bv_unsigned).
      assert (Un : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
      unfold page_size in G1.
      assert (Hz0 : 0 <= z) by (unfold z; apply bv_unsigned_in_range).
      rewrite region_free_app_split in G4. apply andb_true_iff in G4 as [GR GM].
                                                
      assert (MISS : forall b s, In (b, s) (vm_maps (m_vmmaps mo)) -> z + len <= bv_unsigned b \/ bv_unsigned b + bv_unsigned s <= z).
      { intros b s Hin. pose proof (region_free_In _ _ _ b s GM Hin) as D. rewrite Un in D. exact D. }
                                                       
      assert (NOAC : forall y, z <= y < z + len -> ~ MainExport.in_ivs y (vm_noaccess (m_vmmaps mo))).
      { intros y Hy (iv & Hin & Hiv). destruct iv as [a' n'].
        destruct (mx_owned _ _ _ _ _ _ _ _ X a' n' Hin) as [_ Ho]. cbn [fst snd] in Hiv.
        destruct (Ho y Hiv) as (b & s & Hbs & B1 & B2). unfold page_round_down_Z, page_size in *.
        pose proof (page_in_grant z len y Hz0 G1 Hll Hy). destruct (MISS b s Hbs); lia. }
      assert (NOLZ : forall y, z <= y < z + len -> page_in_ranges (page_base_of y) (m_vm_lazy mo) = false).
      { intros y Hy. destruct (page_in_ranges (page_base_of y) (m_vm_lazy mo)) eqn:E; [|reflexivity]. exfalso.
        destruct (mx_lazy_owned _ _ _ _ _ _ _ _ X _ E) as (b & s & Hbs & B1 & B2).
        pose proof (page_base_of_range y ltac:(lia)) as PB. unfold page_base_of, page_size in *.
        rewrite unsigned_lit in B1, B2, PB by (pose proof (Z.div_mod y 4096 ltac:(lia)); pose proof (Z.mod_pos_bound y 4096 ltac:(lia)); lia).
        pose proof (page_in_grant z len y Hz0 G1 Hll Hy). destruct (MISS b s Hbs); lia. }
      set (n := Z_to_bv 64 len) in *.
      set (mo1 := grant_post r n mo).
      set (A' := fun p => A p \/ exists y, shad z <= y < shad z + shlen len /\ p = page_base_of y).
      assert (SHZ : shad (z + len) = shad z + shlen len) by (apply shad_add; lia).
      destruct (shad_range z len Hz0 ltac:(lia) ltac:(lia)) as [SH1 SH2].
      set (xs' := xs ++ [(z, z + len)]).
      assert (Esx : sec_totalx st xs' = sec_totalx st xs + len) by (apply sec_totalx_app1).
      assert (Eln : length (secs st xs') = (length (secs st xs) + 1)%nat) by (apply secs_len_app1).
      assert (Hin' : forall iv, In iv (secs st xs') <-> In iv (secs st xs) \/ iv = (z, z + len)).
      { intros iv. unfold xs'. rewrite secs_app1, in_app_iff. cbn [In]. split; [intros [H|[H|[]]]; auto| intros [H|H]; auto]. }
      assert (Hnl : nonlazy_bytes mo1 <= nonlazy_bytes mo + len).
      { pose proof (grant_nonlazy r n mo Hwf ltac:(unfold n; rewrite Un; lia)) as GN. unfold n in GN. rewrite Un in GN. exact GN. }
      destruct (mx_shadow _ _ _ _ _ _ _ _ X) as [SHM GAPM].
                                                                            
      assert (PLACE : z + len <= LOW_SHADOW_ADDR \/ HIGH_SHADOW_ADDR + HIGH_SHADOW_LEN <= z).
      { destruct (SHM (LOW_SHADOW_ADDR, LOW_SHADOW_LEN) (or_introl eq_refl)) as (ML1 & _ & _).
        destruct (SHM (HIGH_SHADOW_ADDR, HIGH_SHADOW_LEN) (or_intror (or_introl eq_refl))) as (MH1 & _ & _).
        cbn [fst snd] in ML1, MH1.
        pose proof (MISS _ _ ML1) as D1. pose proof (MISS _ _ MH1) as D2. pose proof (MISS _ _ GAPM) as D3.
        unfold LOW_SHADOW_ADDR, LOW_SHADOW_LEN, HIGH_SHADOW_ADDR, HIGH_SHADOW_LEN, GAP_ADDR, GAP_LEN in *.
        rewrite !unsigned_lit in D1, D2, D3 by lia. lia. }
      assert (K' : mok_kinvx B6 L6 B8 NL0 st xs' mo1).
      { constructor.
        - right. exact (mk_space_map _ _ _ _ _ _ _ K).
        - exact (mk_space_in _ _ _ _ _ _ _ K).
        - destruct (mk_ptr_map _ _ _ _ _ _ _ K) as [P1 P2]. split; [right; exact P1| exact P2].
        - exact (mk_carved _ _ _ _ _ _ _ K).
        - exact (mk_ptr _ _ _ _ _ _ _ K).
        - exact (mk_nolazy _ _ _ _ _ _ _ K).
        - intros mb e Hin. apply Hin' in Hin as [Hin|Heq].
          + destruct (mk_sec _ _ _ _ _ _ _ K mb e Hin) as [Hm Hz']. split; [right; exact Hm| exact Hz'].
          + injection Heq as -> ->. split.
            * left. f_equal; [symmetry; exact Er| unfold n; f_equal; lia].
            * intros y Hy. split; [exact (NOAC y Hy)|]. unfold page_base. rewrite unsigned_lit by lia. exact (NOLZ y Hy).
        - rewrite Esx. lia. }
      assert (X' : mok_kext B6 L6 B8 N0 Y0 st xs' mo1).
      { constructor.
        - exact (mx_align _ _ _ _ _ _ _ _ X).
        - change (vm_maps (m_vmmaps mo1)) with ((r, n) :: vm_maps (m_vmmaps mo)). constructor; [| exact Hseps].
          apply Forall_forall. intros [b s] Hbs. unfold APS.iv_disjoint. cbn [fst snd]. fold z. unfold n. rewrite Un.
          exact (MISS b s Hbs).
        - exact (mx_resv _ _ _ _ _ _ _ _ X).
        - split; [| right; exact GAPM]. intros ib Hib. destruct (SHM ib Hib) as (M & R & N). split; [right; exact M|].
          split; assumption.
        - intros mb e Hin. apply Hin' in Hin as [Hin|Heq]; [exact (mx_place _ _ _ _ _ _ _ _ X mb e Hin)|].
          injection Heq as -> ->. split; [lia|]. split; [exact G1|]. split.
          + replace (z + len) with (z + (len / 4096) * 4096) by (pose proof (Z.div_mod len 4096 ltac:(lia)); lia).
            rewrite Z_mod_plus_full. exact G1.
          + split; [exact G3| split; [exact PLACE| lia]].
        - destruct (mx_count _ _ _ _ _ _ _ _ X) as [C1 C2]. rewrite Esx, Eln.
          change (vm_maps (m_vmmaps mo1)) with ((r, n) :: vm_maps (m_vmmaps mo)).
          change (vm_reserved (m_vmmaps mo1)) with (vm_reserved (m_vmmaps mo)).
          rewrite length_app in *. cbn [length]. rewrite BackingAlgebra.live_bytes_app in *.
          cbn [live_bytes]. unfold n. rewrite Un. split; lia.
        - split; [| exact Hmat]. apply BackingAlgebra.model_ivs_wf_with_vmmaps; [exact Hwf| | exact Wn| reflexivity].
          cbn [vm_maps]. apply BackingAlgebra.ivs_wf_cons; [| exact Wm]. apply BackingAlgebra.iv_wf_intro.
          fold z. unfold n. rewrite Un. lia.
        - exact (mx_nres _ _ _ _ _ _ _ _ X).
        - intros a' n' Hin. destruct (mx_owned _ _ _ _ _ _ _ _ X a' n' Hin) as [Hp Ho]. split; [exact Hp|].
          intros x Hx. destruct (Ho x Hx) as (b & s & Hbs & B1 & B2). exists b, s. split; [right; exact Hbs| split; assumption].
        - intros p Hp. destruct (mx_lazy_owned _ _ _ _ _ _ _ _ X p Hp) as (b & s & Hbs & B1 & B2).
          exists b, s. split; [right; exact Hbs| split; assumption].
        - destruct (mx_secs_sep _ _ _ _ _ _ _ _ X) as [ND0 SP0]. split.
          + unfold xs'. rewrite secs_app1, map_app. cbn [map fst].
            apply (Permutation_NoDup (Permutation_cons_append _ _)). constructor; [| exact ND0].
            intros Hz. apply in_map_iff in Hz as ([mb2 e2] & Ef & Hin2). cbn [fst] in Ef. subst mb2.
            destruct (mk_sec _ _ _ _ _ _ _ K z e2 Hin2) as [Hm _].
            destruct (mx_place _ _ _ _ _ _ _ _ X z e2 Hin2) as (P1 & _ & _ & P4 & _).
            pose proof (MISS _ _ Hm) as D. rewrite !unsigned_lit in D by lia. lia.
          + intros mb e Hin. apply Hin' in Hin as [Hin|Heq]; [exact (SP0 mb e Hin)|].
            injection Heq as -> ->. destruct (mk_space_in _ _ _ _ _ _ _ K) as [S1 S2].
            destruct (mk_ptr_map _ _ _ _ _ _ _ K) as [PM1 PM2].
            pose proof (MISS _ _ (mk_space_map _ _ _ _ _ _ _ K)) as D6. pose proof (MISS _ _ PM1) as D8.
            unfold K_SPACE_SIZE, K_PTRARR_RESERVE in *. rewrite !unsigned_lit in D6, D8 by lia. lia.
        - exact (mx_lazy_al _ _ _ _ _ _ _ _ X). }
      destruct F as [FP (L & ND & HL & Hlen) NW].
      assert (F' : mok_finvy NA0 (k + 1) st xs' mo1 (fpnw (m_vm_lazy mo1) A') A').
      { constructor; [apply footprint_ok_fpnw| | intros b0 j0 [_ H0]; exact H0]. exists L. split; [exact ND|]. split.
        - intros p [Hp|(y & Hy & ->)].
          + destruct (HL p Hp) as [H|(mb & e & y & Hin & Hy & ->)]; [left; exact H| right].
            exists mb, e, y. split; [apply Hin'; left; exact Hin| split; [exact Hy| reflexivity]].
          + right. exists z, (z + len), y. split; [apply Hin'; right; reflexivity|]. split; [lia| reflexivity].
        - rewrite Eln. lia. }
      exists (fpnw (m_vm_lazy mo1) A'), A'. split; [| split; [| split]].
      *                         
        unfold D17b.ASU.MokA.MokA.fstepS2, D17b.DUAU.Tr2.AsanW.AProto.fstepS, fstepA. fold r z. rewrite NZ. split; [split|split].
        -- exact (fpnw_le _ _ A A' _ FP NW (fun p H => H) (fun p H => or_introl H)).
        -- intros _ _. apply rng_fpnw; [lia| lia|]. intros y Hy. left. exact (NOLZ y Hy).
        -- intros _ _ _. apply rng_fpnw; [exact SH1| exact SH2|]. intros y Hy. right. right. exists y. split; [lia| reflexivity].
        -- apply fpnw_bw.
      *                             
        cbn [D17b.ASU.MokA.MokA.alw_stepA]. intros p H. left. exact H.
      *                           
        destruct (Hroom z) as [Q1 Q2].
        apply (acct_of_inv NMAX B6 L6 B8 NL0 NA0 N0 Y0 (k + 1) st xs' mo1 _ _ K' X' F'); [| exact Q2].
        change (vm_limit (m_vmmaps mo1)) with (vm_limit (m_vmmaps mo)). exact Q1.
      *                                                  
        intros x Hx. apply adec_mmap_rw_ret in Hx. fold r z in Hx. subst x.
        split; [split; [exact K'| split; [exact X'| exact F']]| split; [reflexivity| exact VMO]].
Qed.
End LargeMap.
