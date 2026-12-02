                                                                                                                      
                                                                                                                         
                                                                                                                       
                                                                                                          
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 MmXfer NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require MainExport.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokInvA MokKernA MokInvXA MokStepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require StepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require AFreeK.                                                     
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

                                                                              
Lemma release_in_shadow : forall mb e,
  0 < mb < e -> e <= 2 ^ 47 -> (e <= LOW_SHADOW_ADDR \/ HIGH_SHADOW_ADDR + HIGH_SHADOW_LEN <= mb) ->
  (LOW_SHADOW_ADDR <= rup (Z.shiftr mb 3 + SHADOW_OFF) PG /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn (Z.shiftr e 3 + SHADOW_OFF) PG <= LOW_SHADOW_ADDR + LOW_SHADOW_LEN)
  \/ (HIGH_SHADOW_ADDR <= rup (Z.shiftr mb 3 + SHADOW_OFF) PG
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn (Z.shiftr e 3 + SHADOW_OFF) PG <= HIGH_SHADOW_ADDR + HIGH_SHADOW_LEN).
Proof.
  intros mb e H1 H2 H3. unfold rup, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn, PG, SHADOW_OFF, LOW_SHADOW_ADDR, LOW_SHADOW_LEN, HIGH_SHADOW_ADDR, HIGH_SHADOW_LEN in *.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  pose proof (Z.div_mod (mb / 8 + 2147450880 + 4096 - 1) 4096 ltac:(lia)).
  pose proof (Z.mod_pos_bound (mb / 8 + 2147450880 + 4096 - 1) 4096 ltac:(lia)).
  pose proof (Z.div_mod (e / 8 + 2147450880) 4096 ltac:(lia)).
  pose proof (Z.mod_pos_bound (e / 8 + 2147450880) 4096 ltac:(lia)).
  pose proof (Z.div_mod mb 8 ltac:(lia)). pose proof (Z.mod_pos_bound mb 8 ltac:(lia)).
  pose proof (Z.div_mod e 8 ltac:(lia)). pose proof (Z.mod_pos_bound e 8 ltac:(lia)).
  destruct H3; [left| right]; lia.
Qed.

Section Release.
Variables (NMAX : nat) (B6 L6 B8 NL0 NA0 N0 Y0 : Z).
Variable Phi : node -> Model -> Prop.                                                              
Local Notation TSQ := (tsafeQ node nstepA Phi D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX)).

Theorem step_release : forall k st xs mo RNG A mb e,
  (nsafeA NMAX (NMadvise (rup (Z.shiftr mb 3 + SHADOW_OFF) PG) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn (Z.shiftr e 3 + SHADOW_OFF) PG - rup (Z.shiftr mb 3 + SHADOW_OFF) PG) MADV_DONTNEED) mo -> StepB.NF (NMadvise (rup (Z.shiftr mb 3 + SHADOW_OFF) PG) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn (Z.shiftr e 3 + SHADOW_OFF) PG - rup (Z.shiftr mb 3 + SHADOW_OFF) PG) MADV_DONTNEED) mo -> D17b.ASU.MokA.MokA.roomA NMAX (NMadvise (rup (Z.shiftr mb 3 + SHADOW_OFF) PG) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn (Z.shiftr e 3 + SHADOW_OFF) PG - rup (Z.shiftr mb 3 + SHADOW_OFF) PG) MADV_DONTNEED) mo -> Phi (NMadvise (rup (Z.shiftr mb 3 + SHADOW_OFF) PG) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn (Z.shiftr e 3 + SHADOW_OFF) PG - rup (Z.shiftr mb 3 + SHADOW_OFF) PG) MADV_DONTNEED) mo) ->
  INVX B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A ->
  In (mb, e) (secs st xs) ->
  rup (Z.shiftr mb 3 + SHADOW_OFF) PG < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn (Z.shiftr e 3 + SHADOW_OFF) PG ->
  room_at NMAX NL0 NA0 k st xs mo ->
  TSQ RNG A (enode (NMadvise (rup (Z.shiftr mb 3 + SHADOW_OFF) PG)
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn (Z.shiftr e 3 + SHADOW_OFF) PG - rup (Z.shiftr mb 3 + SHADOW_OFF) PG) MADV_DONTNEED)
                   (adec_madvise (rup (Z.shiftr mb 3 + SHADOW_OFF) PG)
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn (Z.shiftr e 3 + SHADOW_OFF) PG - rup (Z.shiftr mb 3 + SHADOW_OFF) PG))) mo
    (eQ (fun _ RNG' A' mo' => INVX B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo' RNG' A'
           /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo)
           /\ (forall p, A' p -> bv_unsigned p < rup (Z.shiftr mb 3 + SHADOW_OFF) PG
                                 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn (Z.shiftr e 3 + SHADOW_OFF) PG <= bv_unsigned p)
           /\ vm_only mo mo')).
Proof.
  intros k st xs mo RNG A mb e HPhi (K & X & F) Hin Hbe [R1 R2].
  destruct (mx_place _ _ _ _ _ _ _ _ X mb e Hin) as (P1 & P2 & P3 & P4 & P5 & P6).
  destruct (mx_resv _ _ _ _ _ _ _ _ X) as (_ & _ & _ & _ & _ & _ & TOPB).
  pose proof (mx_wf _ _ _ _ _ _ _ _ X) as [Hwf Hmat].
  destruct (mx_shadow _ _ _ _ _ _ _ _ X) as [SHM _].
  set (b := rup (Z.shiftr mb 3 + SHADOW_OFF) PG) in *. set (e' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn (Z.shiftr e 3 + SHADOW_OFF) PG) in *.
  assert (Bal : b mod 4096 = 0) by (unfold b, rup, PG; apply Z_mod_mult).
  assert (Eal : e' mod 4096 = 0) by (unfold e', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.rdn, PG; apply Z_mod_mult).
  assert (B0 : 0 <= b) by (unfold b, rup, PG, SHADOW_OFF; rewrite Z.shiftr_div_pow2 by lia;
                            pose proof (Z.div_pos mb (2 ^ 3) ltac:(lia) ltac:(lia));
                            pose proof (Z.div_pos (mb / 2 ^ 3 + 2147450880 + 4096 - 1) 4096 ltac:(lia) ltac:(lia)); lia).
  assert (SHIN : exists sa sl, In (Z_to_bv 64 sa, Z_to_bv 64 sl) (vm_maps (m_vmmaps mo))
                   /\ region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 sa) (Z_to_bv 64 sl) = true
                   /\ region_free (vm_noaccess (m_vmmaps mo)) (Z_to_bv 64 sa) (Z_to_bv 64 sl) = true
                   /\ 0 <= sa /\ 0 <= sl /\ sa + sl < 2 ^ 64 /\ sa <= b /\ e' <= sa + sl).
  { destruct (release_in_shadow mb e ltac:(lia) ltac:(lia) P5) as [[Q1 Q2]|[Q1 Q2]].
    - destruct (SHM (LOW_SHADOW_ADDR, LOW_SHADOW_LEN) (or_introl eq_refl)) as (M & RR & RN).
      exists LOW_SHADOW_ADDR, LOW_SHADOW_LEN. unfold LOW_SHADOW_ADDR, LOW_SHADOW_LEN in *. repeat split; auto; lia.
    - destruct (SHM (HIGH_SHADOW_ADDR, HIGH_SHADOW_LEN) (or_intror (or_introl eq_refl))) as (M & RR & RN).
      exists HIGH_SHADOW_ADDR, HIGH_SHADOW_LEN. unfold HIGH_SHADOW_ADDR, HIGH_SHADOW_LEN in *. repeat split; auto; lia. }
  destruct SHIN as (sa & sl & SM & SR & SN & S0 & S1 & S2 & S3 & S4).
  assert (Ub : bv_unsigned (Z_to_bv 64 b) = b) by (apply unsigned_lit; lia).
  assert (Ul : bv_unsigned (Z_to_bv 64 (e' - b)) = e' - b) by (apply unsigned_lit; lia).
  assert (NZ : page_round_up_Z (e' - b) = e' - b).
  { unfold page_round_up_Z, page_size. pose proof (Z.div_mod (e' - b) 4096 ltac:(lia)).
    pose proof (Z.div_mod (e' - b + 4096 - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (e' - b + 4096 - 1) 4096 ltac:(lia)).
    assert ((e' - b) mod 4096 = 0).
    { pose proof (Z.div_mod e' 4096 ltac:(lia)). pose proof (Z.div_mod b 4096 ltac:(lia)).
      replace (e' - b) with ((e' / 4096 - b / 4096) * 4096) by lia. apply Z_mod_mult. }
    lia. }
  assert (OK : madvise_dontneed_ok (m_vmmaps mo) (Z_to_bv 64 b) (Z_to_bv 64 (page_round_up_Z (bv_unsigned (Z_to_bv 64 (e' - b))))) = true).
  { rewrite Ul, NZ. unfold madvise_dontneed_ok. rewrite (region_free_sub _ sa sl b (e' - b)), (map_contains_sub _ sa sl b (e' - b)),
      (region_free_sub _ sa sl b (e' - b)); try reflexivity; try assumption; lia. }
  assert (DB : madvise_dontneed_b (int32 (Z_to_bv 64 MADV_DONTNEED)) = true) by (vm_compute; reflexivity).
  assert (W0 : w_is0 (Z_to_bv 64 (e' - b)) = false) by (rewrite w_is0_lit by lia; apply Z.eqb_neq; lia).
  assert (GW : (two_pow_64 <=? bv_unsigned (Z_to_bv 64 b) + page_round_up_Z (bv_unsigned (Z_to_bv 64 (e' - b)))) = false)
    by (rewrite Ub, Ul, NZ; apply Z.leb_gt; unfold two_pow_64; lia).
  assert (GA : negb (Z.eqb (bv_unsigned (Z_to_bv 64 b) mod page_size) 0) = false)
    by (rewrite Ub; unfold page_size; rewrite Bal; reflexivity).
  pose proof (mk_nonlazy _ _ _ _ _ _ _ K) as NL.
  assert (PSZ : 0 <= Z.of_nat NMAX * page_size) by (unfold page_size; lia).
  assert (ACC : acct_ok NMAX RNG A mo) by (apply (acct_of_inv NMAX B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A K X F); lia).
  apply tsafeQ_enode; [exact ACC| |].
  -                       
                                                                                                                      
    apply HPhi; [split; [| exact I]| exact I| exact I]. cbn [nsafeA0 nsafe]. unfold madvise_safe_bA. rewrite GA, DB, W0. cbn [negb].
    rewrite GW. exact OK.
  -                                           
                                                                                                               
                                                                                                 
    intros rsp mo' evs Hst. cbn [nstepA] in Hst. pose proof (AFreeK.nstep_madvise_vm_only _ _ _ _ _ _ _ Hst) as VMO.
    apply -> NodesMem.nstep_madvise_iffA in Hst. destruct Hst as [H _].
    unfold check_madvise in H. rewrite GA, DB, W0 in H. cbn [negb] in H. rewrite GW in H. cbv zeta in H. rewrite OK in H.
    destruct rsp as [r ws zs us cs ci].
    destruct ws; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
    match type of H with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
    injection H as <- _. apply andb_prop in E as [E0 E1]. apply listNN_eqb_eq in E1. subst zs.
    assert (R0 : bv_unsigned r = 0) by (unfold w_is0, bv_eqb in E0; apply Z.eqb_eq in E0; rewrite E0; reflexivity).
    set (mo1 := madvise_dontneed_next mo (Z_to_bv 64 b) (Z_to_bv 64 (page_round_up_Z (bv_unsigned (Z_to_bv 64 (e' - b)))))).
    set (A' := fun p => A p /\ D17b.ASU.MokA.MokA.pg_outside b (e' - b) p).
    assert (PGO : forall p, A' p -> bv_unsigned p < b \/ e' <= bv_unsigned p).
    { intros p [_ Hp]. unfold D17b.ASU.MokA.MokA.pg_outside in Hp. rewrite Ub, Ul, NZ in Hp. lia. }
    exists (fpnw (m_vm_lazy mo1) A'), A'. split; [| split; [| split]].
    +                                                            
      unfold D17b.ASU.MokA.MokA.fstepS2. rewrite Z.eqb_refl. intros b0 j Hb0 Hout.
      destruct (my_nw _ _ _ _ _ _ _ F b0 j Hb0) as [NW0 NW1]. split; [| split; assumption].
      intros k0 Hk0 Hb0r.
      pose proof (fp_ok_largest _ _ _ (my_fp _ _ _ _ _ _ _ F) b0 j Hb0 k0 Hk0 Hb0r) as [NLz|HA]; [left; exact NLz| right].
      split; [exact HA|]. unfold D17b.ASU.MokA.MokA.fp_outside in Hout. rewrite Ub, Ul, NZ in Hout. unfold D17b.ASU.MokA.MokA.pg_outside. rewrite Ub, Ul, NZ.
      assert (Y : 0 <= b0 + Z.of_nat k0 < 2 ^ 64) by lia.
      pose proof (page_base_of_range (b0 + Z.of_nat k0) Y) as PB. unfold page_size in PB.
      destruct Hout as [O|O]; [left; lia| right].
      unfold page_base_of, page_size in *. rewrite unsigned_lit in PB |- *
        by (pose proof (Z.div_mod (b0 + Z.of_nat k0) 4096 ltac:(lia)); pose proof (Z.mod_pos_bound (b0 + Z.of_nat k0) 4096 ltac:(lia)); lia).
      pose proof (Z.div_mod e' 4096 ltac:(lia)).
      assert (e' / 4096 <= (b0 + Z.of_nat k0) / 4096) by (apply Z.div_le_mono; lia). lia.
    +                                                                       
      unfold D17b.ASU.MokA.MokA.alw_stepA. cbn [eff_ret]. rewrite R0, Z.eqb_refl. cbn [andb]. intros p Hp Ho. split; assumption.
    +                           
      destruct ACC as (_ & (L & ND & HLn & HL) & C3). split; [apply footprint_ok_fpnw|]. split; [| exact C3].
      exists L. split; [exact ND|]. split; [exact HLn|]. intros p [Hp _]. exact (HL p Hp).
    +                                                     
      intros x _. split; [| split; [reflexivity| split; [exact PGO| exact VMO]]]. split; [destruct K; constructor; assumption| split].
      * destruct X. constructor; try assumption.
        split; [exact Hwf|].
        transitivity (List.filter (page_outside_range (bv_unsigned (Z_to_bv 64 b))
                        (bv_unsigned (Z_to_bv 64 b) + bv_unsigned (Z_to_bv 64 (page_round_up_Z (bv_unsigned (Z_to_bv 64 (e' - b)))))))
                        (m_vm_materialized mo)); [reflexivity| rewrite Hmat; reflexivity].
      * destruct F as [FP (L & ND & HL & Hlen) NW]. constructor; [apply footprint_ok_fpnw| | intros b0 j0 [_ H0]; exact H0].
        exists L. split; [exact ND|]. split; [| exact Hlen]. intros p [Hp _]. exact (HL p Hp).
Qed.
End Release.
