                                                                                                                 
                                                                                                             
                                                                                                                     
                                                                                   
                                                            
                                                                                       
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlanSound.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokInvA MokKernA.
Import ListNotations.
Open Scope Z_scope.

                                        
Lemma range_pages_length_le2 : forall lo len, 0 <= lo -> 0 < len ->
  Z.of_nat (length (range_pages lo len)) <= len / 4096 + 2.
Proof.
  intros lo len Hlo Hlen. unfold range_pages. rewrite pages_from_length.
  pose proof (Z.div_mod lo 4096 ltac:(lia)). pose proof (Z.mod_pos_bound lo 4096 ltac:(lia)).
  pose proof (Z.div_mod (lo + len - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (lo + len - 1) 4096 ltac:(lia)).
  pose proof (Z.div_mod len 4096 ltac:(lia)). pose proof (Z.mod_pos_bound len 4096 ltac:(lia)).
  rewrite Z2Nat.id; lia.
Qed.

Lemma div_add_le : forall a b c, 0 < c -> a / c + b / c <= (a + b) / c.
Proof.
  intros a b c Hc. pose proof (Z.div_mod a c ltac:(lia)). pose proof (Z.mod_pos_bound a c Hc).
  pose proof (Z.div_mod b c ltac:(lia)). pose proof (Z.mod_pos_bound b c Hc).
  apply Z.div_le_lower_bound; [exact Hc|]. nia.
Qed.

Lemma shad_diff : forall mb e, 0 <= mb -> mb mod 8 = 0 -> mb <= e -> shad e - shad mb = (e - mb) / 8.
Proof.
  intros mb e H1 H2 H3. unfold shad, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  replace (e - mb) with (e + (- (mb / 8)) * 8) by (pose proof (Z.div_mod mb 8 ltac:(lia)); lia).
  rewrite Z.div_add by lia. lia.
Qed.

Definition sec_pages (l : list (Z * Z)) : list word :=
  flat_map (fun iv => range_pages (shad (fst iv)) (shad (snd iv) - shad (fst iv))) l.

Lemma sec_pages_length : forall l,
  (forall mb e, In (mb, e) l -> 0 <= mb < e /\ mb mod 4096 = 0 /\ e mod 4096 = 0) ->
  Z.of_nat (length (sec_pages l)) <= fold_right Z.add 0 (map (fun iv => snd iv - fst iv) l) / 8 / page_size
                                      + 2 * Z.of_nat (length l).
Proof.
  unfold page_size. induction l as [|[mb e] l IH]; intros H; [cbn; lia|].
  cbn [sec_pages flat_map map fold_right fst snd length]. fold (sec_pages l). rewrite length_app, Nat2Z.inj_add.
  destruct (H mb e (or_introl eq_refl)) as (H1 & H2 & H3).
  assert (H8 : mb mod 8 = 0).
  { pose proof (Z.div_mod mb 4096 ltac:(lia)). rewrite H2, Z.add_0_r in H0. rewrite H0, Z.mul_comm.
    replace 4096 with (512 * 8) by reflexivity. rewrite Z.mul_assoc. apply Z_mod_mult. }
  rewrite (shad_diff mb e) by lia.
  assert (P : 0 < (e - mb) / 8).
  { pose proof (Z.div_le_mono 8 (e - mb) 8 ltac:(lia)). rewrite Z.div_same in H0 by lia.
    assert (4096 <= e - mb).
    { pose proof (Z.div_mod mb 4096 ltac:(lia)). pose proof (Z.div_mod e 4096 ltac:(lia)). lia. }
    specialize (H0 ltac:(lia)). lia. }
  pose proof (range_pages_length_le2 (shad mb) ((e - mb) / 8)
               ltac:(unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.div_pos mb 8 ltac:(lia) ltac:(lia)); lia) P) as R1.
  rewrite Z.div_div in R1 by lia. change (8 * 4096) with 32768 in R1.
  specialize (IH ltac:(intros mb' e' Hin; apply H; right; exact Hin)).
  rewrite !Z.div_div in * by lia. change (8 * 4096) with 32768 in *.
  pose proof (div_add_le (e - mb) (fold_right Z.add 0 (map (fun iv => snd iv - fst iv) l)) 32768 ltac:(lia)). lia.
Qed.

Lemma sec_page_in : forall st xs p,
  (forall mb e, In (mb, e) (secs st xs) -> 0 <= mb) -> sec_page st xs p -> In p (sec_pages (secs st xs)).
Proof.
  intros st xs p Hpos (mb & e & y & Hin & Hy & ->). unfold sec_pages. apply in_flat_map. exists (mb, e).
  split; [exact Hin|]. cbn [fst snd]. apply range_pages_spec; [| lia].
  unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by (specialize (Hpos mb e Hin); lia).
  pose proof (Z.div_pos mb (2 ^ 3) ltac:(specialize (Hpos mb e Hin); lia) ltac:(lia)). lia.
Qed.

                                                    
Lemma finvy_coarse : forall NA0 k st xs mo RNG A,
  (forall mb e, In (mb, e) (secs st xs) -> 0 <= mb < e /\ mb mod 4096 = 0 /\ e mod 4096 = 0) ->
  mok_finvy NA0 k st xs mo RNG A ->
  exists L, List.NoDup L /\ (forall p, A p -> In p L) /\
    Z.of_nat (length L) <= NA0 + shadow_pages_boundy st xs + 2 * k.
Proof.
  intros NA0 k st xs mo RNG A Hpl [_ (L & ND & HL & Hlen)].
  destruct (nodup_extend L (sec_pages (secs st xs)) ND) as (L' & ND' & Hlen' & HL').
  exists L'. split; [exact ND'|]. split.
  - intros p Hp. apply HL'. destruct (HL p Hp) as [H|H]; [left; exact H| right].
    apply (sec_page_in st xs p); [intros mb e Hin; specialize (Hpl mb e Hin); lia| exact H].
  - pose proof (sec_pages_length (secs st xs) Hpl) as SP.
    unfold shadow_pages_boundy, shadow_pages_boundx, sec_totalx.
    set (T := fold_right Z.add 0 (map (fun iv => snd iv - fst iv) (secs st xs))) in *.
    unfold page_size in *. rewrite !Z.div_div in * by lia. change (8 * 4096) with 32768 in *.
    pose proof (div_add_le (carved_total st + 8 * a_nres st) T 32768 ltac:(lia)). lia.
Qed.

                                                     
Lemma acct_of_inv : forall NMAX B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A,
  mok_kinvx B6 L6 B8 NL0 st xs mo -> mok_kext B6 L6 B8 N0 Y0 st xs mo -> mok_finvy NA0 k st xs mo RNG A ->
  NL0 + carved_total st + 8 * a_nres st + sec_totalx st xs + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps mo) ->
  NA0 + shadow_pages_boundy st xs + 2 * k <= Z.of_nat NMAX ->
  acct_ok NMAX RNG A mo.
Proof.
  intros NMAX B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A K X F H1 H2.
  pose proof (mk_nonlazy _ _ _ _ _ _ _ K) as NL.
  destruct (finvy_coarse NA0 k st xs mo RNG A
              ltac:(intros mb e Hin; destruct (mx_place _ _ _ _ _ _ _ _ X mb e Hin) as (P1 & P2 & P3 & _); lia) F)
    as (L & ND & HL & Hlen).
  split; [exact (my_fp _ _ _ _ _ _ _ F)|]. split; [| lia].
  exists L. split; [exact ND|]. split; [lia| exact HL].
Qed.

                                                        
Lemma space_ptr_apart : forall B6 L6 B8 NL0 N0 Y0 st xs mo,
  mok_kinvx B6 L6 B8 NL0 st xs mo -> mok_kext B6 L6 B8 N0 Y0 st xs mo ->
  B6 + L6 <= B8 \/ B8 + K_PTRARR_RESERVE <= B6.
Proof.
  intros B6 L6 B8 NL0 N0 Y0 st xs mo K X.
  destruct (mx_resv _ _ _ _ _ _ _ _ X) as (H6 & H8 & _ & _ & T6 & T8 & _).
  pose proof (alloc_top_room (m_vmmaps mo)) as TR. unfold two_pow_64, stack_max_size in TR.
  destruct (mk_space_in _ _ _ _ _ _ _ K) as [S1 S2]. destruct (mk_ptr_map _ _ _ _ _ _ _ K) as [P1 P2].
  pose proof (mk_space_map _ _ _ _ _ _ _ K) as M6.
  unfold K_SPACE_SIZE, K_PTRARR_RESERVE in *.
  assert (NE : (Z_to_bv 64 B6, Z_to_bv 64 L6) <> (Z_to_bv 64 B8, Z_to_bv 64 K_PTRARR_RESERVE)).
  { intros E. apply (f_equal (fun p : word * word => bv_unsigned (snd p))) in E. cbn beta in E. cbn [snd] in E. rewrite !unsigned_lit in E; unfold K_PTRARR_RESERVE in *; lia. }
  pose proof (mk_seps_In_disjoint _ _ _ (mx_seps _ _ _ _ _ _ _ _ X) M6 P1 NE) as D.
  unfold APS.iv_disjoint in D. cbn [fst snd] in D. rewrite !unsigned_lit in D; unfold K_PTRARR_RESERVE in *; lia.
Qed.
