                                                                                                                   
                                                                                                                        
                                                                                                               
                                                                                                                       
                                                                                                                      
                                                        
From Stdlib Require Import ZArith List Lia Bool Permutation.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require NodesMm04.                               
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

                                              
                                                                                                        
                                                                                                         
Definition munmap_post (a n : Z) (mo : Model) : Model :=
  vm_forget_range a (a + n)
    (with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps mo)) (maps_subtract (vm_maps (m_vmmaps mo)) a (a + n))
                    (maps_subtract (vm_noaccess (m_vmmaps mo)) a (a + n)) (vm_start_brk (m_vmmaps mo))
                    (vm_brk (m_vmmaps mo)) (vm_limit (m_vmmaps mo)) (vm_mmap_base (m_vmmaps mo))
                    (vm_init_sp (m_vmmaps mo))) mo).

Lemma map_has_of_in : forall l b s, In (b, s) l -> map_has l b s = true.
Proof.
  intros l b s H. unfold map_has. apply existsb_exists. exists (b, s). split; [exact H|]. cbn [fst snd].
  rewrite !bv_eqb_refl. reflexivity.
Qed.

Lemma nstep_munmap_whole : forall mb ms mo rsp mo' evs,
  0 < mb -> mb mod 4096 = 0 -> 0 < ms -> ms mod 4096 = 0 -> mb + ms <= 2 ^ 47 ->
  In (Z_to_bv 64 mb, Z_to_bv 64 ms) (vm_maps (m_vmmaps mo)) ->
  nstep (NMunmap mb ms) mo rsp mo' evs ->
  bv_unsigned (eff_ret rsp) = 0 /\ mo' = munmap_post mb ms mo.
Proof.
  intros mb ms mo rsp mo' evs H1 H2 H3 H4 H5 Hin H.
                                                                                                                      
                                                                                                                    
                                                                                                           
  pose proof H as Hst0.
  apply -> nstep_munmap_iff in H. destruct H as [H _].
  unfold check_munmap in H.
  assert (Um : bv_unsigned (Z_to_bv 64 mb) = mb) by (apply unsigned_lit; lia).
  assert (Us : bv_unsigned (Z_to_bv 64 ms) = ms) by (apply unsigned_lit; lia).
  assert (NZ : page_round_up_Z ms = ms).
  { unfold page_round_up_Z, page_size. pose proof (Z.div_mod ms 4096 ltac:(lia)).
    pose proof (Z.div_mod (ms + 4096 - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (ms + 4096 - 1) 4096 ltac:(lia)). lia. }
  assert (G1 : negb (Z.eqb (bv_unsigned (Z_to_bv 64 mb) mod page_size) 0) || w_is0 (Z_to_bv 64 ms) = false).
  { rewrite Um, w_is0_lit by lia. unfold page_size. rewrite H2. cbn [Z.eqb negb orb]. apply Z.eqb_neq. lia. }
  rewrite G1 in H. cbv zeta in H. rewrite Us, NZ, Um in H.
  replace (TASK_SIZE <? mb + ms) with false in H by (symmetry; apply Z.ltb_ge; unfold TASK_SIZE; lia).
  rewrite (map_has_of_in _ _ _ Hin) in H.
  destruct rsp as [r ws zs us cs ci].
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  assert (NZ' : mmap_len ms = ms) by (unfold mmap_len; exact NZ).
  assert (Hno : errno_of r = None).
  { exact (AFreeK.munmap_valid_no_err mb ms mo _ mo' evs H1 ltac:(first [exact H2 | (vm_compute in H2 |- *; exact H2)])
             ltac:(lia) ltac:(rewrite NZ'; unfold TASK_SIZE; lia) Hst0). }
  match type of H with context [errno_ret_in ?es r] => destruct (errno_ret_in es r) eqn:Er end.
  { exfalso. exact (NodesMm04.errno_of_None_not_errno r _ Hno Er ltac:(reflexivity)). }
  match type of H with context [andb (w_is0 r) ?x] => destruct (andb (w_is0 r) x) eqn:E; [|discriminate] end.
  injection H as <- _. apply andb_prop in E as [E0 _].
  split; [cbn [eff_ret]; unfold w_is0, bv_eqb in E0; apply Z.eqb_eq in E0; rewrite E0; reflexivity|].
  unfold munmap_post, with_mmap_destroyed, mmap_fixed_destroyed_next. rewrite Um, Us. reflexivity.
Qed.

                                                  
Lemma sum_count_filter_le : forall (P P' : Z -> bool) (f : word * word -> bool) l,
  (forall e, In e l -> f e = true -> BA.iv_count P' e = BA.iv_count P e) ->
  BA.sum_count P' (List.filter f l) <= BA.sum_count P l.
Proof.
  intros P P' f l. induction l as [|e l IH]; intros H; cbn [List.filter BA.sum_count]; [lia|].
  pose proof (mk_iv_count_nonneg P e).
  destruct (f e) eqn:E; cbn [BA.sum_count].
  - rewrite (H e (or_introl eq_refl) E). specialize (IH ltac:(intros e' He' Hf; apply H; [right; exact He'| exact Hf])). lia.
  - specialize (IH ltac:(intros e' He' Hf; apply H; [right; exact He'| exact Hf])). lia.
Qed.

Lemma munmap_nonlazy : forall mb ms mo,
  BA.model_ivs_wf mo -> m_vm_materialized mo = [] -> APS.seps (vm_maps (m_vmmaps mo)) ->
  In (Z_to_bv 64 mb, Z_to_bv 64 ms) (vm_maps (m_vmmaps mo)) -> 0 <= mb -> 0 < ms -> mb + ms < 2 ^ 64 ->
  (forall x, mb <= x < mb + ms -> BA.covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) x = false) ->
  nonlazy_bytes (munmap_post mb ms mo) <= nonlazy_bytes mo - ms.
Proof.
  intros mb ms mo Hwf Hmat Hseps Hin Hmb Hms Hhi Hacc. pose proof Hwf as (Wm & Wn & Wl & Wsp).
  set (c := (Z_to_bv 64 mb, Z_to_bv 64 ms)) in *.
  assert (Um : bv_unsigned (Z_to_bv 64 mb) = mb) by (apply unsigned_lit; lia).
  assert (Us : bv_unsigned (Z_to_bv 64 ms) = ms) by (apply unsigned_lit; lia).
  assert (Wm' : BA.ivs_wf (vm_maps (m_vmmaps (munmap_post mb ms mo)))).
  { change (vm_maps (m_vmmaps (munmap_post mb ms mo))) with (maps_subtract (vm_maps (m_vmmaps mo)) mb (mb + ms)).
    apply BA.maps_subtract_wf; [exact Wm| lia]. }
  pose proof (vm_backing_used_split mo) as S1. pose proof (vm_backing_used_split (munmap_post mb ms mo)) as S2.
  rewrite (BA.vm_backing_used_sem_maps mo Wm) in S1. rewrite (BA.vm_backing_used_sem_maps _ Wm') in S2.
  change (vm_maps (m_vmmaps (munmap_post mb ms mo))) with (maps_subtract (vm_maps (m_vmmaps mo)) mb (mb + ms)) in S2.
  change (vm_noaccess (m_vmmaps (munmap_post mb ms mo))) with (maps_subtract (vm_noaccess (m_vmmaps mo)) mb (mb + ms)) in S2.
  change (m_vm_lazy (munmap_post mb ms mo)) with (maps_subtract (m_vm_lazy mo) mb (mb + ms)) in S2.
  change (m_vm_materialized (munmap_post mb ms mo)) with (List.filter (page_outside_range mb (mb + ms)) (m_vm_materialized mo)) in S2.
  rewrite Hmat in S1, S2. cbn [List.filter length Z.of_nat] in S1, S2.
  destruct (BA.maps_subtract_sem _ mb (mb + ms) Wn ltac:(lia)) as (_ & _ & Cn).
  destruct (BA.maps_subtract_sem _ mb (mb + ms) Wl ltac:(lia)) as (_ & _ & Cl).
  set (P := fun x => negb (BA.covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) x)) in *.
  set (P' := fun x => negb (BA.covered (maps_subtract (vm_noaccess (m_vmmaps mo)) mb (mb + ms)
                                         ++ maps_subtract (m_vm_lazy mo) mb (mb + ms)) x)) in *.
                                                                                                                      
                                                                                                                         
                                                  
  destruct (BA.maps_subtract_sem (vm_maps (m_vmmaps mo)) mb (mb + ms) Wm ltac:(lia)) as (_ & Sm & _).
  destruct (in_split _ _ Hin) as (l1 & l2 & EL).
  assert (CNT : BA.iv_count P c = ms).
  { unfold BA.iv_count, c, BA.B, BA.S. cbn [fst snd]. rewrite Um, Us. rewrite BA.zcount_true; [rewrite Z2Nat.id; lia|].
    intros x Hx. rewrite Z2Nat.id in Hx by lia. unfold P. rewrite (Hacc x Hx). reflexivity. }
  assert (Q0 : BA.iv_count (fun x => P' x && negb (BA.in_rng mb (mb + ms) x)) c = 0).
  { unfold BA.iv_count, c, BA.B, BA.S. cbn [fst snd]. rewrite Um, Us. apply BA.zcount_false.
    intros x Hx. rewrite Z2Nat.id in Hx by lia. cbv beta.
    replace (BA.in_rng mb (mb + ms) x) with true; [change (negb true) with false; apply andb_false_r|].
    symmetry. unfold BA.in_rng. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia. }
  assert (LE : forall x, (P' x && negb (BA.in_rng mb (mb + ms) x)) = true -> P x = true).
  { intros x Hx. apply andb_prop in Hx as (H1 & H2). unfold P' in H1. unfold P. cbv beta in H1 |- *.
    rewrite !BA.covered_app, Cn, Cl in H1. rewrite BA.covered_app. revert H1 H2.
    destruct (BA.in_rng mb (mb + ms) x), (BA.covered (vm_noaccess (m_vmmaps mo)) x), (BA.covered (m_vm_lazy mo) x);
      cbn [negb andb orb]; intros H1 H2; first [reflexivity| discriminate H1| discriminate H2]. }
  assert (SPLIT : BA.sum_count P (vm_maps (m_vmmaps mo)) = BA.sum_count P (l1 ++ l2) + BA.iv_count P c).
  { rewrite EL, !BA.sum_count_app. cbn [BA.sum_count]. lia. }
  assert (E2 : forall Q, BA.sum_count Q (c :: l2) = BA.iv_count Q c + BA.sum_count Q l2) by reflexivity.
  assert (FL : BA.sum_count P' (maps_subtract (vm_maps (m_vmmaps mo)) mb (mb + ms)) <= BA.sum_count P (l1 ++ l2)).
  { rewrite Sm, EL, !BA.sum_count_app, E2.
    pose proof (BA.sum_count_mono _ P l1 LE). pose proof (BA.sum_count_mono _ P l2 LE). lia. }
  lia.
Qed.
