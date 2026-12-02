From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 MmXfer NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require MainExport.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokKernA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokInvXA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require Import MokStepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require NodesMm04.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require StepB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma mmap_len_aligned : forall len, 0 <= len -> len mod 4096 = 0 -> mmap_len len = len.
Proof.
  intros len H1 H2. unfold mmap_len, page_round_up_Z, page_size.
  pose proof (Z.div_mod len 4096 ltac:(lia)). pose proof (Z.div_mod (len + 4096 - 1) 4096 ltac:(lia)).
  pose proof (Z.mod_pos_bound (len + 4096 - 1) 4096 ltac:(lia)). lia.
Qed.

Lemma nstepA_nstep_mmap : forall a len prot flags mo rsp mo' evs,
  mmap_noreserve_b (Z_to_bv 64 flags) = false ->
  nstepA (NMmap a len prot flags) mo rsp mo' evs -> nstep (NMmap a len prot flags) mo rsp mo' evs.
Proof.
  intros a len prot flags mo rsp mo' evs Hn H. unfold nstepA in H. unfold nstep. destruct H as (E & H).
  split; [exact E| exact H].
Qed.

Lemma adec_mmap_rw_ret : forall atop len rsp z, adec_mmap atop len PROT_RW rsp = Some z -> bv_unsigned (eff_ret rsp) = z.
Proof.
  intros atop len rsp z H. unfold adec_mmap in H. change (PROT_RW =? 0) with false in H. cbv iota in H.
  unfold dec_mmap in H. destruct rsp as [r ws zs us cs ci].
  destruct ws; [|discriminate]. destruct zs as [|[a n] zs].
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct (errno_of r); discriminate.
  - destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate].
    match type of H with (match (if ?c then _ else _) with _ => _ end) = _ => destruct c; [|discriminate] end.
    cbn [eff_ret]. injection H as <-. reflexivity.
Qed.

Lemma f_fixed_shape : mmap_fixed_rw_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 F_FIXED) (Z_to_bv 64 0) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma f_fixed_nr : mmap_noreserve_b (Z_to_bv 64 F_FIXED) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma repl_commit : forall a n flags mo,
  0 <= a -> 0 <= n -> a + n < 2^64 -> mmap_noreserve_b (Z_to_bv 64 flags) = false ->
  with_mmap_replacement (Z_to_bv 64 flags) (Z_to_bv 64 a) (Z_to_bv 64 n)
    (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) (Z_to_bv 64 a) (Z_to_bv 64 n)) mo) = commit_post a n mo.
Proof.
  intros a n flags mo Ha Hn Hhi Hnr. unfold commit_post, with_mmap_replacement, with_mmap_backing.
  rewrite Hnr. rewrite !unsigned_lit by lia. reflexivity.
Qed.

Lemma fixed_rw_post_commit : forall a len flags mo,
  0 <= a -> 0 < len -> len mod 4096 = 0 -> a + len < 2^64 -> mmap_noreserve_b (Z_to_bv 64 flags) = false ->
  fixed_rw_post a len flags mo = commit_post a len mo.
Proof.
  intros a len flags mo Ha Hl Hal Hhi Hnr. unfold fixed_rw_post, commit_post, with_mmap_replacement, with_mmap_backing.
  rewrite Hnr, (mmap_len_aligned len) by lia. rewrite !unsigned_lit by lia. reflexivity.
Qed.

Lemma region_free_sub : forall l lo n lo' n',
  0 <= lo -> 0 <= n -> lo + n < 2^64 -> lo <= lo' -> 0 <= n' -> lo' + n' <= lo + n ->
  region_free l (Z_to_bv 64 lo) (Z_to_bv 64 n) = true -> region_free l (Z_to_bv 64 lo') (Z_to_bv 64 n') = true.
Proof.
  intros l lo n lo' n' H1 H2 H3 H4 H5 H6 H.
  assert (G : forall b s, In (b, s) l ->
                lo' + n' <= bv_unsigned b \/ bv_unsigned b + bv_unsigned s <= lo').
  { intros b s Hin. pose proof (region_free_In l _ _ b s H Hin) as D. rewrite !unsigned_lit in D by lia. lia. }
  clear H. induction l as [|[b s] r IH]; [reflexivity|]. cbn [region_free]. apply andb_true_iff. split.
  - apply negb_true_iff. unfold iv_overlap. rewrite !unsigned_lit by lia.
    destruct (G b s (or_introl eq_refl)) as [D|D]; apply andb_false_iff; [right| left]; apply Z.ltb_ge; lia.
  - apply IH. intros b' s' Hin. apply G. right. exact Hin.
Qed.

Lemma map_contains_sub : forall l b s lo n,
  In (Z_to_bv 64 b, Z_to_bv 64 s) l -> 0 <= b -> 0 <= s -> b + s < 2^64 -> b <= lo -> 0 <= n -> lo + n <= b + s ->
  map_contains l (Z_to_bv 64 lo) (Z_to_bv 64 n) = true.
Proof.
  intros l b s lo n Hin H1 H2 H3 H4 H5 H6. unfold map_contains. apply existsb_exists. exists (Z_to_bv 64 b, Z_to_bv 64 s).
  split; [exact Hin|]. cbn [fst snd]. rewrite !unsigned_lit by lia. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Lemma shad_range : forall a len, 0 <= a -> 0 <= len -> a + len < 2^64 ->
  0 <= shad a /\ shad a + shlen len <= 2^64.
Proof.
  intros a len H1 H2 H3. unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  pose proof (Z.div_pos a 8 ltac:(lia) ltac:(lia)). pose proof (Z.div_pos len 8 ltac:(lia) ltac:(lia)).
  pose proof (Z.div_mod a 8 ltac:(lia)). pose proof (Z.mod_pos_bound a 8 ltac:(lia)).
  pose proof (Z.div_mod len 8 ltac:(lia)). pose proof (Z.mod_pos_bound len 8 ltac:(lia)). lia.
Qed.

Definition fpnw (lz : list (word * word)) (A : alw) : footprint :=
  fun b j => fp_ok lz A b j /\ 0 <= b /\ b + Z.of_nat j <= 2 ^ 64.

Lemma footprint_ok_fpnw : forall lz A, footprint_ok lz A (fpnw lz A).
Proof. intros lz A b j k [H _] Hk Hb. exact (H k Hk Hb). Qed.

Lemma fpnw_bw : forall lz A, D17b.DUAU.Tr2.AsanW.AProto.fp_bw (fpnw lz A).
Proof.
  intros lz A b j Hb Hj Hall. split; [| split; [exact Hb| exact Hj]].
  apply D17b.DUAU.Tr2.AsanW.AProto.fp_ok_bw; [exact Hb| exact Hj|]. intros k Hk. exact (proj1 (Hall k Hk)).
Qed.

Lemma rng_fpnw : forall lz A lo len, 0 <= lo -> lo + len <= 2 ^ 64 ->
  (forall z, lo <= z < lo + len -> page_ok lz A (page_base_of z)) -> rng (fpnw lz A) lo len.
Proof.
  intros lz A lo len H1 H2 H3. destruct (rng_fp_ok lz A lo len H1 H2 H3) as (R1 & R2 & R3).
  split; [exact R1|]. split; [exact R2|]. intros b j Hb Hj. split; [apply R3; lia| split; lia].
Qed.

Lemma fpnw_le : forall lz lz' (A A' : alw) (R : footprint), footprint_ok lz A R ->
  (forall b j, R b j -> 0 <= b /\ b + Z.of_nat j <= 2 ^ 64) ->
  (forall p, page_in_ranges p lz' = true -> page_in_ranges p lz = true) -> alw_le A A' -> fp_le R (fpnw lz' A').
Proof.
  intros lz lz' A A' R HF HN Hlz HA b j Hb. split; [| exact (HN b j Hb)].
  exact (fp_ok_mono lz lz' A A' Hlz HA b j (fp_ok_largest _ _ _ HF b j Hb)).
Qed.

Lemma msb_le_add3 : forall a a' m b b' : Z, a <= a' -> b <= b' -> a + m + b <= a' + m + b'.
Proof. intros a a' m b b' H1 H2. lia. Qed.

Section CommitStep.
Variables (NMAX : nat) (ATOP B6 L6 B8 NL0 NA0 N0 Y0 k : Z).
Variable Phi : node -> Model -> Prop.    
Local Notation TSQ := (tsafeQ node nstepA Phi D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX)).

Definition INVX (st : astate) (xs : list (Z * Z)) (mo : Model) (RNG : footprint) (A : alw) : Prop :=
  mok_kinvx B6 L6 B8 NL0 st xs mo /\ mok_kext B6 L6 B8 N0 Y0 st xs mo /\ mok_finvy NA0 k st xs mo RNG A.

Definition room_at (st : astate) (xs : list (Z * Z)) (mo : Model) : Prop :=
  NL0 + carved_total st + 8 * a_nres st + sec_totalx st xs + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps mo)
  /\ NA0 + shadow_pages_boundy st xs + 2 * k <= Z.of_nat NMAX.

Theorem step_commit : forall st st' xs mo RNG A a len,
  (nsafeA NMAX (NMmap a len PROT_RW F_FIXED) mo -> StepB.NF (NMmap a len PROT_RW F_FIXED) mo -> D17b.ASU.MokA.MokA.roomA NMAX (NMmap a len PROT_RW F_FIXED) mo -> Phi (NMmap a len PROT_RW F_FIXED) mo) ->
  INVX st xs mo RNG A ->
  0 < a -> a mod 4096 = 0 -> 0 < len -> len mod 4096 = 0 ->
  (B6 <= a /\ a + len <= B6 + L6) \/ (B8 <= a /\ a + len <= B8 + K_PTRARR_RESERVE) ->
  a_space_beg st' = a_space_beg st -> a_ptr_array st' = a_ptr_array st -> secs st' xs = secs st xs ->
  (forall z, B6 <= z < B6 + L6 -> (carved st' z <-> carved st z \/ a <= z < a + len)) ->
  (forall z, B8 <= z < B8 + K_PTRARR_RESERVE -> (ptr_committed st' z <-> ptr_committed st z \/ a <= z < a + len)) ->
  (forall z, carved st' z \/ ptr_committed st' z -> carved st z \/ ptr_committed st z \/ a <= z < a + len) ->
  carved_total st' + 8 * a_nres st' = carved_total st + 8 * a_nres st + len ->
  a_nres st' mod K_CHUNKS_BLOCK = 0 -> a_nres st <= a_nres st' ->
  Z.of_nat (length (range_pages (shad a) (shlen len)))
    + ((carved_total st + 8 * a_nres st) / 8 / page_size + a_nres st / K_CHUNKS_BLOCK)
    <= (carved_total st' + 8 * a_nres st') / 8 / page_size + a_nres st' / K_CHUNKS_BLOCK ->
  room_at st' xs mo ->
  TSQ RNG A (enode (NMmap a len PROT_RW F_FIXED) (adec_mmap ATOP len PROT_RW)) mo
    (eQ (fun z RNG' A' mo' => z = a /\ INVX st' xs mo' RNG' A' /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) /\ vm_only mo mo')).
Proof.
  intros st st' xs mo RNG A a len HPhi (K & X & F) Ha0 Hal Hl0 Hll Hrange Esb Epa Esecs Hcar Hptr Hacc Htot Hnres Hnr' Hcnt [R1 R2].
  pose proof (mx_wf _ _ _ _ _ _ _ _ X) as [Hwf Hmat]. pose proof Hwf as (Wm & Wn & Wl & Wsp).
  pose proof (mx_seps _ _ _ _ _ _ _ _ X) as Hseps.
  destruct (mx_resv _ _ _ _ _ _ _ _ X) as (H6 & H8 & RF6 & RF8 & T6 & T8 & TOPB).
  destruct (mk_space_in _ _ _ _ _ _ _ K) as [S1 S2]. destruct (mk_ptr_map _ _ _ _ _ _ _ K) as [P1 P2].
  pose proof (mk_space_map _ _ _ _ _ _ _ K) as M6.
  pose proof (alloc_top_room (m_vmmaps mo)) as TR. unfold two_pow_64, stack_max_size in TR.
  assert (Htop : a + len <= alloc_top (m_vmmaps mo))
    by (clear - Hrange H6 H8 T6 T8 TOPB TR Ha0 Hl0; unfold K_PTRARR_RESERVE in *; lia).
  assert (Hwrap : a + len < 2^64) by (clear - Htop TR Ha0 Hl0; lia).
  clear TR.
  assert (ML : mmap_len len = len) by (apply mmap_len_aligned; lia).
  assert (NZ : page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) = len)
    by (rewrite unsigned_lit by (clear - Hl0 Hwrap Ha0; lia); exact ML).
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; clear - Ha0 Hwrap Hl0; lia).
  pose proof (mk_nonlazy _ _ _ _ _ _ _ K) as NL.
  assert (Esx : sec_totalx st' xs = sec_totalx st xs) by (unfold sec_totalx; rewrite Esecs; reflexivity).
  pose proof (Nat2Z.is_nonneg (length (range_pages (shad a) (shlen len)))) as Lps.
  assert (PSZ : 0 <= Z.of_nat NMAX * page_size) by (clear - NMAX; unfold page_size; lia).
  assert (Hreg : region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 len) = true
                 /\ map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 len) = true).
  { destruct Hrange as [[Q1 Q2]|[Q1 Q2]].
    - split; [eapply region_free_sub; [| | | | | | exact RF6]; clear - H6 T6 TOPB Q1 Q2 Hl0; lia|].
      eapply map_contains_sub; [exact M6|..]; clear - H6 T6 TOPB Q1 Q2 Hl0; lia.
    - split; [eapply region_free_sub; [| | | | | | exact RF8]; clear - H8 T8 TOPB Q1 Q2 Hl0; unfold K_PTRARR_RESERVE in *; lia|].
      eapply map_contains_sub; [exact P1|..]; clear - H8 T8 TOPB Q1 Q2 Hl0; unfold K_PTRARR_RESERVE in *; lia. }
  assert (Hnl : nonlazy_bytes (commit_post a len mo) <= nonlazy_bytes mo + len)
    by (apply commit_nonlazy; [lia| lia| lia| exact Hwf| exact Hmat| exact Hseps]).
  assert (Hbud0 : mmap_fixed_rw_budget_ok (Z_to_bv 64 F_FIXED) mo (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len)) = true).
  { apply BackingAlgebra.mmap_fixed_rw_budget_ok_commit_intro; [exact f_fixed_nr| exact Hwf|].
    rewrite (vm_backing_used_canon mo Hmat), Ua, ML, unsigned_lit by (clear - Hl0 Ha0 Hwrap; lia).
    pose proof (mk_overlap_sum_seps (vm_maps (m_vmmaps mo)) a (a + len) Hseps ltac:(clear - Hl0; lia)) as OVS.
      clear - OVS NL R1 Htot Esx Hl0 PSZ; lia. }
  apply tsafeQ_enode.
  -  
    assert (SPB : shadow_pages_boundy st xs <= shadow_pages_boundy st' xs).
    { unfold shadow_pages_boundy, shadow_pages_boundx. rewrite Esx, Esecs.
      assert (D1 : (carved_total st + 8 * a_nres st + sec_totalx st xs) / 8 / page_size
                   <= (carved_total st' + 8 * a_nres st' + sec_totalx st xs) / 8 / page_size)
        by (apply Z.div_le_mono; [unfold page_size; clear - Hl0; lia|]; apply Z.div_le_mono; clear - Htot Hl0; lia).
      assert (D2 : a_nres st / K_CHUNKS_BLOCK <= a_nres st' / K_CHUNKS_BLOCK)
        by (apply Z.div_le_mono; [unfold K_CHUNKS_BLOCK; lia| lia]).
      apply msb_le_add3; assumption. }
    apply (acct_of_inv NMAX B6 L6 B8 NL0 NA0 N0 Y0 k st xs mo RNG A K X F); [clear - R1 Htot Esx Hl0; lia| clear - R2 SPB; lia].
  -  
    apply HPhi; [split| | cbn [D17b.ASU.MokA.MokA.roomA]; right; rewrite NZ; clear - NL R1 Htot Esx Hl0 PSZ; lia].
    3:{ cbn [StepB.NF]. intros rsp0 mo0 evs0 Hst0.
        destruct (nstep_mmap_fixed_rw_ok a len PROT_RW F_FIXED ltac:(clear - Ha0 Hl0 Hwrap; lia) ltac:(clear - Ha0 Hl0 Hwrap; lia)
                    Hal ltac:(rewrite ML; clear - Ha0 Hl0 Hwrap; lia)
                    mo rsp0 mo0 evs0 f_fixed_shape ltac:(rewrite ML; destruct Hreg as [E1 E2]; rewrite E1, E2; reflexivity)
                    Hbud0 Hst0) as (Hret0 & _ & _).
        rewrite Hret0. apply (NodesMm04.errno_of_below_top _ (m_vmmaps mo) len); [lia| rewrite Ua; lia]. }
    + change PROT_RW with (PROT_READ + PROT_WRITE).
      apply nsafeA0_mmap_fixed_rw.
      * exact f_fixed_shape.
      * rewrite w_is0_lit by (clear - Hl0 Ha0 Hwrap; lia). apply Z.eqb_neq. lia.
      * exact Ha0.
      * unfold page_size. exact Hal.
      * rewrite NZ. exact Htop.
      * left. rewrite NZ. destruct Hreg as [E1 E2]. split; [exact E1| exact E2].
    + cbn [nslack]. rewrite NZ. split; [| split].
      * right. left. clear - NL R1 Htot Esx Hl0 PSZ; lia.
      * left. unfold mmap_fixed_repl. rewrite repl_commit by (first [exact f_fixed_nr | lia]).
        clear - Hnl NL R1 Htot Esx Hl0 PSZ; lia.
      * left. unfold mmap_fixed_span_repl.
        pose proof (mk_nonlazy_span_le mo F_FIXED a len Hwf Hmat f_fixed_nr ltac:(lia) ltac:(lia) ltac:(lia)) as SPN.
        clear - SPN NL R1 Htot Esx Hl0 PSZ; lia.
  -  
    intros rsp mo' evs Hst. apply nstepA_nstep_mmap in Hst; [| exact f_fixed_nr].
    pose proof Hst as VMO. apply nstep_mm_vm_only in VMO; [destruct VMO as [VMO _]| first [exact I | exact f_fixed_nr]].
    assert (Hbud : mmap_fixed_rw_budget_ok (Z_to_bv 64 F_FIXED) mo (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len)) = true).
    { apply BackingAlgebra.mmap_fixed_rw_budget_ok_commit_intro; [exact f_fixed_nr| exact Hwf|].
      rewrite (vm_backing_used_canon mo Hmat), Ua, ML, unsigned_lit by (clear - Hl0 Ha0 Hwrap; lia).
      pose proof (mk_overlap_sum_seps (vm_maps (m_vmmaps mo)) a (a + len) Hseps ltac:(clear - Hl0; lia)) as OVS.
      clear - OVS NL R1 Htot Esx Hl0 PSZ; lia. }
    destruct (nstep_mmap_fixed_rw_ok a len PROT_RW F_FIXED ltac:(clear - Ha0 Hl0 Hwrap; lia) ltac:(clear - Ha0 Hl0 Hwrap; lia)
                Hal ltac:(rewrite ML; clear - Ha0 Hl0 Hwrap; lia)
                mo rsp mo' evs f_fixed_shape ltac:(rewrite ML; destruct Hreg as [E1 E2]; rewrite E1, E2; reflexivity)
                Hbud Hst) as (Hret & -> & ->).
    rewrite fixed_rw_post_commit in VMO |- * by (first [exact f_fixed_nr | lia]).
    set (mo1 := commit_post a len mo) in *.
    set (A' := aunion A (range_pages (shad a) (shlen len))).
    assert (LZS : forall p, page_in_ranges p (m_vm_lazy mo1) = true -> page_in_ranges p (m_vm_lazy mo) = true)
      by (apply commit_lazy_sub; first [exact Hwf | lia]).
    assert (RNL : forall z, a <= z < a + len -> page_in_ranges (page_base_of z) (m_vm_lazy mo1) = false)
      by (apply commit_range_nolazy; first [exact Hwf | lia]).
    assert (CIN : forall y, MainExport.in_ivs y (vm_noaccess (m_vmmaps mo1))
                  <-> MainExport.in_ivs y (vm_noaccess (m_vmmaps mo)) /\ ~ (a <= y < a + len))
      by (intros y; apply commit_in_noaccess; first [exact Hwf | lia]).
    destruct (shad_range a len ltac:(lia) ltac:(lia) Hwrap) as [SH1 SH2].
    destruct F as [FP (L & ND & HL & Hlen) NW].
    destruct (nodup_extend L (range_pages (shad a) (shlen len)) ND) as (L' & ND' & Hlen' & HL').
    assert (ESP : forall p, sec_page st' xs p <-> sec_page st xs p) by (intros p; unfold sec_page; rewrite Esecs; reflexivity).
    assert (K' : mok_kinvx B6 L6 B8 NL0 st' xs mo1).
    { constructor.
      - exact M6.
      - rewrite Esb. split; assumption.
      - rewrite Epa. split; assumption.
      - intros y Hy. rewrite (Hcar y Hy), (mk_carved _ _ _ _ _ _ _ K y Hy), (CIN y). split.
        + intros [N|R] [Hin Hnr]; [exact (N Hin)| exact (Hnr R)].
        + intros N. destruct (Z_le_dec a y), (Z_lt_dec y (a + len)); [right; lia| | |];
            (left; intros Hin; apply N; split; [exact Hin| lia]).
      - intros y Hy. rewrite (Hptr y Hy), (mk_ptr _ _ _ _ _ _ _ K y Hy), (CIN y). split.
        + intros [N|R] [Hin Hnr]; [exact (N Hin)| exact (Hnr R)].
        + intros N. destruct (Z_le_dec a y), (Z_lt_dec y (a + len)); [right; lia| | |];
            (left; intros Hin; apply N; split; [exact Hin| lia]).
      - intros y Hy. destruct (Hacc y Hy) as [H|[H|H]].
        + destruct (page_in_ranges (page_base (Z_to_bv 64 y)) (m_vm_lazy mo1)) eqn:E; [|reflexivity].
          apply LZS in E. rewrite (mk_nolazy _ _ _ _ _ _ _ K y (or_introl H)) in E. discriminate.
        + destruct (page_in_ranges (page_base (Z_to_bv 64 y)) (m_vm_lazy mo1)) eqn:E; [|reflexivity].
          apply LZS in E. rewrite (mk_nolazy _ _ _ _ _ _ _ K y (or_intror H)) in E. discriminate.
        + unfold page_base. rewrite unsigned_lit by (clear - H Ha0 Hl0 Hwrap; lia). exact (RNL y H).
      - intros mb e Hin. rewrite Esecs in Hin. destruct (mk_sec _ _ _ _ _ _ _ K mb e Hin) as [Hm Hz'].
        split; [exact Hm|]. intros y Hy. destruct (Hz' y Hy) as [N Lz]. split.
        + intros Hin'. apply (CIN y) in Hin' as [Hin' _]. exact (N Hin').
        + destruct (page_in_ranges (page_base (Z_to_bv 64 y)) (m_vm_lazy mo1)) eqn:E; [|reflexivity].
          apply LZS in E. rewrite Lz in E. discriminate.
      - rewrite Esx. clear - Hnl NL Htot; lia. }
    assert (X' : mok_kext B6 L6 B8 N0 Y0 st' xs mo1).
    { constructor.
      - rewrite Esb. exact (mx_align _ _ _ _ _ _ _ _ X).
      - exact Hseps.
      - exact (mx_resv _ _ _ _ _ _ _ _ X).
      - destruct (mx_shadow _ _ _ _ _ _ _ _ X) as [SHM GAPM]. split; [| exact GAPM].
        intros ib Hib. destruct (SHM ib Hib) as (M & R & N). split; [exact M|]. split; [exact R|].
        change (vm_noaccess (m_vmmaps mo1)) with (vm_noaccess (m_vmmaps (commit_post a len mo))).
        rewrite commit_noaccess by lia. apply mk_region_free_subtract; [exact Wn| lia| exact N].
      - intros mb e Hin. rewrite Esecs in Hin. exact (mx_place _ _ _ _ _ _ _ _ X mb e Hin).
      - rewrite Esx, Esecs. exact (mx_count _ _ _ _ _ _ _ _ X).
      - split; [apply commit_wf; first [exact Hwf | lia]| apply commit_mat; exact Hmat].
      - exact Hnres.
      - apply commit_owned; first [exact Hwf | exact (mx_owned _ _ _ _ _ _ _ _ X) | lia].
      - intros p Hp. exact (mx_lazy_owned _ _ _ _ _ _ _ _ X p (LZS p Hp)).
      - rewrite Esecs. exact (mx_secs_sep _ _ _ _ _ _ _ _ X).
      - intros q Hq. change (m_vm_lazy mo1) with (maps_subtract (m_vm_lazy mo) a (a + len)) in Hq.
        apply (mk_subtract_aligned (m_vm_lazy mo) a (a + len)); [exact Hal| | lia| exact Wl| exact (mx_lazy_al _ _ _ _ _ _ _ _ X)| exact Hq].
        pose proof (Z.div_mod a 4096 ltac:(lia)). pose proof (Z.div_mod len 4096 ltac:(lia)).
        replace (a + len) with ((a / 4096 + len / 4096) * 4096) by (clear - Hal Hll; lia). apply Z_mod_mult. }
    assert (F' : mok_finvy NA0 k st' xs mo1 (fpnw (m_vm_lazy mo1) A') A').
    { constructor; [apply footprint_ok_fpnw| | intros b0 j0 [_ H0]; exact H0]. exists L'. split; [exact ND'|]. split.
      - intros p [Hp|Hp].
        + destruct (HL p Hp) as [H|H]; [left; apply HL'; left; exact H| right; apply ESP; exact H].
        + left. apply HL'. right. exact Hp.
      - rewrite Esecs. clear - Hlen Hlen' Hcnt.
        set (X1 := (carved_total st + 8 * a_nres st) / 8 / page_size) in *.
        set (X2 := a_nres st / K_CHUNKS_BLOCK) in *.
        set (Y1 := (carved_total st' + 8 * a_nres st') / 8 / page_size) in *.
        set (Y2 := a_nres st' / K_CHUNKS_BLOCK) in *.
        clearbody X1 X2 Y1 Y2. lia. }
    exists (fpnw (m_vm_lazy mo1) A'), A'. split; [| split; [| split]].
    +  
      unfold D17b.ASU.MokA.MokA.fstepS2, D17b.DUAU.Tr2.AsanW.AProto.fstepS, fstepA. rewrite Hret, Ua, NZ. split; [split|split].
      * exact (fpnw_le _ _ A A' _ FP NW LZS (aunion_le A _)).
      * intros _ _. apply rng_fpnw; [lia| lia|]. intros z Hz. left. exact (RNL z Hz).
      * intros _ _ _. apply rng_fpnw; [exact SH1| exact SH2|]. intros z Hz. right. apply aunion_in.
        apply range_pages_spec; lia.
      * apply fpnw_bw.
    +  
      cbn [D17b.ASU.MokA.MokA.alw_stepA]. apply aunion_le.
    +  
      apply (acct_of_inv NMAX B6 L6 B8 NL0 NA0 N0 Y0 k st' xs mo1 _ _ K' X' F'); [| exact R2].
      change (vm_limit (m_vmmaps mo1)) with (vm_limit (m_vmmaps mo)). exact R1.
    +  
      intros z Hz. split; [apply adec_mmap_rw_ret in Hz; rewrite Hret, Ua in Hz; symmetry; exact Hz|].
      split; [split; [exact K'| split; [exact X'| exact F']]| split; [reflexivity| exact VMO]].
Qed.
End CommitStep.
