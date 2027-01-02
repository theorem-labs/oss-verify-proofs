(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_both.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Frame ITree Nodes RzCPS ImageA Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB GzZrdB GzCalleesB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section CCallees.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** Two different live chunks are apart. *)
Lemma live_pairs_apart : forall (Σ : rts RT) m x y, ART RT Σ m -> In x (rt_live RT Σ) -> In y (rt_live RT Σ) ->
  x <> y -> fst x + snd x <= fst y \/ fst y + snd y <= fst x.
Proof.
  intros Σ m [px nx] [py ny] HA Hx Hy Ne. cbn [fst snd]. destruct (in_split _ _ Hx) as (l1 & l2 & E).
  rewrite E in Hy. apply in_app_or in Hy as [H|[H|H]].
  - exact (af_live_disj RT AF Σ m px nx py ny l1 l2 HA E (in_or_app _ _ _ (or_introl H))).
  - exfalso. apply Ne. exact H.
  - exact (af_live_disj RT AF Σ m px nx py ny l1 l2 HA E (in_or_app _ _ _ (or_intror H))).
Qed.

(** An owned block other than [q] is apart from [q]. *)
Lemma owned_other_apart : forall (Σ : rts RT) m c s m0 O1 O2 q n sp tp lo q' n',
  ART RT Σ m -> env_A gaddr genvA clA_live clA_frames RT Σ c s m0 (O1 ++ (q, n) :: O2) sp tp lo ->
  In (q', n') (O1 ++ O2) -> gaddr q + n <= gaddr q' \/ gaddr q' + n' <= gaddr q.
Proof.
  intros Σ m c s m0 O1 O2 q n sp tp lo q' n' HA (Henv & _ & HLV & _) Hin.
  assert (HqO : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  assert (Hq'O : In (q', n') (O1 ++ (q, n) :: O2))
    by (apply in_app_or in Hin as [H|H]; apply in_or_app; [left | right; right]; exact H).
  rewrite Forall_forall in HLV. pose proof (HLV _ HqO) as L1. pose proof (HLV _ Hq'O) as L2. cbn [fst snd] in L1, L2.
  assert (Ne : (gaddr q, n) <> (gaddr q', n')).
  { intros Eq. pose proof (gA_owned_nodup _ _ _ _ _ _ _ Henv) as HD. rewrite map_app in HD. cbn [map] in HD.
    apply (NoDup_remove_2 _ _ _ HD). rewrite <- map_app. apply in_map_iff. exists (q', n'). split; [| exact Hin].
    cbn [fst snd]. symmetry. exact Eq. }
  exact (live_pairs_apart Σ m _ _ HA L1 L2 Ne).
Qed.

(* ------------------------------------------------------------------------- *)
(* memset                                                                    *)
(* ------------------------------------------------------------------------- *)

Section Memset.
Hypothesis MS : memset_icontract RT e_asan_memset.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Context {DS IS : Type}.
Variable gops : gz_ops (@M GSt) gptr DS IS.
Variables (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpcs : cpc_of CMemset = e_asan_memset.

Lemma gA_memset_cspecA :
  memset_cspecA gaddr genvA gframeA clA_live clA_frames RT nstep cpc_of cstack_of.
Proof.
  unfold memset_cspecA.
  intros O1 O2 q n k c bs Hk Hc Hbs ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m cl s lo Σ PMc cf HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL HCEIL FRB CRB LVB HA.
  rewrite Hcpcs in HA.
  destruct HP as (E0 & E1 & E2 & Q0 & QH & (UB & UW)).
  pose proof HE as (Henv & HTP & HLV & HCL & HCF & HBD).
  pose proof (gA_mem_inv _ _ _ _ _ _ _ Henv) as MI.
  pose proof Henv as (ST & LOSP & LOI & SPU & _ & _ & OW & _).
  assert (HqO : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  assert (HL0 : In (gaddr q, n) (rt_live RT Σ)) by (rewrite Forall_forall in HLV; exact (HLV _ HqO)).
  assert (Hiv : In (gaddr q, gaddr q + n) (fp_of gaddr (O1 ++ (q, n) :: O2)))
    by (unfold fp_of; apply in_map_iff; exists (q, n); split; [reflexivity | exact HqO]).
  assert (OQ : owned_ok lo (gaddr q, gaddr q + n)) by (rewrite Forall_forall in OW; exact (OW _ Hiv)).
  destruct OQ as (_ & _ & OQ3 & _ & _ & _ & OQ7). cbn [fst snd] in OQ3, OQ7.
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  set (cb := Z_to_bv 8 c).
  assert (Ecb : bv_unsigned cb = c)
    by (unfold cb; rewrite Z_to_bv_unsigned; apply bv_wrap_small; unfold bv_modulus; cbn; lia).
  assert (HA1 : a1 = Z_to_bv 64 (bv_unsigned cb)) by (rewrite Ecb; exact E1).
  assert (CD : checked_dst RT Σ m sp (gaddr q) k).
  { split; [intros Hk0; inversion HBS as [|? ? HB _]; exact (HB Hk0)|].
    split; [| rewrite <- Hbs; exact UW].
    intros i Hi. right; right; left. exists (gaddr q), n. split; [exact HL0 | lia]. }
  eapply implMA_ret_cps with (P' := icpt_post RT Σ (pin PMc (cfg_model cf)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                                     s10 s11 (Z_to_bv 64 (gaddr q)) fc lo (gaddr q) k m
                                     (fun m' => bytes_at bsegs m' (gaddr q) (repeat cb (Z.to_nat k)))).
  - eapply cps_conseq.
    + exact (MS Σ (pin PMc (cfg_model cf)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m (gaddr q) k cb lo (pin_fdfs_only PMc _ FDO) (pin_mat_stable PMc _ MST)
               E0 HA1 E2 ltac:(unfold USTACK_TOP in SPU; lia) ltac:(lia) CD ART0 MI CALL).
    + intros c0 E. subst c0. exact HAp.
    + intros c' H. exact H.
  - intros c' HP'. unfold icpt_post in HP'.
    split; [exact (proj2 (asta_unpin RT Σ PMc (cfg_model cf) _ c' HP'))|].
    exists Σ. split.
    + eapply asta_true. eapply asta_mono; [exact HP'|].
      intros ms (m' & HR & (ART' & MI' & WM & ST') & PRES & WB).
      destruct HR as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & ->).
      (* a client byte outside the owned blocks is outside the written range *)
      assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of gaddr (O1 ++ (q, n) :: O2)) (bv_unsigned a) -> m' a = m a).
      { intros a H1 _ Ho. apply PRES; [exact H1|]. intros Hr. apply (outside_not_in _ _ _ Ho Hiv). cbn [fst snd]. lia. }
      destruct (gA_law_A_keep RT Σ Σ cl s m _ sp tp lo s m m' _ sp HE ART0 (Z.le_refl _) HE ART0 KEEP WM MI' ST')
        as [Henv' Hfr'].
      split; [| split; [exact ART'| split; [exact MI'| exact ST']]].
      unfold gz_post. exists u0, u1, u2, (Z_to_bv 64 (gaddr q)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc, m'.
      split; [reflexivity|]. split; [exact FRM|].
      split; [split; [exact Henv'| exact (conj HTP (conj HLV (conj HCL (conj HCF HBD))))]|].
      split; [exact Hfr'|].
      split.
      * (* the rest of q and the other owned blocks are kept *)
        intros x Hx. split; [| apply WM].
        destruct (not_outside_in _ _ Hx) as (iv & Hin & Hr). destruct Hin as [<-|Hin].
        -- cbn [fst snd] in Hr. apply PRES; [| lia].
           right; right; left. exists (gaddr q), n. split; [exact HL0 | lia].
        -- unfold fp_of in Hin. apply in_map_iff in Hin as ([q' n'] & <- & Hq'). cbn [fst snd] in Hr.
           assert (Hq'O : In (q', n') (O1 ++ (q, n) :: O2))
             by (apply in_app_or in Hq' as [H|H]; apply in_or_app; [left | right; right]; exact H).
           rewrite Forall_forall in HLV. pose proof (HLV _ Hq'O) as L2. cbn [fst snd] in L2.
           destruct (owned_other_apart Σ m cl s m O1 O2 q n sp tp lo q' n' ART0 HE Hq') as [K|K];
             (apply PRES; [right; right; left; exists (gaddr q'), n'; split; [exact L2 | lia] | lia]).
      * (* the result: q back, k copies of c written, q still writable *)
        split; [reflexivity|]. split.
        -- unfold gz_bytes, zrep. rewrite map_repeat. exact WB.
        -- unfold gz_bytes, zrep. rewrite length_map, repeat_length, Z2Nat.id by lia.
           apply (wr_at_transport bsegs m m' (gaddr q) k); [rewrite <- Hbs; exact UW | exact WM].
    + split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia | exact (live_keep_refl _ _ _)].
Qed.

End Memset.

(* ------------------------------------------------------------------------- *)
(* memcpy                                                                    *)
(* ------------------------------------------------------------------------- *)

Section Memcpy.
Hypothesis MC : memcpy_icontract RT e_asan_memcpy.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variables (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpcc : cpc_of CMemcpy = e_asan_memcpy.

Lemma gA_memcpy_cspecA :
  memcpy_cspecA gaddr genvA gframeA clA_live clA_frames RT nstep cpc_of cstack_of.
Proof.
  unfold memcpy_cspecA.
  intros O1 O2 q n off S bs old Hoff Hn Hold ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
    s9 s10 s11 t3 t4 t5 t6 F fc m cl s lo Σ PMc cf HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL HCEIL FRB CRB LVB HA.
  rewrite Hcpcc in HA.
  destruct HP as (E0 & E1 & E2 & Q0 & QH & (UB & UW) & SB & DJ & LOCS & SBND).
  pose proof HE as (Henv & HTP & HLV & HCL & HCF & HBD).
  pose proof (gA_mem_inv _ _ _ _ _ _ _ Henv) as MI.
  pose proof Henv as (ST & LOSP & LOI & SPU & _ & _ & OW & CL & CF & _).
  assert (HqO : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  assert (HL0 : In (gaddr q, n) (rt_live RT Σ)) by (rewrite Forall_forall in HLV; exact (HLV _ HqO)).
  assert (Hiv : In (gaddr q, gaddr q + n) (fp_of gaddr (O1 ++ (q, n) :: O2)))
    by (unfold fp_of; apply in_map_iff; exists (q, n); split; [reflexivity | exact HqO]).
  assert (OQ : owned_ok lo (gaddr q, gaddr q + n)) by (rewrite Forall_forall in OW; exact (OW _ Hiv)).
  destruct OQ as (_ & _ & OQ3 & _ & _ & _ & OQ7). cbn [fst snd] in OQ3, OQ7.
  set (d := gaddr q + off) in *.
  set (bsb := gz_bytes bs).
  assert (Elen : Z.of_nat (length bsb) = zlen bs) by (unfold bsb, gz_bytes, zlen; rewrite length_map; reflexivity).
  pose proof (bytes_at_bound bsegs m S _ SB) as (S0 & _).
  assert (ZL0 : 0 <= zlen bs) by (unfold zlen; lia).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  assert (HA2 : a2 = Z_to_bv 64 (Z.of_nat (length bsb))) by (rewrite Elen; exact E2).
  (* the source: below lo (a live chunk, or a client frame: genvA's chunks and frames) or at or above sp *)
  assert (CS : checked_src RT Σ m sp lo S (Z.of_nat (length bsb))).
  { rewrite Elen. split; [intros H0; inversion HBS as [|? ? _ HB2]; inversion HB2 as [|? ? HB _]; exact (HB H0)|].
    destruct LOCS as [Hs|[(p & k & Hin & Hp & Hk)|(f & k & Hin & Hf & Hk)]]; [right; exact Hs| left| left].
    - apply in_app_or in Hin as [Hin|Hin].
      + rewrite Forall_forall in CL. destruct (CL _ Hin) as [C1 _]. unfold chunk_iv in C1. cbn [fst snd] in C1. lia.
      + apply in_map_iff in Hin as ([q' n'] & Eq & Hq'). injection Eq as <- <-. cbn [fst snd] in Hk.
        assert (Hiv' : In (gaddr q', gaddr q' + n') (fp_of gaddr (O1 ++ (q, n) :: O2))).
        { unfold fp_of. apply in_map_iff. exists (q', n'). split; [reflexivity|].
          apply in_app_or in Hq' as [H|H]; apply in_or_app; [left | right; right]; exact H. }
        rewrite Forall_forall in OW. destruct (OW _ Hiv') as (_ & _ & K3 & _). cbn [fst snd] in K3. lia.
    - rewrite Forall_forall in CF. destruct (CF _ Hin) as [F1 _]. unfold frame_iv in F1. cbn [fst snd] in F1. lia. }
  (* the destination: the owned block, live, writable *)
  assert (CD : checked_dst RT Σ m sp d (Z.of_nat (length bsb))).
  { rewrite Elen. split; [intros H0; inversion HBS as [|? ? HB _]; exact (HB H0)|].
    split; [| rewrite <- Hold; exact UW].
    intros i Hi. right; right; left. exists (gaddr q), n. split; [exact HL0 | unfold d; lia]. }
  eapply implMA_ret_cps with (P' := icpt_post RT Σ (pin PMc (cfg_model cf)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                                     s10 s11 (Z_to_bv 64 d) fc lo d (Z.of_nat (length bsb)) m
                                     (fun m' => bytes_at bsegs m' d bsb)).
  - eapply cps_conseq.
    + exact (MC Σ (pin PMc (cfg_model cf)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m d S bsb lo (pin_fdfs_only PMc _ FDO) (pin_mat_stable PMc _ MST)
               E0 E1 HA2 ltac:(unfold d, USTACK_TOP in *; lia) ltac:(lia) ltac:(rewrite Elen; lia)
               SB CS CD ltac:(rewrite Elen; unfold d; lia) ART0 MI CALL).
    + intros c0 E. subst c0. exact HAp.
    + intros c' H. exact H.
  - intros c' HP'. unfold icpt_post in HP'.
    split; [exact (proj2 (asta_unpin RT Σ PMc (cfg_model cf) _ c' HP'))|].
    exists Σ. split.
    + eapply asta_true. eapply asta_mono; [exact HP'|].
      intros ms (m' & HR & (ART' & MI' & WM & ST') & PRES & WB).
      destruct HR as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & ->).
      rewrite Elen in PRES.
      assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of gaddr (O1 ++ (q, n) :: O2)) (bv_unsigned a) -> m' a = m a).
      { intros a H1 _ Ho. apply PRES; [exact H1|]. intros Hr. apply (outside_not_in _ _ _ Ho Hiv). cbn [fst snd].
        unfold d in Hr. lia. }
      destruct (gA_law_A_keep RT Σ Σ cl s m _ sp tp lo s m m' _ sp HE ART0 (Z.le_refl _) HE ART0 KEEP WM MI' ST')
        as [Henv' Hfr'].
      split; [| split; [exact ART'| split; [exact MI'| exact ST']]].
      unfold gz_post. exists u0, u1, u2, (Z_to_bv 64 d), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc, m'.
      split; [reflexivity|]. split; [exact FRM|].
      split; [split; [exact Henv'| exact (conj HTP (conj HLV (conj HCL (conj HCF HBD))))]|].
      split; [exact Hfr'|].
      split.
      * (* q outside the written range and the other owned blocks are kept *)
        intros x Hx. split; [| apply WM].
        destruct (not_outside_in _ _ Hx) as (iv & Hin & Hr).
        destruct Hin as [<-|[<-|Hin]].
        -- cbn [fst snd] in Hr. apply PRES; [| unfold d; lia].
           right; right; left. exists (gaddr q), n. split; [exact HL0 | unfold d in Hr; lia].
        -- cbn [fst snd] in Hr. apply PRES; [| unfold d in *; lia].
           right; right; left. exists (gaddr q), n. split; [exact HL0 | unfold d in Hr; lia].
        -- unfold fp_of in Hin. apply in_map_iff in Hin as ([q' n'] & <- & Hq'). cbn [fst snd] in Hr.
           assert (Hq'O : In (q', n') (O1 ++ (q, n) :: O2))
             by (apply in_app_or in Hq' as [H|H]; apply in_or_app; [left | right; right]; exact H).
           rewrite Forall_forall in HLV. pose proof (HLV _ Hq'O) as L2. cbn [fst snd] in L2.
           destruct (owned_other_apart Σ m cl s m O1 O2 q n sp tp lo q' n' ART0 HE Hq') as [K|K];
             (apply PRES; [right; right; left; exists (gaddr q'), n'; split; [exact L2 | lia] | unfold d; lia]).
      * (* the result: the bytes written, the range still writable *)
        split; [reflexivity|]. split; [exact WB|].
        rewrite Elen. apply (wr_at_transport bsegs m m' d (zlen bs)); [rewrite <- Hold; exact UW | exact WM].
    + split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia | exact (live_keep_refl _ _ _)].
Qed.

End Memcpy.

(* ------------------------------------------------------------------------- *)
(* strlen                                                                    *)
(* ------------------------------------------------------------------------- *)

(** The ASan image's read-only bytes lie in its first two segments, well below SEGTOP_A. *)
Lemma ro_addr_range_gA : forall a, 0 <= a < 2 ^ 64 -> ro_addr bsegs (wa a) = true -> 0x10000 <= a /\ a + 8 <= SEGTOP_A.
Proof.
  intros a Ha H. unfold ro_addr in H. rewrite wa_unsigned in H by lia.
  destruct (find_segment bsegs a 1) as [seg|] eqn:F; [| discriminate H].
  destruct (find_segment_spec_gA _ _ _ _ F) as (Hin & H1 & H2).
  unfold bsegs, Tgt_gzio_fuzzer_both.M.loaded_segments, Tgt_gzio_fuzzer_both_loaded_segments in Hin.
  cbn [In] in Hin.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]];
    first [ vm_compute in H; discriminate H
          | cbv [Tgt_gzio_fuzzer_both_segment_000 Tgt_gzio_fuzzer_both_segment_001 seg_base seg_size Z.of_N] in H1, H2;
            unfold SEGTOP_A; lia ].
Qed.

(** A string of nonzero bytes has no NUL. *)
Lemma no_nul_bytes : forall bs, Forall (fun c => 0 < c < 256) bs -> ~ In (Z_to_bv 8 0) (gz_bytes bs).
Proof.
  intros bs Hb Hin. unfold gz_bytes in Hin. apply in_map_iff in Hin as (c & Ec & Hc).
  rewrite Forall_forall in Hb. pose proof (Hb c Hc) as Hr.
  apply (f_equal (@bv_unsigned 8)) in Ec. rewrite !Z_to_bv_unsigned in Ec.
  rewrite (bv_wrap_small 8 c) in Ec by (unfold bv_modulus; cbn; lia).
  rewrite (bv_wrap_small 8 0) in Ec by (unfold bv_modulus; cbn; lia). lia.
Qed.

(** Rounding up to 8 is monotone. *)
Lemma roundup8_mono : forall x y, x <= y -> x + (- x) mod 8 <= y + (- y) mod 8.
Proof. intros x y H. Z.div_mod_to_equations. lia. Qed.

Lemma bytes_at_firstn : forall (m : mem) a l k, bytes_at bsegs m a l -> bytes_at bsegs m a (firstn k l).
Proof.
  intros m a l k H. rewrite <- (firstn_skipn k l) in H. apply bytes_at_app in H. exact (proj1 H).
Qed.

Section Strlen.
Hypothesis SLC : strlen_icontract RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variables (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpcl : cpc_of CStrlen = e_strlen.

Lemma gA_strlen_cspecA :
  strlen_cspecA gaddr genvA gframeA clA_live clA_frames RT nstep cpc_of cstack_of.
Proof.
  unfold strlen_cspecA.
  intros O P bs ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m cl s lo Σ PMc cf HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL HCEIL FRB CRB LVB HA.
  rewrite Hcpcl in HA.
  destruct HP as ((CB & CN) & HOME & (slack0 & SB & SL) & E0).
  pose proof HE as (Henv & HTP & HLV & HCL & HCF & HBD).
  pose proof (gA_mem_inv _ _ _ _ _ _ _ Henv) as MI.
  pose proof Henv as (ST & LOSP & LOI & SPU & _ & _ & OW & _).
  pose proof CALL as (_ & CW & _).
  pose proof (af_sp0_win RT AF Σ m ART0) as SPW.
  set (L := zlen bs) in *.
  set (k := (- (P + L + 1)) mod 8).
  assert (Hk : 0 <= k < 8) by (unfold k; apply Z.mod_pos_bound; lia).
  assert (Elen : Z.of_nat (length (gz_bytes bs)) = L) by (unfold gz_bytes, L, zlen; rewrite length_map; reflexivity).
  assert (Egz : gz_bytes (bs ++ [0]) = gz_bytes bs ++ [Z_to_bv 8 0]) by (unfold gz_bytes; rewrite map_app; reflexivity).
  rewrite Egz in CB.
  assert (Hlen : Z.of_nat (length (gz_bytes bs ++ [Z_to_bv 8 0])) = L + 1)
    by (rewrite length_app, Nat2Z.inj_add, Elen; reflexivity).
  pose proof (bytes_at_below bsegs m P _ MI CB ltac:(destruct (gz_bytes bs); discriminate)) as UB.
  rewrite Hlen in UB. unfold UTOP in UB.
  pose proof (bytes_at_bound bsegs m P _ CB) as (P0 & _).
  (* the slack: the readable tail of the NUL's aligned word *)
  set (slack := firstn (Z.to_nat k) slack0).
  assert (Hsl : Z.of_nat (length slack) = k) by (unfold slack; rewrite length_firstn; lia).
  assert (SB' : bytes_at bsegs m (P + L + 1) slack) by exact (bytes_at_firstn m _ _ _ SB).
  assert (BYTES : bytes_at bsegs m P (gz_bytes bs ++ Z_to_bv 8 0 :: slack)).
  { replace (gz_bytes bs ++ Z_to_bv 8 0 :: slack) with ((gz_bytes bs ++ [Z_to_bv 8 0]) ++ slack)
      by (rewrite <- app_assoc; reflexivity).
    apply bytes_at_app. split; [exact CB|]. rewrite Hlen. replace (P + (L + 1)) with (P + L + 1) by lia. exact SB'. }
  (* where the string lies: the room after its slack, its length bound, its start above 0 *)
  assert (LOC : (P + L + 1 + k <= lo \/ bv_unsigned sp <= P) /\ L < 2 ^ 40 /\ 0 < P /\ (P + L + 1 <= lo \/ bv_unsigned sp <= P)).
  { destruct HOME as [(p & n & Hin & Ep & Hn)|[Hro|Hsp']].
    - assert (Hiv : In (gaddr p, gaddr p + n) (fp_of gaddr O))
        by (unfold fp_of; apply in_map_iff; exists (p, n); split; [reflexivity | exact Hin]).
      rewrite Forall_forall in OW. destruct (OW _ Hiv) as (OQ1 & _ & OQ3 & _ & _ & _ & OQ7). cbn [fst snd] in *.
      rewrite Forall_forall in HLV. pose proof (HLV _ Hin) as Hl. cbn [fst snd] in Hl.
      destruct (af_live_slack RT AF Σ m _ _ ART0 Hl) as (sl & _ & SL1 & SL2).
      pose proof (roundup8_mono (P + L + 1) (gaddr p + n) ltac:(lia)) as RM. fold k in RM.
      split; [left; lia|]. split; [lia|]. split; [lia | left; lia].
    - assert (Hnul : nth_error (gz_bytes bs ++ [Z_to_bv 8 0]) (Z.to_nat L) = Some (Z_to_bv 8 0)).
      { rewrite nth_error_app2 by (rewrite <- Nat2Z.id; apply Nat2Z.inj_le; lia).
        replace (Z.to_nat L - length (gz_bytes bs))%nat with 0%nat by lia. reflexivity. }
      rewrite Egz in Hro.
      pose proof (ro_bytes_nth bsegs _ _ _ _ Hro Hnul) as (_ & RA).
      rewrite Z2Nat.id in RA by (unfold L, zlen; lia).
      destruct (ro_addr_range_gA (P + L) ltac:(lia) RA) as [R1 R2].
      assert (Hfst : nth_error (gz_bytes bs ++ [Z_to_bv 8 0]) 0 = Some (hd (Z_to_bv 8 0) (gz_bytes bs ++ [Z_to_bv 8 0])))
        by (destruct (gz_bytes bs); reflexivity).
      pose proof (ro_bytes_nth bsegs _ _ _ _ Hro Hfst) as (_ & RA0). cbn [Z.of_nat] in RA0. rewrite Z.add_0_r in RA0.
      destruct (ro_addr_range_gA P ltac:(lia) RA0) as [R0 _].
      split; [left; lia|]. split; [unfold SEGTOP_A in R2; lia|]. split; [lia | left; lia].
    - split; [right; exact Hsp'|]. split; [unfold STACK_WIN in CW; lia|]. split; [unfold SEGTOP_A in LOI; lia | right; exact Hsp']. }
  destruct LOC as (LROOM & LB & PPOS & LIN).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  assert (CS : checked_src RT Σ m sp lo P (Z.of_nat (length (gz_bytes bs)) + 1)).
  { rewrite Elen. split; [intros H0; inversion HBS as [|? ? HB _]; exact (HB H0)|].
    replace (P + (L + 1)) with (P + L + 1) by lia. exact LIN. }
  eapply implMA_ret_cps with (P' := fun c' => icpt_post RT Σ (pin PMc (cfg_model cf)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6
                                              s7 s8 s9 s10 s11 (Z_to_bv 64 (Z.of_nat (length (gz_bytes bs)))) fc lo 0 0 m
                                              (fun _ => True) c').
  - eapply cps_conseq.
    + exact (SLC Σ (pin PMc (cfg_model cf)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m P (gz_bytes bs) slack lo (pin_fdfs_only PMc _ FDO) (pin_mat_stable PMc _ MST)
               E0 BYTES (no_nul_bytes bs CN) ltac:(lia) ltac:(rewrite Elen, Hsl; fold k; lia) ltac:(lia)
               ltac:(rewrite Elen, Hsl; exact LROOM) CS ART0 MI CALL).
    + intros c0 E. subst c0. exact HAp.
    + intros c' H. exact H.
  - intros c' HP'. unfold icpt_post in HP'.
    split; [exact (proj2 (asta_unpin RT Σ PMc (cfg_model cf) _ c' HP'))|].
    exists Σ. split.
    + eapply asta_true. eapply asta_mono; [exact HP'|].
      intros ms (m' & HR & (ART' & MI' & WM & ST') & PRES & _).
      destruct HR as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & ->).
      assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of gaddr O) (bv_unsigned a) -> m' a = m a)
        by (intros a H1 _ _; apply PRES; [exact H1 | lia]).
      destruct (gA_law_A_keep RT Σ Σ cl s m O sp tp lo s m m' O sp HE ART0 (Z.le_refl _) HE ART0 KEEP WM MI' ST')
        as [Henv' Hfr'].
      split; [| split; [exact ART'| split; [exact MI'| exact ST']]].
      unfold gz_post.
      exists u0, u1, u2, (Z_to_bv 64 (Z.of_nat (length (gz_bytes bs)))), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F',
        fc, m'.
      split; [reflexivity|]. split; [exact FRM|].
      split; [split; [exact Henv'| exact (conj HTP (conj HLV (conj HCL (conj HCF HBD))))]|].
      split; [exact Hfr'|].
      split.
      * intros x Hx. split; [| apply WM]. apply PRES; [exact (owned_aclient RT Σ O _ _ HLV Hx) | lia].
      * rewrite Elen. reflexivity.
    + split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia | exact (live_keep_refl _ _ _)].
Qed.

End Strlen.

End CCallees.
