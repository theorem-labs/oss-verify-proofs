(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_both.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Frame ITree Nodes RzCPS ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require MWarm MWarmG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB RtCalleesB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB GzZrdB.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma byte_of_id : forall bs, Forall (fun b => 0 <= b < 256) bs -> map byte_of bs = bs.
Proof.
  induction bs as [|b bs IH]; intros H; [reflexivity|].
  pose proof (List.Forall_inv H) as Hb. pose proof (List.Forall_inv_tail H) as Hbs. cbv beta in Hb.
  cbn [map]. rewrite (IH Hbs). unfold byte_of. rewrite Z.mod_small by lia. reflexivity.
Qed.

(** GzSt's [g_fresh] under implMA: any [n] bytes answer the pick. *)
Lemma g_fresh_implMA : forall (nstep : node -> Model -> resp -> Model -> list event -> Prop) (p : gptr) (n : Z)
    (s : GSt) (Q : list Z -> GSt -> config -> Prop) (cf : config) (bs : list Z),
  zlen bs = n -> Forall (fun b => 0 <= b < 256) bs -> Q bs s cf ->
  implMA bsegs node nstep obsF (g_fresh p n) s Q cf.
Proof.
  intros nstep p n s Q cf bs Hl Hb HQ _ T c0 E HT. subst c0. apply HT.
  exists bs, s, (cfg_model cf). split; [| split; [split; reflexivity | exact HQ]].
  unfold g_fresh, mbind, mpick, mret, ebind. cbn [bind tpath]. exists bs.
  rewrite fit_id by (unfold zlen in Hl; lia). rewrite (byte_of_id bs Hb). cbn. repeat split.
Qed.

(** RtCalleesB's [gfresh_specA] at any gz model whose fresh-bytes action is GzSt's [g_fresh]. *)
Lemma gA_gfresh_specA : forall {DS IS : Type} (gops : gz_ops (@M GSt) gptr DS IS)
    (nstep : node -> Model -> resp -> Model -> list event -> Prop),
  (forall p n, gfresh gops p n = g_fresh p n) -> gfresh_specA gops nstep.
Proof.
  intros DS IS gops nstep Hg p n s Q cf bs Hl Hb HQ. rewrite Hg.
  exact (g_fresh_implMA nstep p n s Q cf bs Hl Hb HQ).
Qed.

(* ------------------------------------------------------------------------- *)
(* free(NULL)                                                                *)
(* ------------------------------------------------------------------------- *)

Section FreeNull.
Variable RT : rt_sig.
Hypothesis FNC : free_null_contract RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Context {DS IS : Type}.
Variable gops : gz_ops (@M GSt) gptr DS IS.
(** The model's free(NULL) is a ret (GzSt's [g_free None]). *)
Hypothesis GFN : gfree gops None = mret tt.
Variables (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpc : cpc_of CFree = e_free.

(** An owned block's bytes are client memory at a runtime state where it is live. *)
Lemma owned_aclient : forall (Σ : rts RT) (O : list (gptr * Z)) sp (x : Z),
  Forall (fun pn => In (gaddr (fst pn), snd pn) (rt_live RT Σ)) O -> ~ outside (fp_of gaddr O) x ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) sp x.
Proof.
  intros Σ O sp x HL Hx. destruct (not_outside_in _ _ Hx) as (iv & Hin & Hr).
  unfold fp_of in Hin. apply in_map_iff in Hin as ([p n] & <- & Hpn). cbn [fst snd] in Hr.
  rewrite Forall_forall in HL. pose proof (HL (p, n) Hpn) as Hl. cbn [fst snd] in Hl.
  right; right; left. exists (gaddr p), n. split; [exact Hl | lia].
Qed.

Lemma gA_free_null_specA :
  free_null_specA gops gaddr genvA gframeA clA_live clA_frames RT nstep cpc_of cstack_of.
Proof.
  unfold free_null_specA, call_contract_Au.
  intros O ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s
    lo Σ PMc cf HUW HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL HCEIL FRB CRB LVB HA.
  rewrite Hcpc in HA. rewrite GFN.
  pose proof HE as (Henv & HTP & HLV & HCL & HCF & HBD).
  pose proof (gA_mem_inv _ _ _ _ _ _ _ Henv) as MI.
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  assert (HTP' : tp = Z_to_bv 64 TP_A) by exact HTP.
  eapply implMA_ret_cps with (P' := fun c' => exists v, icpt_post RT Σ (pin PMc (cfg_model cf))
                                         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc lo 0 0 m (fun _ => True) c').
  - eapply cps_conseq.
    + exact (FNC Σ (pin PMc (cfg_model cf)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m lo (pin_fdfs_only PMc _ FDO) (pin_mat_stable PMc _ MST) HP HTP' ART0 MI CALL
               HUW).
    + intros c0 E. subst c0. exact HAp.
    + intros c' H. exact H.
  - intros c' (v & HP'). unfold icpt_post in HP'.
    split; [exact (proj2 (asta_unpin RT Σ PMc (cfg_model cf) _ c' HP'))|].
    exists Σ. split.
    + eapply asta_true. eapply asta_mono; [exact HP'|].
      intros ms (m' & HR & (ART' & MI' & WM & ST') & PRES & _).
      destruct HR as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & ->).
      assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of gaddr O) (bv_unsigned a) -> m' a = m a)
        by (intros a H1 _ _; apply PRES; [exact H1 | lia]).
      destruct (gA_law_A_keep RT Σ Σ c s m O sp tp lo s m m' O sp HE ART0 (Z.le_refl _) HE ART0 KEEP WM MI' ST')
        as [Henv' Hfr'].
      split.
      * unfold gz_post. exists u0, u1, u2, v, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc, m'.
        split; [reflexivity|]. split; [exact FRM|].
        split; [split; [exact Henv'|]; split; [exact HTP|]; split; [exact HLV|]; split; [exact HCL|];
                split; [exact HCF | exact HBD]|].
        split; [exact Hfr'|]. split; [| exact I].
        intros x Hx. split; [| apply WM].
        apply PRES; [exact (owned_aclient Σ O _ _ HLV Hx) | lia].
      * split; [exact ART'|]. split; [exact MI' | exact ST'].
    + split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia | exact (live_keep_refl _ _ _)].
Qed.

End FreeNull.

(* ------------------------------------------------------------------------- *)
(* The heap's bytes                                                          *)
(* ------------------------------------------------------------------------- *)

(** GzInst/GzBridgesF's find_segment_spec (that file is plain-only; GzC3A/ISnBr has the same lemma). *)
Lemma find_segment_spec_gA : forall segs addr n seg, find_segment segs addr n = Some seg ->
  In seg segs /\ Z.of_N (seg_base seg) <= addr /\ addr + n <= Z.of_N (seg_base seg) + Z.of_N (seg_size seg).
Proof.
  induction segs as [|s0 segs IH]; intros addr n seg H; cbn [find_segment] in H; [discriminate|].
  destruct ((Z.of_N (seg_base s0) <=? addr) && (addr + n <=? Z.of_N (seg_base s0) + Z.of_N (seg_size s0))) eqn:E.
  - injection H as <-. apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1, E2.
    split; [left; reflexivity| split; assumption].
  - destruct (IH addr n seg H) as (Hin & H1 & H2). split; [right; exact Hin| split; assumption].
Qed.

(** The ASan image's segments lie in [0x10000, SEGTOP_A). *)
Lemma aseg_range : forall x seg, find_segment bsegs x 1 = Some seg -> 0x10000 <= x < SEGTOP_A.
Proof.
  intros x seg F. destruct (find_segment_spec_gA _ _ _ _ F) as (Hin & H1 & H2).
  unfold bsegs, Tgt_gzio_fuzzer_both.M.loaded_segments, Tgt_gzio_fuzzer_both_loaded_segments in Hin.
  cbn [In] in Hin.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]];
    cbv [Tgt_gzio_fuzzer_both_segment_000 Tgt_gzio_fuzzer_both_segment_001 Tgt_gzio_fuzzer_both_segment_002
         Tgt_gzio_fuzzer_both_segment_003 seg_base seg_size Z.of_N] in H1, H2; unfold SEGTOP_A; lia.
Qed.

(** Bytes that are all there, read off. *)
Lemma bytes_of_some : forall (m : mem) (k : nat) (q : Z),
  (forall i, 0 <= i < Z.of_nat k -> exists b, m (wa (q + i)) = Some b) ->
  exists bs : list byte, length bs = k /\ forall i, (i < k)%nat -> m (wa (q + Z.of_nat i)) = nth_error bs i.
Proof.
  induction k as [|k IH]; intros q H.
  - exists []. split; [reflexivity| intros i Hi; lia].
  - destruct (H 0 ltac:(lia)) as [b Hb].
    assert (H' : forall i, 0 <= i < Z.of_nat k -> exists b, m (wa (q + 1 + i)) = Some b).
    { intros i Hi. replace (q + 1 + i) with (q + (i + 1)) by lia. apply H. lia. }
    destruct (IH (q + 1) H') as (bs & Hl & Hbs).
    exists (b :: bs). split; [cbn; lia|].
    intros [|i] Hi; cbn [nth_error].
    + exact Hb.
    + rewrite <- (Hbs i ltac:(lia)). f_equal. f_equal. lia.
Qed.

(** A writable block outside the image holds readable bytes (the image's writable segments are the only place a
    writable byte can be absent from memory). *)
Lemma wr_at_bytes_heap : forall (m : mem) p n, wr_at bsegs m p n -> 0 <= n ->
  (p + n <= 0x10000 \/ SEGTOP_A <= p) ->
  exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at bsegs m p bs.
Proof.
  intros m p n (W0 & W1 & W) Hn Hr.
  assert (Hs : forall i, 0 <= i < Z.of_nat (Z.to_nat n) -> exists b, m (wa (p + i)) = Some b).
  { intros i Hi. rewrite Z2Nat.id in Hi by lia. pose proof (W i Hi) as Wi. unfold wview in Wi.
    destruct (m (wa (p + i))) as [b|] eqn:E; [exists b; reflexivity|].
    exfalso. rewrite wa_unsigned in Wi by lia.
    destruct (find_segment bsegs (p + i) 1) as [seg|] eqn:F; [| apply Wi; reflexivity].
    pose proof (aseg_range _ _ F). lia. }
  destruct (bytes_of_some m (Z.to_nat n) p Hs) as (bs & Hl & Hbs).
  exists bs. split; [rewrite Hl; lia|].
  split; [exact W0|]. split; [rewrite Hl, Z2Nat.id by lia; exact W1|].
  intros i Hi. unfold mrd. rewrite (Hbs i ltac:(lia)).
  destruct (nth_error bs i) eqn:E; [reflexivity|]. apply nth_error_None in E. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* malloc                                                                    *)
(* ------------------------------------------------------------------------- *)

Section Malloc.
Context {CE : Ceiling}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MC : malloc_contract RT.
(** ISnBr / IVsnBr's AF_LSH (at RTA: GzB/ArtIsn.rta_live_shadow): every live chunk lies outside the shadow. *)
Hypothesis AF_LSH : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  p + n <= F_achk.SHADOW_LO \/ F_achk.SHADOW_HI <= p.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Context {DS IS : Type}.
Variable gops : gz_ops (@M GSt) gptr DS IS.
(** The model's malloc is GzSt's. *)
Hypothesis GMA : forall n, gmalloc gops n = g_malloc n.
Variables (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpcm : cpc_of CMalloc = e_malloc.

(** A fresh chunk [(p, n)] of a state whose live list is [(p, n) :: L] is apart from every chunk of [L]. *)
Lemma new_chunk_apart : forall (Σ' : rts RT) m' p n L p2 n2, ART RT Σ' m' -> rt_live RT Σ' = (p, n) :: L ->
  In (p2, n2) L -> p + n <= p2 \/ p2 + n2 <= p.
Proof.
  intros Σ' m' p n L p2 n2 HA E Hin. exact (af_live_disj RT AF Σ' m' p n p2 n2 [] L HA E Hin).
Qed.

(** The shadow's ends as numbers. *)
Lemma shad_0 : shad 0 = 2147450880.
Proof. reflexivity. Qed.
Lemma shad_top : shad USTACK_TOP = 17594333495296.
Proof. reflexivity. Qed.

Lemma gA_malloc_specA :
  malloc_specA gops gaddr genvA gframeA clA_live clA_frames RT nstep cpc_of cstack_of.
Proof.
  unfold malloc_specA, call_contract_Au.
  intros O n Hn HL ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m c s lo Σ PMc cf HUW HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL HCEIL FRB CRB LVB HA.
  rewrite Hcpcm in HA. rewrite GMA.
  pose proof HE as (Henv & HTP & HLV & HCL & HCF & HBD).
  pose proof (gA_mem_inv _ _ _ _ _ _ _ Henv) as MI.
  pose proof Henv as (ST & LOSP & LOI & SPU & MI0 & GF & OW & CL & CF & ND & HD & SH & W & SN & PS & CO & FO & LB).
  pose proof CALL as (_ & CW & _).
  assert (HLR : Z.of_nat (length (map fst O)) < MWarm.WARM_L) by (rewrite length_map; unfold MWarm.WARM_L; lia).
  destruct (MWarmG.warm_g_malloc (map fst O) s n W ltac:(unfold MWarm.WARM_N; lia) HLR) as (cs' & slot & E & W' & FS).
  rewrite map_map in FS.
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  assert (HTP' : tp = Z_to_bv 64 TP_A) by exact HTP.
  unfold implMA. intros _.
  eapply cps_conseq.
  { exact (MC Σ (pin PMc (cfg_model cf)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6 F fc m n lo (pin_fdfs_only PMc _ FDO) (pin_mat_stable PMc _ MST) ltac:(lia) HP HTP'
             ltac:(lia) CRB ART0 MI CALL HUW). }
  { intros c0 E0. subst c0. exact HAp. }
  intros c' (Σ' & p & HA' & LIVE' & FR' & SP0' & VSH' & CR' & P0 & P16 & PU).
  destruct (asta_unpin RT Σ' PMc (cfg_model cf) _ c' HA') as [_ Ho].
  (* the new chunk is apart from every older chunk *)
  assert (INN : In (p, n) (rt_live RT Σ')) by (rewrite LIVE'; left; reflexivity).
  assert (FRESH : forall p2 n2, In (p2, n2) (rt_live RT Σ) -> p + n <= p2 \/ p2 + n2 <= p).
  { intros p2 n2 Hin. pose proof HA' as (_ & (m'' & _ & (ART'' & _) & _) & _).
    exact (new_chunk_apart Σ' m'' p n _ p2 n2 ART'' LIVE' Hin). }
  (* the model picks the machine's address *)
  exists (Some ((slot, fresh_off cs' slot n), p)), (set_p (set_m cs' (gs_p s)) s), (cfg_model cf).
  split.
  { rewrite E. unfold pick_z, mbind, mpick, mret, ebind. cbn [bind tpath]. exists [p]. cbn. repeat split. }
  split; [exact Ho|].
  exists Σ'. split.
  - eapply asta_true. eapply asta_mono; [exact HA'|].
    intros ms (m' & HR & (ART' & MI' & WM & ST') & PRES & WR & ACC).
    destruct HR as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & ->).
    destruct (af_live_range RT AF Σ' m' p n ART' INN) as (R0 & R1 & R2). rewrite SP0' in R1.
    assert (SHV : p + n <= shad 0 \/ shad USTACK_TOP <= p).
    { rewrite shad_0, shad_top.
      destruct (AF_LSH Σ' m' p n ART' INN) as [SHL|SHL]; unfold F_achk.SHADOW_LO, F_achk.SHADOW_HI in SHL; lia. }
    assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                     aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                     outside (fp_of gaddr O) (bv_unsigned a) -> m' a = m a)
      by (intros a H1 _ _; exact (PRES a H1)).
    destruct (gA_law_A_keep RT Σ Σ c s m O sp tp lo s m m' O sp HE ART0 (Z.le_refl _) HE ART0 KEEP WM MI' ST')
      as [Henv' Hfr'].
    pose proof Henv' as (ST1 & _).
    split; [| split; [exact ART'| split; [exact MI'| exact ST']]].
    unfold gz_post. exists u0, u1, u2, (Z_to_bv 64 p), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc, m'.
    split; [reflexivity|]. split; [exact FRM|].
    split; [split; [| split; [exact HTP|]]|].
    + (* genvA at the new state, the new block owned *)
      split; [exact ST1|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI'|].
      split; [exact (gfd_ok_same s _ eq_refl eq_refl GF)|].
      split.
      { unfold fp_of. cbn [map]. constructor; [| exact OW].
        unfold owned_ok, gaddr. cbn [fst snd].
        split; [lia|]. split; [exact P16|]. split; [lia|]. split; [exact R2|]. split; [lia|].
        split; [exact SHV| lia]. }
      split.
      { rewrite Forall_forall in CL |- *. intros [p2 n2] Hin. destruct (CL _ Hin) as [C1 C2]. split; [exact C1|].
        unfold fp_of in *. cbn [map]. constructor; [| exact C2].
        destruct (FRESH p2 n2 (HCL _ Hin)) as [K|K]; unfold apart, chunk_iv, gaddr; cbn [fst snd]; lia. }
      split.
      { rewrite Forall_forall in CF |- *. intros [f k] Hin. destruct (CF _ Hin) as [C1 C2]. split; [exact C1|].
        unfold fp_of in *. cbn [map]. constructor; [| exact C2].
        assert (Hf' : In (f, k) (rt_frames RT Σ')) by (rewrite FR'; exact (HCF _ Hin)).
        destruct (af_frames_range RT AF Σ' m' f k ART' Hf') as (_ & _ & _ & FD).
        destruct (FD p n INN) as [K|K]; unfold apart, frame_iv, gaddr; cbn [fst snd]; lia. }
      split; [exact ND|].
      split.
      { cbn [map]. constructor; [| exact HD].
        intros Hin. apply in_map_iff in Hin as ([q' n'] & E1 & Hq'). cbn [fst snd] in E1. injection E1 as E2 E3.
        rewrite Forall_forall in HLV. pose proof (HLV _ Hq') as Hl. cbn [fst snd] in Hl.
        assert (Ep : gaddr ((slot, fresh_off cs' slot n), p) = p) by reflexivity.
        destruct (FRESH _ _ Hl) as [K|K]; lia. }
      split; [exact SH|].
      split; [exact (W' p)|].
      split; [cbn [map]; constructor; [exact FS | exact SN] |]. split; [exact PS|]. split; [exact CO|].
      split; [exact FO | exact (gA_lib _ _ _ _ _ _ _ Henv')].
    + (* env_A's runtime facts *)
      split.
      { constructor; [exact INN|]. rewrite LIVE'. eapply Forall_impl; [| exact HLV]. intros pn H. right. exact H. }
      split; [intros x Hx; rewrite LIVE'; right; exact (HCL x Hx)|].
      split; [rewrite FR'; exact HCF|].
      rewrite LIVE'. cbn [length]. lia.
    + split.
      { (* the frame: the client's bytes kept, the state's other parts unchanged *)
        destruct Hfr' as (Fm & _ & _ & _). split; [exact Fm|].
        split; [reflexivity|]. split; [reflexivity|]. exact (ghost_keep_same s _ eq_refl eq_refl). }
      split.
      { (* the owned blocks kept *)
        intros x Hx. split; [| apply WM]. exact (PRES x (owned_aclient RT Σ O _ _ HLV Hx)). }
      (* the result *)
      exists ((slot, fresh_off cs' slot n), p). split; [reflexivity|]. split; [reflexivity|].
      change (gaddr ((slot, fresh_off cs' slot n), p)) with p.
      split; [exact P0|]. split; [unfold USTACK_TOP in PU; lia|]. split; [exact WR|].
      split; [exact (wr_at_bytes_heap m' p n WR ltac:(lia) R2)|].
      apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv as ([q' n'] & <- & Hq').
      rewrite Forall_forall in HLV. pose proof (HLV _ Hq') as Hl. cbn [fst snd] in Hl |- *.
      destruct (FRESH _ _ Hl) as [K|K]; lia.
  - split; [exact FR'|]. split; [rewrite CR'; lia|]. split; [exact SP0'|]. split; [exact VSH'|].
    split; [rewrite LIVE'; cbn [length]; lia|].
    intros p0 k Hk Hin HF. split; [rewrite LIVE'; right; exact Hin|].
    constructor; [| exact HF]. unfold gaddr. cbn [fst snd]. intros E'. subst p0.
    destruct (FRESH p k Hin) as [K|K]; lia.
Qed.

End Malloc.

(* ------------------------------------------------------------------------- *)
(* free                                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma filter_len_le : forall {A} (f : A -> bool) (l : list A), (List.length (List.filter f l) <= List.length l)%nat.
Proof.
  intros A f l. induction l as [|y l IH]; [apply Nat.le_refl|]. cbn [List.filter].
  destruct (f y); cbn [List.length]; [apply le_n_S; exact IH | apply le_S; exact IH].
Qed.

Lemma filter_len_lt : forall {A} (f : A -> bool) (l : list A) x, In x l -> f x = false ->
  (List.length (List.filter f l) < List.length l)%nat.
Proof.
  intros A f l x. induction l as [|y l IH]; intros Hin Hf; [destruct Hin|].
  cbn [List.filter]. destruct Hin as [<-|Hin].
  - rewrite Hf. cbn [List.length]. apply le_n_S. exact (filter_len_le f l).
  - destruct (f y); cbn [List.length]; [apply le_n_S; exact (IH Hin Hf) | apply le_n_S; exact (filter_len_le f l)].
Qed.

(** Every copy of [x] removed from [l1 ++ x :: l2], where [x] occurs once. *)
Lemma remove_middle : forall {A} (dec : forall x y : A, {x = y} + {x <> y}) (l1 l2 : list A) x, ~ In x (l1 ++ l2) ->
  remove dec x (l1 ++ x :: l2) = l1 ++ l2.
Proof.
  intros A dec l1 l2 x N. rewrite remove_app. cbn [remove]. destruct (dec x x) as [_|C]; [| contradiction].
  rewrite !notin_remove; [reflexivity| |]; intros H; apply N; apply in_or_app; [right | left]; exact H.
Qed.

Lemma outside_not_in : forall W a iv, outside W a -> In iv W -> ~ (fst iv <= a < snd iv).
Proof.
  induction W as [|[lo hi] W IH]; intros a iv Ho Hin; [destruct Hin|].
  destruct Ho as [H1 H2]. destruct Hin as [<-|Hin]; [exact H1 | exact (IH a iv H2 Hin)].
Qed.

(** RT_iface's [live_remove] (stdpp's list filter) as Stdlib's [List.filter]. *)
Lemma live_remove_eq : forall p (l : list (Z * Z)), live_remove p l = List.filter (fun e => negb (fst e =? p)) l.
Proof.
  intros p l. unfold live_remove. induction l as [|e l IH]; [reflexivity|].
  cbn. destruct (fst e =? p); cbn; [exact IH | f_equal; exact IH].
Qed.

(** Wherever a word's byte is kept, so is its view. *)
Lemma wview_keep : forall (m m' : mem) (x : word), m' x = m x -> wview bsegs m' x = wview bsegs m x.
Proof. intros m m' x E. unfold wview. rewrite E. reflexivity. Qed.

Section Free.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis FC : free_contract RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Context {CE : Ceiling}.
Context {DS IS : Type}.
Variable gops : gz_ops (@M GSt) gptr DS IS.
(** The model's free of a block is GzSt's. *)
Hypothesis GFS : forall p, gfree gops (Some p) = g_free (Some p).
Variables (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpcf : cpc_of CFree = e_free.

(** Client memory at [Σ] outside a freed chunk is client memory once that chunk is gone (a live chunk at the same
    address and nonempty would meet the freed one). *)
Lemma aclient_remove : forall (Σ : rts RT) m fr sp a p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> 0 < n ->
  aclient (rt_live RT Σ) fr sp a -> ~ (p <= a < p + n) -> aclient (live_remove p (rt_live RT Σ)) fr sp a.
Proof.
  intros Σ m fr sp a p n HA Hin Hn Hc Ha.
  destruct Hc as [H|[H|[H|[H|H]]]];
    [left; exact H | right; left; exact H | | right; right; right; left; exact H | right; right; right; right; exact H].
  right; right; left. destruct H as (p2 & n2 & Hin2 & Hr). exists p2, n2. split; [| exact Hr].
  rewrite live_remove_eq. apply filter_In. split; [exact Hin2|].
  destruct (Z.eqb_spec p2 p) as [->|Ne]; [| cbn [fst]; rewrite (proj2 (Z.eqb_neq _ _) Ne); reflexivity].
  exfalso. destruct (in_split _ _ Hin) as (l1 & l2 & E).
  rewrite E in Hin2. apply in_app_or in Hin2 as [H1|[H1|H1]].
  - pose proof (af_live_disj RT AF Σ m p n p n2 l1 l2 HA E (in_or_app _ _ _ (or_introl H1))). lia.
  - injection H1 as E2. subst n2. lia.
  - pose proof (af_live_disj RT AF Σ m p n p n2 l1 l2 HA E (in_or_app _ _ _ (or_intror H1))). lia.
Qed.

(** Two different nonempty live chunks start at different addresses. *)
Lemma live_addr_ne : forall (Σ : rts RT) m p n p2 n2, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  In (p2, n2) (rt_live RT Σ) -> 0 < n -> 0 < n2 -> (p2, n2) <> (p, n) -> p2 <> p.
Proof.
  intros Σ m p n p2 n2 HA Hin Hin2 Hn Hn2 Ne E. subst p2. destruct (in_split _ _ Hin) as (l1 & l2 & EL).
  rewrite EL in Hin2. apply in_app_or in Hin2 as [H1|[H1|H1]].
  - pose proof (af_live_disj RT AF Σ m p n p n2 l1 l2 HA EL (in_or_app _ _ _ (or_introl H1))). lia.
  - apply Ne. symmetry. exact H1.
  - pose proof (af_live_disj RT AF Σ m p n p n2 l1 l2 HA EL (in_or_app _ _ _ (or_intror H1))). lia.
Qed.

Lemma gA_free_specA :
  free_specA gops gaddr genvA gframeA clA_live clA_frames RT nstep cpc_of cstack_of.
Proof.
  unfold free_specA, call_contract_Au.
  intros O1 O2 p n ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m c s lo Σ PMc cf HUW HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL HCEIL FRB CRB LVB HA.
  rewrite Hcpcf in HA. rewrite GFS.
  pose proof HE as (Henv & HTP & HLV & HCL & HCF & HBD).
  pose proof (gA_mem_inv _ _ _ _ _ _ _ Henv) as MI.
  pose proof Henv as (ST & LOSP & LOI & SPU & MI0 & GF & OW & CL & CF & ND & HD & SH & W & SN & PS & CO & FO & LB).
  (* the freed block: live, nonempty *)
  assert (HinO : In (p, n) (O1 ++ (p, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  assert (HL0 : In (gaddr p, n) (rt_live RT Σ)) by (rewrite Forall_forall in HLV; exact (HLV _ HinO)).
  assert (HN0 : gaddr p < gaddr p + n).
  { rewrite Forall_forall in OW.
    assert (Hiv : In (gaddr p, gaddr p + n) (fp_of gaddr (O1 ++ (p, n) :: O2)))
      by (unfold fp_of; apply in_map_iff; exists (p, n); split; [reflexivity | exact HinO]).
    destruct (OW _ Hiv) as (_ & _ & _ & _ & K & _). cbn [fst snd] in K. exact K. }
  (* the model's free *)
  assert (HinR : In p (map fst (O1 ++ (p, n) :: O2))) by (apply in_map_iff; exists (p, n); split; [reflexivity | exact HinO]).
  destruct (MWarmG.warm_g_free _ s p W HinR) as (cs' & E & W').
  rewrite map_map, map_app in W'. cbn [map] in W'.
  rewrite map_app in SN. cbn [map] in SN.
  rewrite (remove_middle MWarm.cptr_eq_dec _ _ _ (NoDup_remove_2 _ _ _ SN)) in W'.
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  assert (HTP' : tp = Z_to_bv 64 TP_A) by exact HTP.
  unfold implMA. intros _.
  eapply cps_conseq.
  { exact (FC Σ (pin PMc (cfg_model cf)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6 F fc m (gaddr p) n lo (pin_fdfs_only PMc _ FDO) (pin_mat_stable PMc _ MST) HL0 HP HTP'
             ART0 MI CALL HUW). }
  { intros c0 E0. subst c0. exact HAp. }
  intros c' (Σ' & v & HA' & LIVE' & FR' & SP0' & VSH' & CR').
  destruct (asta_unpin RT Σ' PMc (cfg_model cf) _ c' HA') as [_ Ho].
  (* an owned block that stays, or a client chunk, starts elsewhere than the freed block: it stays live *)
  assert (STAY : forall q k, In (q, k) (O1 ++ O2) -> In (gaddr q, k) (rt_live RT Σ')).
  { intros q k Hq. rewrite LIVE', live_remove_eq. apply filter_In.
    assert (HqO : In (q, k) (O1 ++ (p, n) :: O2))
      by (apply in_app_or in Hq as [H|H]; apply in_or_app; [left | right; right]; exact H).
    rewrite Forall_forall in HLV. pose proof (HLV _ HqO) as Hl. cbn [fst snd] in Hl. split; [exact Hl|].
    assert (Hk : gaddr q < gaddr q + k).
    { rewrite Forall_forall in OW.
      assert (Hiv : In (gaddr q, gaddr q + k) (fp_of gaddr (O1 ++ (p, n) :: O2)))
        by (unfold fp_of; apply in_map_iff; exists (q, k); split; [reflexivity | exact HqO]).
      destruct (OW _ Hiv) as (_ & _ & _ & _ & K & _). cbn [fst snd] in K. exact K. }
    assert (Ne : (gaddr q, k) <> (gaddr p, n)).
    { intros Eq. rewrite map_app in HD. cbn [map] in HD. apply (NoDup_remove_2 _ _ _ HD).
      rewrite <- map_app. apply in_map_iff. exists (q, k). split; [exact Eq | exact Hq]. }
    pose proof HA' as (_ & (m'' & _ & (ART'' & _) & _) & _).
    pose proof (live_addr_ne Σ m (gaddr p) n (gaddr q) k ART0 HL0 Hl ltac:(lia) ltac:(lia) Ne) as Nq.
    cbn [fst]. rewrite (proj2 (Z.eqb_neq _ _) Nq). reflexivity. }
  assert (CSTAY : forall p2 n2, In (p2, n2) (clA_live c) -> In (p2, n2) (rt_live RT Σ')).
  { intros p2 n2 Hin. rewrite LIVE', live_remove_eq. apply filter_In. split; [exact (HCL _ Hin)|].
    rewrite Forall_forall in CL, PS. destruct (CL _ Hin) as [_ Ap]. pose proof (PS _ Hin) as Pn. cbn [snd] in Pn.
    rewrite Forall_forall in Ap.
    assert (Hiv : In (gaddr p, gaddr p + n) (fp_of gaddr (O1 ++ (p, n) :: O2)))
      by (unfold fp_of; apply in_map_iff; exists (p, n); split; [reflexivity | exact HinO]).
    pose proof (Ap _ Hiv) as A. unfold apart, chunk_iv in A. cbn [fst snd] in A.
    assert (Nq : p2 <> gaddr p) by lia.
    cbn [fst]. rewrite (proj2 (Z.eqb_neq _ _) Nq). reflexivity. }
  exists tt, (set_p (set_m cs' (gs_p s)) s), (cfg_model cf).
  split; [rewrite E; cbn; repeat split|].
  split; [exact Ho|].
  exists Σ'. split.
  - eapply asta_true. eapply asta_mono; [exact HA'|].
    intros ms (m' & HR & (ART' & MI' & ST') & PRES).
    destruct HR as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & ->).
    (* the lib's cells are client statics, so kept *)
    assert (LB' : L_libA.LIB_A m').
    { apply (L_libA.LIB_A_loc m m' LB). intros a Ha. apply PRES. right; left. exact (lib_staticA _ Ha). }
    split; [| split; [exact ART'| split; [exact MI'| exact ST']]].
    unfold gz_post. exists u0, u1, u2, v, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc, m'.
    split; [reflexivity|]. split; [exact FRM|].
    split; [split; [| split; [exact HTP|]]|].
    + (* genvA without the freed block *)
      split; [exact ST'|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI'|].
      split; [exact (gfd_ok_same s _ eq_refl eq_refl GF)|].
      split.
      { unfold fp_of in *. rewrite map_app in OW |- *. cbn [map] in OW.
        apply Forall_app in OW as [OW1 OW2]. apply Forall_app. split; [exact OW1 | exact (Forall_inv_tail OW2)]. }
      split.
      { rewrite Forall_forall in CL |- *. intros pn Hin. destruct (CL _ Hin) as [C1 C2]. split; [exact C1|].
        unfold fp_of in *. rewrite map_app in C2 |- *. cbn [map] in C2.
        apply Forall_app in C2 as [C21 C22]. apply Forall_app. split; [exact C21 | exact (Forall_inv_tail C22)]. }
      split.
      { rewrite Forall_forall in CF |- *. intros fk Hin. destruct (CF _ Hin) as [C1 C2]. split; [exact C1|].
        unfold fp_of in *. rewrite map_app in C2 |- *. cbn [map] in C2.
        apply Forall_app in C2 as [C21 C22]. apply Forall_app. split; [exact C21 | exact (Forall_inv_tail C22)]. }
      split; [exact ND|].
      split; [rewrite map_app in HD |- *; cbn [map] in HD; exact (NoDup_remove_1 _ _ _ HD)|].
      split; [exact SH|].
      split.
      { unfold MWarmG.warm_gz. rewrite map_map, map_app. exact W'. }
      split; [rewrite map_app; exact (NoDup_remove_1 _ _ _ SN) |]. split; [exact PS|]. split; [exact CO|].
      split; [exact FO | exact LB'].
    + (* env_A's runtime facts *)
      split; [apply Forall_forall; intros [q k] Hq; exact (STAY q k Hq)|].
      split; [intros [p2 n2] Hx; exact (CSTAY p2 n2 Hx)|].
      split; [rewrite FR'; exact HCF|].
      rewrite LIVE', live_remove_eq.
      pose proof (filter_len_lt (fun e => negb (fst e =? gaddr p)) (rt_live RT Σ) _ HL0
                    ltac:(cbn [fst]; rewrite Z.eqb_refl; reflexivity)) as LT.
      rewrite !length_app in HBD |- *. cbn [length] in HBD. lia.
    + split.
      { (* the frame: the client's bytes kept, the state's other parts unchanged *)
        split; [| split; [reflexivity| split; [reflexivity| exact (ghost_keep_same s _ eq_refl eq_refl)]]].
        intros a Ha Hk _.
        assert (Ka : m' (wa a) = m (wa a)).
        { destruct (Z_lt_le_dec a USTACK_TOP) as [Hu|Hu].
          - apply PRES. rewrite LIVE', wa_unsigned by lia.
            apply (aclient_remove Σ m _ _ a (gaddr p) n ART0 HL0 ltac:(lia)
                     (keptA_aclient RT Σ c _ a HCL HCF Hk Hu)).
            pose proof (keptA_owned c s m (O1 ++ (p, n) :: O2) sp tp lo a Henv Hk) as Hout.
            assert (Hiv : In (gaddr p, gaddr p + n) (fp_of gaddr (O1 ++ (p, n) :: O2)))
              by (unfold fp_of; apply in_map_iff; exists (p, n); split; [reflexivity | exact HinO]).
            exact (outside_not_in _ _ _ Hout Hiv).
          - rewrite (mem_inv_none_above m' (wa a) MI'), (mem_inv_none_above m (wa a) MI); [reflexivity | |];
              rewrite wa_unsigned by lia; exact Hu. }
        split; [exact Ka|].
        change (wview bsegs m (wa a) <> None -> wview bsegs m' (wa a) <> None).
        rewrite (wview_keep m m' _ Ka). exact (fun H => H). }
      split.
      { (* the owned blocks that stay are kept *)
        intros x Hx. destruct (not_outside_in _ _ Hx) as (iv & Hiv & Hr).
        unfold fp_of in Hiv. apply in_map_iff in Hiv as ([q k] & <- & Hq). cbn [fst snd] in Hr.
        assert (Kx : m' x = m x).
        { apply PRES. right; right; left. exists (gaddr q), k. split; [exact (STAY q k Hq)| exact Hr]. }
        split; [exact Kx|]. rewrite (wview_keep m m' _ Kx). exact (fun H => H). }
      exact I.
  - split; [exact FR'|]. split; [rewrite CR'; lia|]. split; [exact SP0'|]. split; [exact VSH'|].
    split; [rewrite LIVE', live_remove_eq; pose proof (filter_len_le (fun e => negb (fst e =? gaddr p)) (rt_live RT Σ)); lia|].
    intros p0 k Hk Hin HF. split.
    + rewrite LIVE', live_remove_eq. apply filter_In. split; [exact Hin|].
      rewrite Forall_forall in HF. pose proof (HF _ HinO) as Np. cbn [fst] in Np |- *.
      assert (Nq : p0 <> gaddr p) by (intros Eq; apply Np; symmetry; exact Eq).
      rewrite (proj2 (Z.eqb_neq _ _) Nq). reflexivity.
    + rewrite Forall_forall in HF |- *. intros x Hx. apply HF. apply in_app_or in Hx as [H|H]; apply in_or_app;
        [left | right; right]; exact H.
Qed.

End Free.
