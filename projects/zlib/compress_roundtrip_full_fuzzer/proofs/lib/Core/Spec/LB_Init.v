(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.STree
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.MallocCtrl ubsan_halts.Spec.KInv Core.Spec.KStep ubsan_halts.Spec.Prog
  ubsan_halts.Spec.MI_Tree ubsan_halts.Spec.MI_Inv ubsan_halts.Spec.MI_Contracts Core.Spec.LB_Tables Core.Spec.LB_Inv
  Core.Spec.LB_Sum Core.Spec.LB_Kernel Core.Spec.LB_QM Core.Spec.LB_StmtA Core.Spec.LB_Raw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.Unforced.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma zsum_nonneg' l : (forall x, In x l -> 0 <= x) -> 0 <= zsum l.
Proof. induction l as [|a l IH]; intros H; cbn; [lia|]. pose proof (H a (or_introl eq_refl)). specialize (IH ltac:(intros x Hx; apply H; right; exact Hx)). unfold zsum in IH. lia. Qed.

Lemma CAP_lower P c : (forall c, 0 <= P c) -> 0 <= c -> 14 <= CAP P c.
Proof.
  intros HP Hc.
  assert (0 <= HOSTSTD P c).
  { unfold HOSTSTD. apply zsum_nonneg'. intros x Hx. apply in_map_iff in Hx as (c' & <- & Hc').
    assert (G : 0 <= c' < 48) by (unfold guests in Hc'; cbn in Hc'; lia). cbn beta.
    destruct (bighost c' =? c); [| apply Z.le_refl]. pose proof (tab_basic_ok c' G) as (_ & CM & _).
    apply Z.div_pos; [| lia]. unfold CAP0. pose proof (HP c'). destruct (c' <=? 23); lia. }
  unfold CAP, CAP0. pose proof (HP c). destruct (c <=? 23); lia.
Qed.

Lemma NCAP_lower P : (forall c, 0 <= P c) -> 4 <= NCAP P.
Proof.
  intros HP. unfold NCAP, NG.
  assert (0 <= zsum (map (fun c => (CAP P c + 32) / cmax c + 160) classes)).
  { apply zsum_nonneg'. intros x Hx. apply in_map_iff in Hx as (c & <- & Hc). apply In_classes in Hc. cbn beta.
    pose proof (tab_basic_ok c Hc) as (_ & CM & _). pose proof (CAP_lower P c HP ltac:(lia)).
    assert (0 <= (CAP P c + 32) / cmax c) by (apply Z.div_pos; lia). lia. }
  pose proof (HP 63). lia.
Qed.

Lemma SINV_minit secret resv : SINV x0 (minit secret resv) [].
Proof.
  constructor; cbn -[Z.mul Z.add Z.le Z.lt]; try (intros *; intros HH; rewrite lookup_empty in HH; discriminate).
  - intros k [].
  - intros c. unfold MIS, zcount, zlen. cbn. lia.
  - intros c Hc. unfold nsc, gmetas, groups_l. cbn [s_groups minit]. rewrite map_to_list_empty. cbn. lia.
  - unfold apages, ncarved, regions_l. cbn [s_regions s_metas minit]. rewrite !map_to_list_empty. unfold zlen. cbn. lia.
  - intros H. lia.
Qed.

Lemma gcnt_minit secret resv c : gcnt (minit secret resv) c = 0.
Proof. unfold gcnt. cbn [s_groups minit]. rewrite map_to_list_empty. reflexivity. Qed.

Lemma AQ_minit P secret resv : (forall c, 0 <= P c) -> AQ (minit secret resv) [] P.
Proof.
  intros HP. constructor.
  - intros c Hc. unfold LR, zcount, zlen. cbn. apply HP.
  - intros c Hc. rewrite gcnt_minit. pose proof (CAP_lower P c HP ltac:(lia)). lia.
  - unfold n63, zcount, zlen. cbn. apply HP.
  - unfold ncarved. cbn [s_metas minit]. rewrite map_to_list_empty. pose proof (NCAP_lower P HP). unfold zlen. cbn. lia.
  - exact HP.
Qed.

Lemma reserved_top_ge' : forall l e, In e l -> bv_unsigned (fst e) + bv_unsigned (snd e) <= reserved_top l.
Proof.
  induction l as [|[a sz] l IH]; intros e Hin; [destruct Hin|].
  cbn [reserved_top]. destruct Hin as [<-|Hin]; cbn [fst snd]; [lia|]. specialize (IH e Hin). lia.
Qed.

Section WithCeiling. Context {CE__ : Ceiling}.

(** KL at lps's initial model.  The reserved list is the image's ranges and the vDSO pair
    (State.vm_reserved_init_model); the pair lies below [min mbase (sp - stack_max_size)]
    (State.vdso_top_init_model, State.vdso_reserved_above), far above the break area. *)
Lemma KL_init : forall segs brk0 mbase sp lim inp pbrk,
  valid_brk segs brk0 -> 0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling ->
  bv_unsigned sp - stack_max_size = alloc_ceiling ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  mmap_base_min <= bv_unsigned mbase -> in_channel_reader inp = true -> valid_image inp ->
  KL (led_init (reservedZ segs)) pbrk (init_model (segments_reserved segs) brk0 mbase sp lim inp).
Proof.
  intros segs brk0 mbase sp lim inp pbrk (Hlo & Hhi & Hal) Hpos Hceil Htop Hlow Hmb Hrdr Hvim.
  pose (mo0 := init_model (segments_reserved segs) brk0 mbase sp lim inp).
  pose proof alloc_ceiling_range as Hcr.
  assert (Eres : vm_reserved (m_vmmaps mo0)
                 = segments_reserved segs ++ vdso_reserved (in_kernel inp) (vdso_top (m_vmmaps mo0)))
    by (apply vm_reserved_init_model).
  assert (Etop : vdso_top (m_vmmaps mo0)
                 = page_round_down_Z (Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size)))
    by (apply vdso_top_init_model).
  assert (Esb : bv_unsigned (vm_start_brk (m_vmmaps mo0)) = bv_unsigned brk0) by reflexivity.
  assert (Hvhi : forall e, In e (vdso_reserved (in_kernel inp) (vdso_top (m_vmmaps mo0))) ->
                 bv_unsigned brk0 + 4 * PGSZ <= elo e).
  { intros [a n] Hin. pose proof (bv_unsigned_in_range 64 mbase) as Hmr. unfold bv_modulus in Hmr. cbn in Hmr.
    assert (Hpd : Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size) - 4096
                  < page_round_down_Z (Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size))
                  <= Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size)).
    { unfold page_round_down_Z, page_size.
      pose proof (Z.div_mod (Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size)) 4096 ltac:(lia)) as D.
      pose proof (Z.mod_pos_bound (Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size)) 4096 ltac:(lia)) as M.
      lia. }
    assert (Htop2 : (vdso_top (m_vmmaps mo0) < two_pow_64)%Z) by (rewrite Etop; unfold two_pow_64; lia).
    destruct (vdso_reserved_above _ _ _ _ Htop2 Hin) as [A1 _].
    pose proof (vdso_len_bounds (in_kernel inp)) as VL. rewrite Etop in A1.
    unfold elo. cbn [fst]. unfold mmap_base_min, page_size, PGSZ in *. lia. }
  assert (Hresv : incl (ld_resv (led_init (reservedZ segs))) (map wwZ (vm_reserved (m_vmmaps mo0)))).
  { intros x Hx. rewrite Eres, map_app. apply in_or_app. left. exact Hx. }
  assert (Hrt : resv_top mo0).
  { unfold resv_top. intros e Hin. rewrite Eres in Hin. apply in_app_or in Hin as [Hin|Hin].
    - left. pose proof (reserved_top_ge' _ _ Hin). unfold ehi. rewrite Esb. lia.
    - right. split; [exact Hin|]. rewrite Esb. exact (Hvhi e Hin). }
  assert (Hvi : forall e, In e (vdso_reserved (m_kernel mo0) (vdso_top (m_vmmaps mo0))) ->
                In e (vm_reserved (m_vmmaps mo0))).
  { intros e He. rewrite Eres. apply in_or_app. right. exact He. }
  assert (Hwr : forall e b l, In e (vm_reserved (m_vmmaps mo0)) ->
                (In (b, l) (ld_groups (led_init (reservedZ segs)))
                 \/ exists k, In (b, l, k) (ld_metas (led_init (reservedZ segs)))) ->
                b + mmap_len l <= elo e \/ ehi e <= b).
  { intros e b l _ [[]|[k []]]. }
  unfold mo0 in Hresv, Hrt, Hvi, Hwr.
  constructor; try exact Hresv; try exact Hrt; try exact Hvi; try exact Hwr;
    rewrite ?m_vmmaps_init_model, ?m_halted_init_model; cbn -[Z.pow Z.mul Z.add init_model].
  + exact (minv_init _ _ _ _ _ _ Hrdr Hvim).
  + reflexivity.
  + split; [intros e []| apply pwdisj_nil].
  + unfold PGSZ in *. unfold page_size in Hal. lia.
  + intros b l [].
  + intros b l k [].
  + apply List.NoDup_nil.
  + intros b l H. discriminate.
  + split; reflexivity.
  + exact Htop.
Qed.

Theorem QI_init : forall P segs brk0 mbase sp lim inp,
  valid_brk segs brk0 -> 0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling ->
  bv_unsigned sp - stack_max_size = alloc_ceiling ->
  (forall c, 0 <= P c) -> PHI P <= LBUDGET ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 -> KLIM + SMALLREQ <= lim ->
  mmap_base_min <= bv_unsigned mbase -> in_channel_reader inp = true -> valid_image inp ->
  QI [] P (ps_init (reservedZ segs)) (init_model (segments_reserved segs) brk0 mbase sp lim inp).
Proof.
  intros P segs brk0 mbase sp lim inp (Hlo & Hhi & Hal) Hpos Hceil Htop HP HPHI Hlow Hroom Hmb Hrdr Hvim. split; [| unfold R63X, zsum; cbn; lia].
  exists (minit 0 (reservedZ segs)), (led_init (reservedZ segs)), [], (fun _ => []).
  split; [reflexivity|]. split; [apply INVL_init; lia|]. split; [apply SINV_minit|]. split; [apply AQ_minit; exact HP|].
  split; [| split; [| apply Permutation_refl]].
  - exact (KL_init segs brk0 mbase sp lim inp _ (conj Hlo (conj Hhi Hal)) Hpos Hceil Htop Hlow Hmb Hrdr Hvim).
  - split.
    + unfold gm, BB. rewrite m_vmmaps_init_model. cbn. lia.
    +
      rewrite m_vmmaps_init_model. split; [intros e []|]. cbn [vm_limit vm_start_brk]. split; [exact Hroom| lia].
Qed.

End WithCeiling.
