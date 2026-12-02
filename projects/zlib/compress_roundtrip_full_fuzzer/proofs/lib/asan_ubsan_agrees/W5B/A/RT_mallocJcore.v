(* w5b-carry (          ): A/RT_mallocJcore.v, from W5A md5                                  *)
(*             ,                  , the MALLOC J twin's RT core (            ; MALLOC (B)); r1         from the
   machine's malloc (rta_mallocV's post at RTA, read at the J twin's predicate vm_grow mo0) to       's MRS r4c
   (W5D/JInstS f78c7f40: the charge clause chg_ok, per entry plus a sub-multiset of the positive entries) for the
   model's path:
   - [malloc_mrs_prim]: the primary path (the model takes no VM step): MRS mm mo0 gives MRS mm mo';
   - [malloc_mrs_sec]: the secondary path: the model's fresh grant at the machine's chunk (P, smsz n) passes lps's
     choose conditions at mm, and MRS holds for the model after it.
   Inputs: the entry ARTM_A, the end ARTM_A + MInv (both read off the posts' ASTA), vm_grow mo0 mo' (the twin's PMc),
   and the F2 tail (grant_ok, the chunk apart from every entry rt_maps, the chunk in rt_maps at the end).
   r1 against r0 (262ab76e, MRS r3): the charge_on helpers are gone (r4's chg_ok follows from vm_alloc's per-entry
   charge monotonicity directly, in RT_MRSgrant r4); jc_step proves r4's mg_step; the two theorems' statements are
   unchanged.
   r2 (          , the vm_grow REPLACE,           s2): RT_vmgrow r2's vm_grow has a third conjunct (vm_shkeep), so
   jc_step's intro pattern names it [_], and malloc_mrs_sec keeps HG whole (pose proof, jc_step .. HG); no statement
   changes. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.R_sizeclass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_fixed.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5AB.RT_MRSgrant.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. machine facts *)

Lemma jc_lit : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z H. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. exact H. Qed.

Lemma jc_A_bytes_nonneg : forall A, A_wf A -> 0 <= A_bytes A.
Proof.
  intros A W. induction A as [|iv r IH]; cbn [A_bytes]; [lia|].
  inversion W as [|x l Hx Hr]; subst. destruct Hx as (Hle & _). specialize (IH Hr). lia.
Qed.

Lemma jc_charge_eager : forall m, vm_charge m = eager_used m.
Proof. reflexivity. Qed.

Lemma jc_step : forall mo mo', vm_grow mo mo' -> mg_step mo mo'.
Proof.
  intros mo mo' ((E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12) & ((l & L & _) & C) & _).
  unfold mg_step. repeat (split; [assumption|]).
  split; [exists l; exact L|]. intros e He. exact (C e He).
Qed.

Lemma jc_vpos_in_rt : forall Σ mo e, ARTM_A Σ mo -> In e (vm_maps (m_vmmaps mo)) -> 0 < bv_unsigned (snd e) ->
  In e (rt_maps Σ).
Proof.
  intros Σ mo e (PM & _) Hin Hp. apply (Permutation_in _ PM). apply filter_In. split; [exact Hin|].
  unfold vpos. apply Z.ltb_lt. exact Hp.
Qed.

Lemma jc_alloc_top : forall Σ mo, ARTM_A Σ mo -> alloc_top (m_vmmaps mo) = l_ACEIL (lay Σ).
Proof.
  intros Σ mo (_ & _ & _ & _ & (_ & _ & _ & ESP & _)). unfold alloc_top, l_ACEIL, STACK_WIN, stack_max_size.
  rewrite ESP. reflexivity.
Qed.

Lemma jc_smsz_ge : forall n, 64512 < n -> n + 4096 <= smsz n.
Proof.
  intros n Hn. unfold smsz, needed, rz_size, rz_log, rounded, pg_up.
  repeat match goal with |- context [n <=? ?c] => destruct (Z.leb_spec n c); [lia|] end.
  rewrite (Z.max_l n 1) by lia. rewrite (Z.max_l n 8) by lia.
  change (16 * 2 ^ 7) with 2048.
  pose proof (Z.div_mod (n + 7) 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (n + 7) 8 ltac:(lia)) as M1.
  remember ((n + 7) / 8) as q eqn:Eq. remember ((n + 7) mod 8) as r eqn:Er.
  pose proof (Z.div_mod (8 * q + 2048 + 2048 + 4095) 4096 ltac:(lia)) as D2.
  pose proof (Z.mod_pos_bound (8 * q + 2048 + 2048 + 4095) 4096 ltac:(lia)) as M2.
  remember ((8 * q + 2048 + 2048 + 4095) / 4096) as q2 eqn:Eq2.
  remember ((8 * q + 2048 + 2048 + 4095) mod 4096) as r2 eqn:Er2.
  clear Eq Er Eq2 Er2. lia.
Qed.


(** ** r6 (MRS r5's SH1 / SH2): the two machine-side facts mg_MRS(_keep) take *)
Lemma jc_shf : forall Σ mo, ARTM_A Σ mo -> forall a n : word, shadow_map (a, n) ->
  region_free (vm_noaccess (m_vmmaps mo)) a n = true.
Proof.
  intros Σ mo HA a n Hs. pose proof HA as (_ & _ & _ & _ & (_ & _ & _ & _ & _ & SL & _ & NP & _)).
  unfold shadow_map in Hs. cbn zeta in Hs. cbn [fst snd] in Hs. destruct Hs as (Hpos & Hrng).
  apply region_free_intro. intros b s Hin.
  pose proof (proj1 (Forall_forall _ _) NP (b, s) Hin) as Hs0. cbn [snd] in Hs0.
  destruct (iv_overlap a n b s) eqn:E; [|reflexivity]. exfalso.
  unfold iv_overlap in E. apply andb_prop in E as [E1 E2]. apply Z.ltb_lt in E1, E2.
  pose proof (bv_unsigned_in_range 64 a) as Ra. pose proof (bv_unsigned_in_range 64 b) as Rb.
  unfold bv_modulus in Ra, Rb.
  set (z := Z.max (bv_unsigned a) (bv_unsigned b)).
  assert (Hz : bv_unsigned (Z_to_bv 64 z) = z) by (apply jc_lit; unfold z; lia).
  assert (Hsh : shreg (bv_unsigned (Z_to_bv 64 z))).
  { rewrite Hz. unfold shreg, z. unfold K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5A.A.Layout.K_LOW_SHADOW_lo, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5A.A.Layout.K_LOW_SHADOW_hi, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5A.A.Layout.K_HIGH_SHADOW_lo, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5A.A.Layout.K_HIGH_SHADOW_hi in *.
    destruct Hrng as [(R1 & R2)|(R1 & R2)]; [left | right]; lia. }
  destruct (SL _ Hsh) as (_ & Hc). rewrite Hz in Hc.
  unfold BackingAlgebra.covered in Hc.
  assert (Ht : existsb (fun c => BackingAlgebra.in_iv c z) (vm_noaccess (m_vmmaps mo)) = true).
  { apply existsb_exists. exists (b, s). split; [exact Hin|].
    unfold BackingAlgebra.in_iv, BackingAlgebra.in_rng, BackingAlgebra.B, BackingAlgebra.S. cbn [fst snd].
    apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; unfold z; lia. }
  rewrite Ht in Hc. discriminate.
Qed.

Lemma jc_shk : forall Σ Σ' mo mo', ARTM_A Σ mo -> ARTM_A Σ' mo' -> lay Σ' = lay Σ -> sec_wf Σ' ->
  forall e, In e (vm_maps (m_vmmaps mo')) -> shadow_map e -> In e (vm_maps (m_vmmaps mo)).
Proof.
  intros Σ Σ' mo mo' HA HA' EL HSW e He Hs.
  pose proof Hs as Hs'. unfold shadow_map in Hs'. cbn zeta in Hs'. destruct Hs' as (Hpos & Hrng).
  pose proof (jc_vpos_in_rt Σ' mo' e HA' He Hpos) as Hr.
  unfold rt_maps in Hr. apply in_app_or in Hr as [Hr|Hr].
  - exfalso. apply in_map_iff in Hr as (s & Es & Hs2). apply in_rev in Hs2.
    destruct HSW as (_ & _ & _ & SF & _). rewrite Forall_forall in SF.
    pose proof (SF s Hs2) as ((N1 & _) & (G0 & _ & G2 & G3 & _) & _).
    pose proof HA' as (_ & _ & _ & _ & (_ & _ & _ & ESP & _)).
    pose proof (bv_unsigned_in_range 64 (vm_init_sp (m_vmmaps mo'))) as RSP. unfold bv_modulus in RSP.
    pose proof (RT_state.smsz_pos (s_n s) ltac:(lia)) as SP.
    assert (HB : s_mb s + smsz (s_n s) < 2 ^ 64) by (unfold l_ACEIL, STACK_WIN in G2; lia).
    subst e. unfold secmap in Hpos, Hrng. cbn [fst snd] in Hpos, Hrng.
    assert (EB : bv_unsigned (Z_to_bv 64 (s_mb s)) = s_mb s) by (apply jc_lit; lia).
    assert (EK : bv_unsigned (Z_to_bv 64 (smsz (s_n s))) = smsz (s_n s)) by (apply jc_lit; lia).
    rewrite ?EB, ?EK in Hpos; rewrite ?EB, ?EK in Hrng.
    pose proof (eq_refl : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_LOW_SHADOW_lo = 2147446784) as Q5.
    pose proof (eq_refl : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_LOW_SHADOW_hi = 2415882240) as Q6.
    pose proof (eq_refl : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_HIGH_SHADOW_lo = 2201439137792) as Q7.
    pose proof (eq_refl : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_HIGH_SHADOW_hi = 17594333495296) as Q8. pose proof (eq_refl : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5A.A.Layout.K_LOW_SHADOW_lo = 2147446784) as Q5a. pose proof (eq_refl : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5A.A.Layout.K_LOW_SHADOW_hi = 2415882240) as Q6a. pose proof (eq_refl : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5A.A.Layout.K_HIGH_SHADOW_lo = 2201439137792) as Q7a. pose proof (eq_refl : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5A.A.Layout.K_HIGH_SHADOW_hi = 17594333495296) as Q8a.
    destruct G3 as [G3|G3]; destruct Hrng as [(R1 & R2)|(R1 & R2)]; lia.
  - rewrite EL in Hr. pose proof HA as (PM & _).
    assert (Hr0 : In e (rt_maps Σ)) by (unfold rt_maps; apply in_or_app; right; exact Hr).
    apply (Permutation_in _ (Permutation_sym PM)) in Hr0. apply filter_In in Hr0 as (Hin & _). exact Hin.
Qed.

(** the machine's chunk, absent at entry *)
Lemma jc_chunk_new : forall Σ mo0 P k, ARTM_A Σ mo0 -> 0 < k -> 0 <= P -> P + k < 2 ^ 64 ->
  Forall (fun e => apart P k (bv_unsigned (fst e)) (bv_unsigned (snd e))) (rt_maps Σ) ->
  ~ In (Z_to_bv 64 P, Z_to_bv 64 k) (vm_maps (m_vmmaps mo0)).
Proof.
  intros Σ mo0 P k HA Hk HP HB AP Hin.
  assert (EP : bv_unsigned (Z_to_bv 64 P) = P) by (apply jc_lit; lia).
  assert (EK : bv_unsigned (Z_to_bv 64 k) = k) by (apply jc_lit; lia).
  pose proof (jc_vpos_in_rt Σ mo0 _ HA Hin ltac:(cbn [snd]; lia)) as Hr.
  rewrite Forall_forall in AP. specialize (AP _ Hr). cbn [fst snd] in AP. rewrite EP, EK in AP.
  unfold apart in AP. lia.
Qed.

(** the machine's chunk is free at the entry model: reservations below it, positive entries apart (the tail), and
    zero-size entries apart by the END model's pairwise apartness (they are kept, and the chunk is there) *)
Lemma jc_free_mo0 : forall Σ Σ' mo0 mo' P k,
  ARTM_A Σ mo0 -> ARTM_A Σ' mo' -> incl (vm_maps (m_vmmaps mo0)) (vm_maps (m_vmmaps mo')) ->
  vm_reserved (m_vmmaps mo') = vm_reserved (m_vmmaps mo0) ->
  SEGTOP_A <= P -> 0 < k -> P + k < 2 ^ 64 ->
  Forall (fun e => apart P k (bv_unsigned (fst e)) (bv_unsigned (snd e))) (rt_maps Σ) ->
  In (Z_to_bv 64 P, Z_to_bv 64 k) (vm_maps (m_vmmaps mo')) ->
  region_free (vm_reserved (m_vmmaps mo0) ++ vm_maps (m_vmmaps mo0)) (Z_to_bv 64 P) (Z_to_bv 64 k) = true.
Proof.
  intros Σ Σ' mo0 mo' P k HA HA' INC ERS HS Hk HB AP HC.
  assert (EP : bv_unsigned (Z_to_bv 64 P) = P) by (apply jc_lit; unfold SEGTOP_A in HS; lia).
  assert (EK : bv_unsigned (Z_to_bv 64 k) = k) by (apply jc_lit; unfold SEGTOP_A in HS; lia).
  pose proof HA' as (_ & _ & _ & _ & (_ & _ & APART & _ & _ & _ & _ & _ & MRA & _)).
  apply region_free_intro. intros b s Hin. apply in_app_or in Hin as [Hin|Hin].
  - (*         (    item 3): the reserved ledger is the END model's (ERS), and the chunk, an entry of the end model,
       is apart from all of it by maps_res_apart (ARTM1) *)
    rewrite <- ERS in Hin.
    pose proof (proj1 (Forall_forall _ _) MRA _ HC) as (_ & FA).
    exact (region_free_In _ _ _ b s (res_free_in_map _ (Z_to_bv 64 P, Z_to_bv 64 k) (Z_to_bv 64 P) (Z_to_bv 64 k) FA
                                      ltac:(cbn [fst]; lia) ltac:(cbn [fst snd]; lia)) Hin).
  - pose proof (bv_unsigned_in_range 64 s) as Rs.
    unfold iv_overlap. rewrite EP, EK.
    destruct (Z.eq_dec (bv_unsigned s) 0) as [S0|S0].
    + destruct (ForallOrdPairs_In APART _ _ (INC _ Hin) HC) as [E|[A1|A1]].
      * injection E as _ E2. rewrite E2, EK in S0. lia.
      * unfold iv_apart in A1. cbn [fst snd] in A1. rewrite EP, EK in A1.
        apply andb_false_iff. destruct A1 as [A1|A1]; [left; apply Z.ltb_ge; lia | right; apply Z.ltb_ge; lia].
      * unfold iv_apart in A1. cbn [fst snd] in A1. rewrite EP, EK in A1.
        apply andb_false_iff. destruct A1 as [A1|A1]; [right; apply Z.ltb_ge; lia | left; apply Z.ltb_ge; lia].
    + pose proof (jc_vpos_in_rt Σ mo0 _ HA Hin ltac:(cbn [snd]; lia)) as Hr.
      rewrite Forall_forall in AP. specialize (AP _ Hr). cbn [fst snd] in AP. unfold apart in AP.
      apply andb_false_iff. destruct AP as [A1|A1]; [right; apply Z.ltb_ge; lia | left; apply Z.ltb_ge; lia].
Qed.

(** ** 2. the two paths *)

Lemma malloc_mrs_prim : forall (Σ Σ' : rtsA) mm mo0 mo', MRS mm mo0 -> ARTM_A Σ mo0 -> ARTM_A Σ' mo' ->
  lay Σ' = lay Σ -> sec_wf Σ' -> vm_grow mo0 mo' -> MRS mm mo'.
Proof.
  intros Σ Σ' mm mo0 mo' HM HA HA' EL HSW HG.
  exact (mg_MRS_keep mm mo0 mo' HM (jc_step _ _ HG) (jc_shk Σ Σ' mo0 mo' HA HA' EL HSW) (jc_shf Σ mo0 HA)).
Qed.

Lemma malloc_mrs_sec : forall (Σ Σ' : rtsA) (mo0 mo' mm : Model) (n P : Z),
  MRS mm mo0 -> ARTM_A Σ mo0 -> ARTM_A Σ' mo' -> MInv (rtA_allow Σ') mo' -> A_wf (rtA_allow Σ') ->
  lay Σ' = lay Σ -> sec_wf Σ' ->
  vm_grow mo0 mo' -> 64512 < n -> grant_ok (lay Σ) P (smsz n) ->
  Forall (fun e => apart P (smsz n) (bv_unsigned (fst e)) (bv_unsigned (snd e))) (rt_maps Σ) ->
  In (Z_to_bv 64 P, Z_to_bv 64 (smsz n)) (rt_maps Σ') ->
  bv_unsigned (Z_to_bv 64 P) mod page_size = 0 /\ 0 < bv_unsigned (Z_to_bv 64 P)
  /\ bv_unsigned (Z_to_bv 64 P) + smsz n <= alloc_top (m_vmmaps mm)
  /\ region_free (vm_reserved (m_vmmaps mm) ++ vm_maps (m_vmmaps mm)) (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) = true
  /\ (forall flags, mmap_noreserve_backed_ok flags mm (smsz n) = true)
  /\ MRS (mg_model (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) mm) mo'.
Proof.
  intros Σ Σ' mo0 mo' mm n P HM HA HA' MI AW EL HSW HG Hn GO AP IN.
  pose proof (jc_smsz_ge n Hn) as SG.
  pose proof (jc_alloc_top Σ mo0 HA) as AT.
  pose proof HA as (_ & _ & _ & _ & (_ & _ & _ & ESP & _)).
  assert (RSP : 0 <= bv_unsigned (vm_init_sp (m_vmmaps mo0)) < 2 ^ 64) by exact (bv_unsigned_in_range _ _).
  destruct GO as (G0 & G1 & G2 & _ & G4).
  assert (G4' : SEGTOP_A <= P) by (destruct G4 as [G4|G4]; [unfold SEGTOP_A in *; lia | exact G4]).
  assert (HB : P + smsz n < 2 ^ 64) by (unfold l_ACEIL, STACK_WIN in G2; lia).
  assert (EP : bv_unsigned (Z_to_bv 64 P) = P) by (apply jc_lit; lia).
  assert (EK : bv_unsigned (Z_to_bv 64 (smsz n)) = smsz n) by (apply jc_lit; lia).
  pose proof (artm_in_maps Σ' mo' _ HA' IN) as INm.
  pose proof (jc_chunk_new Σ mo0 P (smsz n) HA ltac:(lia) ltac:(lia) HB AP) as NEW.
  pose proof HG as (HF & HAl & _).
  pose proof HAl as ((l & L & _) & _).
  assert (INC : incl (vm_maps (m_vmmaps mo0)) (vm_maps (m_vmmaps mo'))).
  { intros e He. rewrite L. apply in_or_app. right. exact He. }
  pose proof (jc_step mo0 mo' HG) as STEP0. pose proof STEP0 as (_ & _ & _ & _ & _ & _ & ERS & _).
  pose proof (jc_free_mo0 Σ Σ' mo0 mo' P (smsz n) HA HA' INC ERS G4' ltac:(lia) HB AP INm) as FREE0.
  (* the end charge: the new chunk is charged its size, and nothing old lost charge *)
  pose proof HAl as ((l2 & L2 & N2) & C2).
  assert (Hl : In (Z_to_bv 64 P, Z_to_bv 64 (smsz n)) l2).
  { rewrite L2 in INm. apply in_app_or in INm as [X|X]; [exact X | contradiction]. }
  pose proof (eager_grow mo0 mo' l2 _ L2 C2 Hl) as EG. pose proof (N2 _ Hl) as NC. cbn [snd] in NC. rewrite EK in NC.
  pose proof (minv_budget _ _ MI) as BU. pose proof (jc_A_bytes_nonneg _ AW) as AB.
  pose proof (jc_step mo0 mo' HG) as STEP.
  pose proof STEP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ELIM & _).
  split; [rewrite EP; unfold page_size; exact G1|].
  split; [rewrite EP; exact G0|].
  split; [rewrite EP; apply (mg_alloc_top_mm mm mo0); [exact HM | rewrite AT; exact G2]|].
  split; [exact (mg_free_mm mm mo0 _ _ HM FREE0)|].
  split.
  { intros flags. apply (mg_backed_mm mm mo0 mo' flags (smsz n) HM); [| | exact ELIM].
    - rewrite !jc_charge_eager. lia.
    - rewrite jc_charge_eager. lia. }
  exact (mg_MRS mm mo0 mo' _ _ HM STEP INm NEW (N2 _ Hl) (jc_shk Σ Σ' mo0 mo' HA HA' EL HSW) (jc_shf Σ mo0 HA)
           ltac:(rewrite EK; lia)).
Qed.
