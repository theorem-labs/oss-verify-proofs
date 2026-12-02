(* SPDX-License-Identifier: MIT *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_prim_defs R_glue_defs R_m2s R_setshadow RT_state RT_rep RT_trans RT_facts0 RT_sep RT_frame RT_malart RT_freelift RT_setshadow D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import R_alloca ArtSS I_rtaGz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Definition e_apoison : Z := 0x424dc.
Definition e_aunpoison : Z := 0x42608.

Definition apois_P (A S : Z) : Z := 8 * ((A + S) / 8).
Definition apois_R (A S : Z) : Z := 32 * ((A + S + 31) / 32).
Definition apois_n (A S : Z) : nat := Z.to_nat ((apois_R A S - apois_P A S) / 8).
Definition apois_vsh (A S c : Z) : list byte :=
  repeat (Z_to_bv 8 0xca) 4 ++ zrun ((apois_P A S - A) / 8) ++ pbytes ((A + S) mod 8) (apois_n A S)
  ++ repeat (Z_to_bv 8 0xcb) 4 ++ zrun ((c - (apois_R A S + 32)) / 8).

(* the shadow above the ceiling after unpoison(T, B): the bytes below shad B are zero now, and so are any leading
   bytes after them *)
Fixpoint dropz (v : list byte) : list byte :=
  match v with [] => [] | b :: v' => if Z.eqb (bv_unsigned b) 0 then dropz v' else v end.
Definition aunpois_vsh (B c : Z) (v : list byte) : list byte := dropz (skipn (Z.to_nat ((B - c) / 8)) v).

Section Alloca.
Variable RT : rt_sig.

Definition alloca_poison_contract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (A S lo : Z),
  mat_stable PMc -> a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 S ->
  A mod 32 = 0 -> 0 <= S -> bv_unsigned sp <= A - 32 -> apois_R A S + 32 <= rt_ceil RT Σ -> apois_R A S + 32 < 2 ^ 47 ->
  ART RT Σ m -> mem_inv bsegs m -> call_ok RT Σ m sp lo ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_apoison m)))
    (fun cf => exists Σ' : rts RT,
       rt_vsh RT Σ' = apois_vsh A S (rt_ceil RT Σ) ++ rt_vsh RT Σ
       /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ' = rt_credit RT Σ /\ rt_allow RT Σ' = rt_allow RT Σ
       /\ ASTA RT Σ' PMc (fun ms => exists v m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms
              /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m') cf).

Definition allocas_unpoison_contract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (T B lo : Z),
  mat_stable PMc -> a0 = Z_to_bv 64 T -> a1 = Z_to_bv 64 B ->
  T mod 8 = 0 -> B mod 8 = 0 -> lo <= T -> T <= B -> B < 2 ^ 47 -> T <= rt_ceil RT Σ ->
  ART RT Σ m -> mem_inv bsegs m -> call_ok RT Σ m sp lo ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_aunpoison m)))
    (fun cf => exists Σ' : rts RT,
       rt_vsh RT Σ' = aunpois_vsh B (rt_ceil RT Σ) (rt_vsh RT Σ)
       /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ' = rt_credit RT Σ /\ rt_allow RT Σ' = rt_allow RT Σ
       /\ ASTA RT Σ' PMc (fun ms => exists v m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms
              /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m') cf).

End Alloca.

(* ---- shadow facts from ART ---- *)

Lemma zrun_app : forall a b, 0 <= a -> 0 <= b -> zrun (a + b) = zrun a ++ zrun b.
Proof. intros a b Ha Hb. unfold zrun. rewrite Z2Nat.inj_add by lia. apply repeat_app. Qed.

Lemma zrun_len : forall k, 0 <= k -> Z.of_nat (length (zrun k)) = k.
Proof. intros k Hk. unfold zrun. rewrite repeat_length. lia. Qed.


Lemma bytes_at_cat : forall (m : mem) a l1 l2 b, bytes_at bsegs m a l1 -> b = a + Z.of_nat (length l1) ->
  bytes_at bsegs m b l2 -> bytes_at bsegs m a (l1 ++ l2).
Proof. intros m a l1 l2 b H1 -> H2. apply bytes_at_app. split; assumption. Qed.

Lemma rw_cells_CB_bytes : forall (m : mem) a n bs, rw_cells bsegs m a [CB n bs] -> bytes_at bsegs m a bs.
Proof. intros m a n bs ((_ & B) & _). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. Qed.

Lemma rw_cells_CB_of : forall (m : mem) a bs, bytes_at bsegs m a bs -> stk bsegs m a (a + Z.of_nat (length bs)) ->
  rw_cells bsegs m a [CB (length bs) bs].
Proof.
  intros m a bs B S. split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact (stk_wr_at' m a _ S).
Qed.

Section Shadow.
Variables (Σ : rtsA) (m : mem).
Hypothesis HA : ART_A Σ m.
#[local] Notation L := (lay Σ).

Lemma ss_aceil8 : l_ACEIL L mod 8 = 0.
Proof.
  pose proof (rta_sp0 Σ m HA) as (_ & X3). unfold l_ACEIL, rtA_sp0, STACK_WIN in *. Z.div_mod_to_equations. lia.
Qed.

Lemma ss_ceil8 : l_ceil L mod 8 = 0.
Proof. unfold l_ceil. change (2 ^ 47) with 140737488355328. Z.div_mod_to_equations. lia. Qed.

Lemma ss_bounds : l_ACEIL L <= l_ceil L /\ l_ceil L <= 2 ^ 47 /\ 2 * SHB <= l_ACEIL L.
Proof.
  destruct (ART_shadow Σ m HA) as ((BC & _) & _). pose proof (rta_sp0 Σ m HA) as ((X1 & X2) & _).
  split; [exact BC|]. split; [unfold l_ceil; lia|]. unfold l_ACEIL, rtA_sp0, sp_window_lo, STACK_WIN, SHB in *. lia.
Qed.

(* the zero shadow between the stack window's floor and the ceiling *)
Lemma ss_zero_at : forall x y, l_ACEIL L <= x -> x <= y -> y <= l_ceil L -> x mod 8 = 0 -> y mod 8 = 0 ->
  bytes_at bsegs m (shad x) (zrun ((y - x) / 8)).
Proof.
  intros x y H1 H2 H3 Mx My. destruct (ART_shadow Σ m HA) as ((BC & B) & _).
  pose proof ss_aceil8 as MA. pose proof ss_ceil8 as MC.
  apply (bytes_at_app bsegs) in B. destruct B as (BZ & _).
  replace ((l_ceil L - l_ACEIL L) / 8) with ((x - l_ACEIL L) / 8 + ((y - x) / 8 + (l_ceil L - y) / 8)) in BZ
    by (Z.div_mod_to_equations; lia).
  rewrite !zrun_app in BZ by (Z.div_mod_to_equations; lia).
  apply (bytes_at_app bsegs) in BZ. destruct BZ as (_ & BZ). apply (bytes_at_app bsegs) in BZ. destruct BZ as (BZ & _).
  rewrite zrun_len in BZ by (Z.div_mod_to_equations; lia).
  replace (shad (l_ACEIL L) + (x - l_ACEIL L) / 8) with (shad x) in BZ by (unfold shad; Z.div_mod_to_equations; lia).
  exact BZ.
Qed.

(* the shadow above the ceiling *)
Lemma ss_vsh_at : bytes_at bsegs m (shad (l_ceil L)) (l_vsh L).
Proof.
  destruct (ART_shadow Σ m HA) as ((BC & B) & _). pose proof ss_aceil8 as MA. pose proof ss_ceil8 as MC.
  apply (bytes_at_app bsegs) in B. destruct B as (_ & B).
  rewrite zrun_len in B by (Z.div_mod_to_equations; lia).
  replace (shad (l_ACEIL L) + (l_ceil L - l_ACEIL L) / 8) with (shad (l_ceil L)) in B by (unfold shad; Z.div_mod_to_equations; lia).
  exact B.
Qed.

(* the stack's shadow is writable *)
Lemma ss_stk : forall x y, l_ACEIL L <= x -> y <= 2 ^ 47 -> stk bsegs m (shad x) (shad y).
Proof.
  intros x y H1 H2. destruct (ART_shadow Σ m HA) as (_ & S1 & _).
  apply (stk_sub m _ _ _ _ S1); unfold shad; [apply Z.add_le_mono_r, Z.div_le_mono; lia | apply Z.add_le_mono_r, Z.div_le_mono; lia].
Qed.

Lemma ss_zero_cells : forall x y, l_ACEIL L <= x -> x <= y -> y <= l_ceil L -> x mod 8 = 0 -> y mod 8 = 0 ->
  rw_cells bsegs m (shad x) [CB (Z.to_nat ((y - x) / 8)) (zrun ((y - x) / 8))].
Proof.
  intros x y H1 H2 H3 Mx My. pose proof ss_bounds as (_ & BH & _).
  replace (Z.to_nat ((y - x) / 8)) with (length (zrun ((y - x) / 8))) by (unfold zrun; apply repeat_length).
  apply rw_cells_CB_of; [exact (ss_zero_at x y H1 H2 H3 Mx My)|].
  rewrite zrun_len by (Z.div_mod_to_equations; lia).
  replace (shad x + (y - x) / 8) with (shad y) by (unfold shad; Z.div_mod_to_equations; lia).
  apply ss_stk; lia.
Qed.

End Shadow.

(* ---- a write set in the stack below sp or in the stack's shadow keeps the client's memory ---- *)

Lemma far_outside_pt : forall L W x, far L W -> 2 * SHB <= l_ACEIL L ->
  x < shad (l_ACEIL L) \/ (K_HIGH_SHADOW_hi <= x /\ x < l_ACEIL L) -> outside W x.
Proof.
  intros L W x HF HS H. pose proof (far_dsj L W x 1 HF HS ltac:(destruct H as [H|[H1 H2]]; [left; lia | right; lia])) as D.
  clear HF H. induction W as [|[lo hi] W' IH]; cbn in *; [exact I|]. destruct D as (D1 & D2). split; [lia | exact (IH D2)].
Qed.

Lemma below_sp_outside : forall W x, Forall (fun iv => snd iv <= x) W -> outside W x.
Proof.
  intros W x HW. induction HW as [|[lo hi] W' H HW' IH]; cbn in *; [exact I|]. split; [lia | exact IH].
Qed.

Lemma rt_pres_far : forall Σ m W (m' : mem) sp, ART_A Σ m -> far (lay Σ) W -> Forall (fun iv => snd iv <= sp) W ->
  munch W m m' -> rt_pres (live Σ) (frames Σ) sp m m'.
Proof.
  intros Σ m W m' sp HA HF HS MU a Ha. apply MU.
  pose proof (ss_bounds Σ m HA) as (_ & _ & HB).
  set (x := bv_unsigned a) in *.
  assert (G : forall b gn, grant_ok (lay Σ) b gn -> b <= x < b + gn -> outside W x).
  { intros b gn (_ & _ & G3 & G4 & _) Hx. apply (far_outside_pt _ _ _ HF HB).
    destruct G4 as [G4|G4]; [left; unfold shad, K_LOW_SHADOW_lo, SHB in *; Z.div_mod_to_equations; lia | right; lia]. }
  destruct Ha as [Ha|[Ha|[Ha|[Ha|Ha]]]].
  - apply below_sp_outside. apply Forall_forall. intros iv Hiv.
    pose proof (proj1 (Forall_forall _ _) HS iv Hiv) as X. cbv beta in X |- *. unfold x. lia.
  - apply (far_outside_pt _ _ _ HF HB). left. destruct Ha as ((lo & hi & Hin & Hx) & _). unfold CLIENT_STATIC in Hin.
    unfold shad, SHB in *. repeat (destruct Hin as [E|Hin]; [injection E as <- <-; Z.div_mod_to_equations; lia|]); destruct Hin.
  - destruct Ha as (p & n & Hin & Hx). destruct (geo_live Σ m HA p n Hin) as [(c & i & Hc & Hn & -> & H1 & H2 & H3 & H4 & H5)|(s & Hs & Hq & En & -> & H1 & H2)].
    + pose proof (geo_grant Σ m HA (l_PRB (lay Σ)) 0x2000011000 ltac:(unfold startup_grants; left; reflexivity)) as GP.
      pose proof (geo_prb Σ m HA) as (P1 & P2 & _). apply (G _ _ GP). unfold rb, kUserCap in *. assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
    + destruct (In_nth_error _ _ Hs) as (k & Hk). destruct (map_geo Σ m HA k s Hk) as (_ & G0 & _).
      apply (G _ _ G0). unfold s_ubeg in *. subst n. lia.
  - destruct Ha as (f & k & Hin & Hx). destruct (sep_frame Σ m HA f k Hin) as (X1 & X2 & _).
    pose proof (geo_grant Σ m HA (l_FSB (lay Σ)) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as GF.
    apply (G _ _ GF). lia.
  - destruct Ha as (f & k & Hin & Hx). destruct (sep_frame Σ m HA f k Hin) as (X1 & X2 & _).
    pose proof (geo_grant Σ m HA (l_FSB (lay Σ)) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (_ & _ & G3 & _).
    apply (far_outside_pt _ _ _ HF HB). left.
    assert (shad (f + fs_size k) <= shad (l_ACEIL (lay Σ))) by (unfold shad; apply Z.add_le_mono_r, Z.div_le_mono; lia). lia.
Qed.

Lemma shad_add_div : forall x y, x mod 8 = 0 -> y mod 8 = 0 -> x <= y -> shad x + (y - x) / 8 = shad y.
Proof. intros x y Hx Hy Hxy. unfold shad. Z.div_mod_to_equations. lia. Qed.

Lemma pbytes_len : forall e n, length (pbytes e n) = n.
Proof. intros e [|n]; cbn; [reflexivity| rewrite repeat_length; reflexivity]. Qed.

(* ---- the RTA instance of the poison contract ---- *)

Theorem rta_alloca_poison : alloca_poison_contract RTA.
Proof.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m A S lo
    MST Ha0 Ha1 A32 S0 SPA RC RH ART0 MI0 CALL T cf Hc Hk.
  change (rt_ceil RTA Σ) with (l_ceil (lay Σ)) in *.
  change (ART RTA Σ m) with (ART_A Σ m) in ART0.
  destruct CALL as (ST & LOW & LOR & SPT & SPA').
  change (rt_sp0 RTA Σ) with (rtA_sp0 Σ) in LOW.
  pose proof (ss_bounds Σ m ART0) as (BC & BH & HSHB).
  pose proof (ss_aceil8 Σ m ART0) as MA. pose proof (ss_ceil8 Σ) as MC.
  pose proof (rta_sp0 Σ m ART0) as ((X1 & X2) & X3).
  set (usp := bv_unsigned sp) in *.
  assert (HLO : l_ACEIL (lay Σ) <= lo) by (unfold l_ACEIL; unfold rtA_sp0 in LOW; lia).
  unfold RT_STACK, USTACK_TOP in *.
  assert (HP : A <= apois_P A S <= A + S /\ apois_P A S mod 8 = 0 /\ A + S < apois_P A S + 8)
    by (unfold apois_P; Z.div_mod_to_equations; lia).
  assert (HR : A + S <= apois_R A S < A + S + 32 /\ apois_R A S mod 32 = 0) by (unfold apois_R; Z.div_mod_to_equations; lia).
  assert (HPR : apois_P A S <= apois_R A S /\ apois_R A S - apois_P A S <= 32 /\ (apois_R A S - apois_P A S) mod 8 = 0)
    by (Z.div_mod_to_equations; lia).
  (* the shadow cells the walk writes, zero before *)
  pose proof (ss_zero_cells Σ m ART0 (A - 32) A ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)
                ltac:(Z.div_mod_to_equations; lia)) as LZ.
  pose proof (ss_zero_cells Σ m ART0 (apois_P A S) (apois_R A S) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(Z.div_mod_to_equations; lia)) as PZ.
  pose proof (ss_zero_cells Σ m ART0 (apois_R A S) (apois_R A S + 32) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia)) as RZ.
  replace (A - (A - 32)) with 32 in LZ by lia. replace (apois_R A S + 32 - apois_R A S) with 32 in RZ by lia.
  change (32 / 8) with 4 in LZ, RZ. change (Z.to_nat 4) with 4%nat in LZ, RZ.
  pose proof (ART_consts Σ m ART0) as (_ & _ & _ & _ & _ & _ & _ & ICR). unfold icells_rep in ICR.
  assert (APC : apois_cells m) by (unfold apois_cells; split; tauto).
  pose proof (apoison_spec ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m A S lo
                _ _ _ Ha0 Ha1 A32 ltac:(unfold kHighShadowEnd, l_ACEIL, rtA_sp0, sp_window_lo, STACK_WIN in *; lia) S0
                ltac:(unfold kHighMemEnd; lia) ST ltac:(lia) ltac:(unfold kHighShadowEnd, l_ACEIL, rtA_sp0, sp_window_lo, STACK_WIN in *; lia)
                ltac:(lia) LZ PZ RZ (rta_setshadow_cells Σ m ART0) (rta_m2s Σ m ART0) APC MI0) as W1.
  lazymatch type of W1 with evt bsegs ?Q ?X => assert (W1' : forall ms, eq X ms -> evt bsegs Q ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes bsegs _ _ _ cf (ast_evt bsegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1') Hc).
  intros c1 Hc1. apply Hk.
  set (c := l_ceil (lay Σ)) in *.
  set (v := apois_vsh A S c ++ l_vsh (lay Σ)).
  exists (set_vsh Σ v).
  split; [reflexivity|]. do 5 (split; [reflexivity|]).
  unfold ASTA. eapply AST_conseq; [exact Hc1 | | intros mo (HM & HPm); split; [exact HM | exact HPm]].
  intros ms (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & ST' & Q1 & Q2 & Q3).
  exists a0', m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F; reflexivity|].
  set (P := apois_P A S) in *. set (R := apois_R A S) in *. set (n := apois_n A S) in *.
  assert (MU' : munch [(usp - 64, usp); (shad (A - 32), shad (A - 32) + 4); (shad P, shad P + Z.of_nat n); (shad R, shad R + 4)] m m')
    by exact MU.
  assert (Q2' : rw_cells bsegs m' (shad P) [CB n (pbytes ((A + S) mod 8) n)]) by exact Q2.
  assert (Q3' : rw_cells bsegs m' (shad R) [CB 4 (repeat (Z_to_bv 8 0xcb) 4)]) by exact Q3.
  clear MU Q2 Q3. rename MU' into MU. rename Q2' into Q2. rename Q3' into Q3.
  assert (Nn : Z.of_nat n = (R - P) / 8)
    by (unfold n, apois_n; rewrite Z2Nat.id by (apply Z.div_pos; lia); reflexivity).
  (* the footprint: the frame below sp, three runs of the stack's shadow *)
  assert (SHM : forall x y, x <= y -> shad x <= shad y) by (intros x y Hxy; unfold shad; apply Z.add_le_mono_r, Z.div_le_mono; lia).
  assert (SHT : shad (2 ^ 47) = K_HIGH_SHADOW_hi) by reflexivity.
  assert (SHL : forall x, 2 * SHB <= x -> shad x <= x - 64) by (intros x Hx; unfold shad, SHB in *; Z.div_mod_to_equations; lia).
  assert (E4 : shad (A - 32) + 4 = shad A) by (unfold shad; Z.div_mod_to_equations; lia).
  assert (EPn : shad P + Z.of_nat n = shad R) by (rewrite Nn; unfold shad; Z.div_mod_to_equations; lia).
  assert (ER4 : shad R + 4 = shad (R + 32)) by (unfold shad; Z.div_mod_to_equations; lia).
  pose proof (SHM (A - 32) P ltac:(lia)) as S1. pose proof (SHM A P ltac:(lia)) as S2.
  pose proof (SHM (R + 32) c ltac:(lia)) as S3. pose proof (SHM c (2 ^ 47) ltac:(lia)) as S4.
  pose proof (SHM (l_ACEIL (lay Σ)) (A - 32) ltac:(lia)) as S5. pose proof (SHL (2 ^ 47) ltac:(unfold SHB; lia)) as S6.
  assert (FAR : far (lay Σ) [(usp - 64, usp); (shad (A - 32), shad (A - 32) + 4); (shad P, shad P + Z.of_nat n); (shad R, shad R + 4)]).
  { unfold far. apply Forall_cons; [cbv beta; cbn [fst snd]; left; split; lia|].
    do 3 (apply Forall_cons; [cbv beta; cbn [fst snd]; right; split; lia|]). apply Forall_nil. }
  (* the new shadow from the stack window's floor *)
  assert (LV : Z.of_nat (length (l_vsh (lay Σ))) = (2 ^ 47 - c) / 8) by (unfold c, l_ceil; Z.div_mod_to_equations; lia).
  assert (LA : Z.of_nat (length (apois_vsh A S c)) = (c - (A - 32)) / 8).
  { unfold apois_vsh. rewrite !length_app, !Nat2Z.inj_add, pbytes_len. fold P R n.
    rewrite !zrun_len by (Z.div_mod_to_equations; lia). rewrite !repeat_length. rewrite Nn. Z.div_mod_to_equations. lia. }
  assert (HC : l_ACEIL (lay Σ) <= 2 ^ 47 - 8 * Z.of_nat (length v)).
  { unfold v. rewrite length_app, Nat2Z.inj_add, LA, LV. Z.div_mod_to_equations. lia. }
  assert (KU : K_HIGH_SHADOW_hi + 64 <= usp) by (unfold K_HIGH_SHADOW_hi, l_ACEIL, rtA_sp0, sp_window_lo, STACK_WIN in *; lia).
  assert (HB : bytes_at bsegs m' (shad (l_ACEIL (lay Σ))) (zrun ((2 ^ 47 - 8 * Z.of_nat (length v) - l_ACEIL (lay Σ)) / 8) ++ v)).
  { replace (2 ^ 47 - 8 * Z.of_nat (length v)) with (A - 32)
      by (unfold v; rewrite length_app, Nat2Z.inj_add, LA, LV; Z.div_mod_to_equations; lia).
    pose proof (ss_zero_at Σ m ART0 (l_ACEIL (lay Σ)) (A - 32) ltac:(lia) ltac:(lia) ltac:(lia) MA ltac:(Z.div_mod_to_equations; lia)) as Z1.
    pose proof (ss_zero_at Σ m ART0 A P ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia)) as Z3.
    pose proof (ss_zero_at Σ m ART0 (R + 32) c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia) MC) as Z6.
    pose proof (ss_vsh_at Σ m ART0) as V. fold c in V.
    assert (EZ1 : shad (l_ACEIL (lay Σ)) + (A - 32 - l_ACEIL (lay Σ)) / 8 = shad (A - 32))
      by (apply shad_add_div; [exact MA | Z.div_mod_to_equations; lia | lia]).
    assert (EZ3 : shad A + (P - A) / 8 = shad P) by (apply shad_add_div; [Z.div_mod_to_equations; lia | lia | lia]).
    assert (EZ6 : shad (R + 32) + (c - (R + 32)) / 8 = shad c) by (apply shad_add_div; [Z.div_mod_to_equations; lia | exact MC | lia]).
    assert (EV : shad c + (2 ^ 47 - c) / 8 = shad (2 ^ 47)) by (apply shad_add_div; [exact MC | reflexivity | lia]).
    assert (NZ1 : 0 <= (A - 32 - l_ACEIL (lay Σ)) / 8) by (apply Z.div_pos; lia).
    assert (NZ3 : 0 <= (P - A) / 8) by (apply Z.div_pos; lia).
    assert (NZ6 : 0 <= (c - (R + 32)) / 8) by (apply Z.div_pos; lia).
    pose proof (bytes_at_transport bsegs _ m m' _ _ Z1 MU) as Z1'.
    specialize (Z1' ltac:(rewrite zrun_len by exact NZ1; cbn [disjoint_from]; rewrite EZ1; lia)).
    pose proof (bytes_at_transport bsegs _ m m' _ _ Z3 MU) as Z3'.
    specialize (Z3' ltac:(rewrite zrun_len by exact NZ3; cbn [disjoint_from]; rewrite EZ3; lia)).
    pose proof (bytes_at_transport bsegs _ m m' _ _ Z6 MU) as Z6'.
    specialize (Z6' ltac:(rewrite zrun_len by exact NZ6; cbn [disjoint_from]; rewrite EZ6; lia)).
    pose proof (bytes_at_transport bsegs _ m m' _ _ V MU) as V'.
    specialize (V' ltac:(rewrite LV; cbn [disjoint_from]; rewrite EV; lia)).
    apply rw_cells_CB_bytes in Q1, Q2, Q3.
    unfold v, apois_vsh. fold P R n. rewrite <- !app_assoc.
    apply (bytes_at_cat _ _ _ _ (shad (A - 32)) Z1'); [rewrite zrun_len by exact NZ1; lia|].
    apply (bytes_at_cat _ _ _ _ (shad A) Q1); [rewrite repeat_length; cbn; lia|].
    apply (bytes_at_cat _ _ _ _ (shad P) Z3'); [rewrite zrun_len by exact NZ3; lia|].
    apply (bytes_at_cat _ _ _ _ (shad R) Q2); [rewrite pbytes_len; lia|].
    apply (bytes_at_cat _ _ _ _ (shad (R + 32)) Q3); [rewrite repeat_length; cbn; lia|].
    apply (bytes_at_cat _ _ _ _ (shad c) Z6'); [rewrite zrun_len by exact NZ6; lia|].
    exact V'. }
  split; [split; [|split; [exact MI'|split; [exact WM| exact ST']]]|].
  - exact (ART_ss_update _ Σ m m' v ART0 MU WM (art_avoid_far Σ m _ ART0 FAR) HC HB).
  - apply (rt_pres_far Σ m _ m' usp ART0 FAR); [|exact MU].
    do 4 (apply Forall_cons; [cbv beta; cbn [fst snd]; lia|]). apply Forall_nil.
Qed.

(* ---- the RTA instance of the unpoison contract ---- *)

Lemma dropz_split : forall v, v = zrun (Z.of_nat (length v - length (dropz v))) ++ dropz v /\ (length (dropz v) <= length v)%nat.
Proof.
  induction v as [|b v IH]; [split; [reflexivity | cbn; lia]|].
  destruct IH as (IH1 & IH2). cbn [dropz]. destruct (Z.eqb_spec (bv_unsigned b) 0) as [E|E].
  - assert (Eb : b = z8) by (apply bv_eq; rewrite E; reflexivity).
    split; [|cbn [length]; lia].
    replace (length (b :: v) - length (dropz v))%nat with (S (length v - length (dropz v))) by (cbn [length]; lia).
    unfold zrun. rewrite Nat2Z.id. cbn [repeat app]. rewrite Eb. f_equal.
    rewrite IH1 at 1. unfold zrun. rewrite Nat2Z.id. reflexivity.
  - split; [|lia]. rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma bytes_at_skipn : forall (m : mem) a v k, (k <= length v)%nat -> bytes_at bsegs m a v ->
  bytes_at bsegs m (a + Z.of_nat k) (skipn k v).
Proof.
  intros m a v k Hk B. rewrite <- (firstn_skipn k v) in B. apply (bytes_at_app bsegs) in B. destruct B as (_ & B).
  rewrite firstn_length_le in B by exact Hk. exact B.
Qed.

(* the granule counts of the unpoisoned shadow, in a small context (Qed time) *)
Lemma len_of_ceil : forall L, Z.of_nat (length (l_vsh L)) = (2 ^ 47 - l_ceil L) / 8.
Proof. intros L. unfold l_ceil. Z.div_mod_to_equations. lia. Qed.

Lemma unpois_count : forall ACE T B c k d, ACE mod 8 = 0 -> T mod 8 = 0 -> B mod 8 = 0 -> c mod 8 = 0 ->
  ACE <= T -> T <= B -> B <= 2 ^ 47 -> c <= 2 ^ 47 -> k = Z.max 0 ((B - c) / 8) -> 0 <= d ->
  (T - ACE) / 8 + (B - T) / 8 + Z.max 0 ((c - B) / 8) + d = (2 ^ 47 - 8 * ((2 ^ 47 - c) / 8 - k - d) - ACE) / 8.
Proof. intros. subst k. Z.div_mod_to_equations. lia. Qed.

Lemma unpois_floor : forall ACE c k d, ACE <= c -> c <= 2 ^ 47 -> c mod 8 = 0 -> 0 <= k -> 0 <= d ->
  k + d <= (2 ^ 47 - c) / 8 -> ACE <= 2 ^ 47 - 8 * ((2 ^ 47 - c) / 8 - k - d).
Proof. intros. Z.div_mod_to_equations. lia. Qed.

Lemma unpois_rest_len : forall B c k lvo, B mod 8 = 0 -> c mod 8 = 0 -> B <= 2 ^ 47 -> c <= 2 ^ 47 ->
  k = Z.max 0 ((B - c) / 8) -> lvo = (2 ^ 47 - c) / 8 ->
  Z.max 0 ((c - B) / 8) + (lvo - k) = (2 ^ 47 - B) / 8.
Proof. intros. subst k lvo. Z.div_mod_to_equations. lia. Qed.

Lemma of_to_nat : forall x, Z.of_nat (Z.to_nat x) = Z.max 0 x.
Proof. intros x. lia. Qed.

Lemma div8_le : forall x y, x <= y -> x / 8 <= y / 8.
Proof. intros x y H. apply Z.div_le_mono; lia. Qed.

Lemma max0_div8_neg : forall x, x <= 0 -> Z.max 0 (x / 8) = 0.
Proof. intros x Hx. apply Z.max_l. apply Z.div_le_upper_bound; lia. Qed.

Theorem rta_allocas_unpoison : allocas_unpoison_contract RTA.
Proof.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m T B lo
    MST Ha0 Ha1 T8 B8 SPT0 TB BH TC ART0 MI0 CALL TS cf Hc Hk.
  change (rt_ceil RTA Σ) with (l_ceil (lay Σ)) in *.
  change (ART RTA Σ m) with (ART_A Σ m) in ART0.
  destruct CALL as (ST & LOW & LOR & SPT & SPA').
  change (rt_sp0 RTA Σ) with (rtA_sp0 Σ) in LOW.
  pose proof (ss_bounds Σ m ART0) as (BC & BHc & HSHB).
  pose proof (ss_aceil8 Σ m ART0) as MA. pose proof (ss_ceil8 Σ) as MC.
  pose proof (rta_sp0 Σ m ART0) as ((X1 & X2) & X3).
  set (usp := bv_unsigned sp) in *.
  assert (HLO : l_ACEIL (lay Σ) <= lo) by (unfold l_ACEIL; unfold rtA_sp0 in LOW; lia).
  unfold RT_STACK, USTACK_TOP in *.
  set (c := l_ceil (lay Σ)) in *. set (ACE := l_ACEIL (lay Σ)) in *.
  assert (SHM : forall x y, x <= y -> shad x <= shad y) by (intros x y Hxy; unfold shad; apply Z.add_le_mono_r, Z.div_le_mono; lia).
  assert (KU : K_HIGH_SHADOW_hi + 64 <= usp) by (unfold K_HIGH_SHADOW_hi, ACE, l_ACEIL, rtA_sp0, sp_window_lo, STACK_WIN in *; lia).
  assert (SHT : shad (2 ^ 47) = K_HIGH_SHADOW_hi) by reflexivity.
  assert (ETB : shad T + (B - T) / 8 = shad B) by (apply shad_add_div; lia).
  (* the walk's cells: the shadow [T, B) as it is *)
  pose proof (ss_stk Σ m ART0 T B ltac:(lia) ltac:(lia)) as STB.
  destruct (stk_bytes bsegs m _ _ STB (SHM T B TB)) as (junk & JL & JB).
  assert (JL' : length junk = Z.to_nat ((B - T) / 8)) by (rewrite JL; f_equal; lia).
  assert (JZ : rw_cells bsegs m (shad T) [CB (Z.to_nat ((B - T) / 8)) junk]).
  { rewrite <- JL'. apply rw_cells_CB_of; [exact JB|]. rewrite JL', Z2Nat.id by (apply Z.div_pos; lia). rewrite ETB. exact STB. }
  pose proof (aunpoison_spec ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m T B lo junk
                Ha0 Ha1 ltac:(unfold kHighShadowEnd, ACE, l_ACEIL, rtA_sp0, sp_window_lo, STACK_WIN in *; lia) TB
                ltac:(unfold kHighMemEnd; lia) ST ltac:(lia)
                ltac:(unfold kHighShadowEnd, ACE, l_ACEIL, rtA_sp0, sp_window_lo, STACK_WIN in *; lia) ltac:(lia)
                JZ (rta_setshadow_cells Σ m ART0) (rta_m2s Σ m ART0) MI0) as W1.
  lazymatch type of W1 with evt bsegs ?Q ?X => assert (W1' : forall ms, eq X ms -> evt bsegs Q ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes bsegs _ _ _ cf (ast_evt bsegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1') Hc).
  intros c1 Hc1. apply Hk.
  set (vo := l_vsh (lay Σ)). set (k := Z.to_nat ((B - c) / 8)). set (v := aunpois_vsh B c vo).
  exists (set_vsh Σ v).
  split; [reflexivity|]. do 5 (split; [reflexivity|]).
  unfold ASTA. eapply AST_conseq; [exact Hc1 | | intros mo (HM & HPm); split; [exact HM | exact HPm]].
  intros ms (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & ST' & Q).
  exists a0', m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F; reflexivity|].
  assert (MU' : munch [(usp - 32, usp); (shad T, shad T + (B - T) / 8)] m m') by exact MU. clear MU. rename MU' into MU.
  assert (FAR : far (lay Σ) [(usp - 32, usp); (shad T, shad T + (B - T) / 8)]).
  { unfold far. apply Forall_cons; [cbv beta; cbn [fst snd]; left; split; lia|].
    apply Forall_cons; [cbv beta; cbn [fst snd]; right; rewrite ETB; pose proof (SHM (l_ACEIL (lay Σ)) T ltac:(unfold ACE in *; lia));
                        pose proof (SHM B (2 ^ 47) ltac:(lia)); split; lia|].
    apply Forall_nil. }
  (* lengths, in granules *)
  assert (LV : Z.of_nat (length vo) = (2 ^ 47 - c) / 8) by exact (len_of_ceil (lay Σ)).
  assert (Kle0 : (B - c) / 8 <= (2 ^ 47 - c) / 8) by (apply div8_le; lia).
  assert (Kle : (k <= length vo)%nat) by (apply Nat2Z.inj_le; unfold k; rewrite LV; lia).
  pose proof (dropz_split (skipn k vo)) as (DS & DL).
  assert (Ev : v = dropz (skipn k vo)) by reflexivity. rewrite <- Ev in DS, DL.
  rewrite length_skipn in DS, DL.
  set (d := (length vo - k - length v)%nat) in *.
  (* the counts as Z facts, with no nat subtraction left in the context (lia time) *)
  assert (Hd : Z.of_nat d = Z.of_nat (length vo) - Z.of_nat k - Z.of_nat (length v))
    by (unfold d; rewrite Nat2Z.inj_sub by exact DL; rewrite Nat2Z.inj_sub by exact Kle; reflexivity).
  clearbody d. clear DL JL JL'.
  assert (Ek : Z.of_nat k = Z.max 0 ((B - c) / 8)) by exact (of_to_nat _).
  assert (Elv : Z.of_nat (length v) = (2 ^ 47 - c) / 8 - Z.of_nat k - Z.of_nat d) by (rewrite Hd, LV; ring).
  assert (Hkd : Z.of_nat k + Z.of_nat d <= (2 ^ 47 - c) / 8)
    by (rewrite Hd, <- LV; pose proof (Nat2Z.is_nonneg (length v)); lia).
  assert (Eg : (T - ACE) / 8 + (B - T) / 8 + Z.max 0 ((c - B) / 8) + Z.of_nat d = (2 ^ 47 - 8 * Z.of_nat (length v) - ACE) / 8).
  { rewrite Elv. apply unpois_count; [exact MA | exact T8 | exact B8 | exact MC | lia | exact TB | lia | exact BHc | exact Ek
                                      | apply Nat2Z.is_nonneg]. }
  assert (HC : ACE <= 2 ^ 47 - 8 * Z.of_nat (length v))
    by (rewrite Elv; apply unpois_floor; [exact BC | exact BHc | exact MC | apply Nat2Z.is_nonneg | apply Nat2Z.is_nonneg | exact Hkd]).
  (* the new shadow from the stack window's floor *)
  assert (HB : bytes_at bsegs m' (shad ACE) (zrun ((2 ^ 47 - 8 * Z.of_nat (length v) - ACE) / 8) ++ v)).
  { assert (N1 : 0 <= (T - ACE) / 8) by (apply Z.div_pos; lia). assert (N2 : 0 <= (B - T) / 8) by (apply Z.div_pos; lia).
    rewrite <- Eg. rewrite !zrun_app by lia. rewrite <- !app_assoc.
    pose proof (ss_zero_at Σ m ART0 ACE T ltac:(lia) ltac:(lia) ltac:(lia) MA T8) as Z1.
    pose proof (bytes_at_transport bsegs _ m m' _ _ Z1 MU) as Z1'.
    assert (EZ1 : shad ACE + (T - ACE) / 8 = shad T) by (apply shad_add_div; lia).
    pose proof (SHM T B TB) as SB1. pose proof (SHM B (2 ^ 47) ltac:(lia)) as SB2.
    specialize (Z1' ltac:(rewrite zrun_len by exact N1; cbn [disjoint_from]; rewrite EZ1; lia)).
    apply rw_cells_CB_bytes in Q. change (repeat (Z_to_bv 8 0) (Z.to_nat ((B - T) / 8))) with (zrun ((B - T) / 8)) in Q.
    (* the shadow from B: zeros up to the old ceiling, if B is below it, then the old shadow from max(B, c) *)
    assert (RB : bytes_at bsegs m (shad B) (zrun (Z.max 0 ((c - B) / 8)) ++ skipn k vo)).
    { pose proof (ss_vsh_at Σ m ART0) as V. fold c vo in V.
      destruct (Z_le_gt_dec c B) as [CB|CB].
      - rewrite (max0_div8_neg (c - B)) by lia. cbn [zrun Z.to_nat repeat app].
        pose proof (bytes_at_skipn m _ vo k Kle V) as V'.
        replace (shad c + Z.of_nat k) with (shad B) in V' by (rewrite Ek; rewrite Z.max_r by (apply Z.div_pos; lia);
          symmetry; apply shad_add_div; lia). exact V'.
      - assert (Ek0 : Z.max 0 ((B - c) / 8) = 0) by (apply max0_div8_neg; lia).
        replace k with 0%nat by lia. cbn [skipn].
        rewrite Z.max_r by (apply Z.div_pos; lia).
        apply (bytes_at_cat _ _ _ _ (shad c) (ss_zero_at Σ m ART0 B c ltac:(lia) ltac:(lia) ltac:(lia) B8 MC));
          [rewrite zrun_len by (apply Z.div_pos; lia); symmetry; apply shad_add_div; lia | exact V]. }
    assert (LR : Z.of_nat (length (zrun (Z.max 0 ((c - B) / 8)) ++ skipn k vo)) = (2 ^ 47 - B) / 8).
    { rewrite length_app, Nat2Z.inj_add, zrun_len by lia. rewrite length_skipn, Nat2Z.inj_sub by exact Kle.
      apply unpois_rest_len; [exact B8 | exact MC | lia | lia | exact Ek | exact LV]. }
    pose proof (bytes_at_transport bsegs _ m m' _ _ RB MU) as RB'.
    assert (EVB : shad B + (2 ^ 47 - B) / 8 = shad (2 ^ 47)) by (apply shad_add_div; [exact B8 | reflexivity | lia]).
    specialize (RB' ltac:(rewrite LR; cbn [disjoint_from]; rewrite EVB, ETB; lia)).
    rewrite DS in RB'. rewrite <- ?app_assoc in RB'.
    apply (bytes_at_cat _ _ _ _ (shad T) Z1'); [rewrite zrun_len by exact N1; lia|].
    apply (bytes_at_cat _ _ _ _ (shad B) Q); [rewrite zrun_len by exact N2; lia|].
    exact RB'. }
  split; [split; [|split; [exact MI'|split; [exact WM| exact ST']]]|].
  - exact (ART_ss_update _ Σ m m' v ART0 MU WM (art_avoid_far Σ m _ ART0 FAR) HC HB).
  - apply (rt_pres_far Σ m _ m' usp ART0 FAR); [|exact MU].
    apply Forall_cons; [cbv beta; cbn [fst snd]; lia|].
    apply Forall_cons; [cbv beta; cbn [fst snd]; rewrite ETB; pose proof (SHM B (2 ^ 47) ltac:(lia)); lia|]. apply Forall_nil.
Qed.
