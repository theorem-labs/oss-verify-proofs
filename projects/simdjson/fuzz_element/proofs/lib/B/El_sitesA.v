(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.Lib Require Import Tac Arr Bytes ImageA RzCPS SysStep StoreFast FP.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.Spec Require Import Prelim StrFun Stdio SjModel AtpModel.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.Sj Require Import SjTape SjTapeList.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.P Require Import Str_tac Sj_stage1_kit Atp_h_defs.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.A Require Import Shadow.
From OSSVerify.Proofs.simdjson.fuzz_element.lib Require Import B.Layout B.RT_iface B.RT_iface2 B.RT_iface3 B.RT_iface5 B.D_defs B.D_kit B.D_clx B.D_rlkit B.D_libiface B.D_auxv B.I_lkit B.Sj_rtf B.Sj_akit B.Sj_acps B.Sj_hkit B.Sj_hkit2
     B.Sj_num_akit B.Sj_h_alloc B.Sj_stage2_iface B.Atp_fzwA B.Atp_setcapA B.Atp_activewA B.Atp_activeA B.Atp_defsA B.Atp_kitA B.Atp_h_defsA B.Atp_pidiA B.Atp_pdtorA
     BA.Pj_lftoi1A B.Pj_defsA B.Pj_os_defsA B.El_defsA B.El_lf1A B.El_lf2A B.El_lf2bA B.El_phasesA B.El_frontA B.El_parsekA B.El_armkitA.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
#[warnings="-notation-for-abbreviation"] Notation wz z := (Z_to_bv 64 z) (only parsing).

Definition EL_SITE_CSTR_B : Z := 0xb8354.
Definition EL_SITE_END_B : Z := 0xb8598.
Definition EL_SITE_SV_B : Z := 0xb4e54.
Definition el_site_pcsB (a : Z) : list Z :=
  if a =? 22 then [0xb4dc4; 0xb4e54; 0xb4eec; 0xb4f78; 0xb5040; 0xb50d0; 0xb51f8; EL_SITE_CSTR_B]
  else if a =? 23 then [0xb5420] else if a =? 24 then [EL_SITE_END_B] else [].

Definition site_fszB (pcs : Z) : Z :=
  if pcs =? EL_SITE_END_B then 144 else if (pcs =? EL_SITE_CSTR_B) || (pcs =? 0xb5420) then 48 else 80.

Definition lftoi_savedB (X : lfA) : list cell :=
  [C8 (wz (lf_F X + 32)); C8 (wz (shad (lf_F X))); C8 (wz (lf_F X)); C8 (wz (lf_S1 X)); C8 (wz (lf_usp X))].

Definition site_frameB (pcs : Z) (X : lfA) (j : list byte) (cv : Z) : list cell :=
  if pcs =? EL_SITE_END_B then

    [CB 8 (firstn 8 j); C8 (wz (lf_F X + 96)); C8 (wz (shad (lf_F X + 216))); C8 (wz SHB); C8 (wz (shad (lf_F X + 208))); C8 (wz (lf_F X + 216));
     C8 (wz (lf_F X + 208)); C8 (wz 0xb5594);

     CB 24 (firstn 24 (skipn 8 j)); C4 (wz cv); CB 4 (skipn 32 j)] ++ lftoi_savedB X ++ [C8 (wz 0xb2474)]
  else if pcs =? 0xb5420 then lftoi_savedB X ++ [C8 (wz 0xb23cc)]
  else if pcs =? EL_SITE_CSTR_B then lftoi_savedB X ++ [C8 (wz 0xb2400)]
  else if pcs =? EL_SITE_SV_B then [CB 8 (firstn 8 j); CB 16 (firstn 16 (skipn 8 j)); C4 (wz cv); CB 4 (skipn 24 j)] ++ lftoi_savedB X ++ [C8 (wz 0xb2400)]
  else [CB 32 j] ++ lftoi_savedB X ++ [C8 (wz 0xb2400)].

Definition site_jlenB (pcs : Z) : nat := if pcs =? EL_SITE_END_B then 36%nat else if pcs =? EL_SITE_SV_B then 28%nat else if (pcs =? EL_SITE_CSTR_B) || (pcs =? 0xb5420) then 0%nat else 32%nat.
Definition site_cvB (pcs : Z) (cv : Z) : Prop := if (pcs =? EL_SITE_END_B) || (pcs =? EL_SITE_SV_B) then 0 < cv < 64 else True.

Definition site_regsB (pcs u : Z) (s0 s2 s3 : word) : Prop :=
  if pcs =? EL_SITE_END_B then s0 = wz ((u + 88) / 8 + SHB) /\ s2 = wz (u + 88) /\ s3 = wz SHB else s2 = wz SHB.

Lemma lftoi_savedB_size : forall X, cells_size (lftoi_savedB X) = 40%nat.
Proof. intros; reflexivity. Qed.
Lemma site_frameB_size : forall pcs X j cv, length j = site_jlenB pcs -> Z.of_nat (cells_size (site_frameB pcs X j cv)) = site_fszB pcs.
Proof.
  intros pcs X j cv L. unfold site_frameB, site_fszB, site_jlenB in *.
  destruct (pcs =? EL_SITE_END_B), (pcs =? 0xb5420), (pcs =? EL_SITE_CSTR_B), (pcs =? EL_SITE_SV_B);
    cbn [orb] in *; rewrite ?cells_size_app, ?lftoi_savedB_size; cbn [cells_size csize Nat.add]; lia.
Qed.

Lemma junk3_split : forall (a b c : list byte) (na nb : nat), length a = na -> length b = nb ->
  firstn na (a ++ b ++ c) = a /\ firstn nb (skipn na (a ++ b ++ c)) = b /\ skipn (na + nb) (a ++ b ++ c) = c /\ skipn na (a ++ b ++ c) = b ++ c.
Proof.
  intros a b c na nb La Lb.
  assert (E2 : skipn na (a ++ b ++ c) = b ++ c) by (rewrite skipn_app, La, Nat.sub_diag; cbn [skipn]; rewrite skipn_all2 by lia; reflexivity).
  split; [rewrite firstn_app, La, Nat.sub_diag; cbn [firstn]; rewrite app_nil_r; apply firstn_all2; lia|].
  split; [rewrite E2, firstn_app, Lb, Nat.sub_diag; cbn [firstn]; rewrite app_nil_r; apply firstn_all2; lia|].
  split; [| exact E2]. rewrite skipn_app, (skipn_all2 a) by lia. replace (na + nb - length a)%nat with nb by lia. cbn [app].
  rewrite skipn_app, (skipn_all2 b), Lb, Nat.sub_diag by lia. reflexivity.
Qed.

Lemma site_frame_endB_intro : forall X (jt j24 jd : list byte) cv, length jt = 8%nat -> length j24 = 24%nat ->
  site_frameB EL_SITE_END_B X (jt ++ j24 ++ jd) cv =
  [CB 8 jt; C8 (wz (lf_F X + 96)); C8 (wz (shad (lf_F X + 216))); C8 (wz SHB); C8 (wz (shad (lf_F X + 208))); C8 (wz (lf_F X + 216)); C8 (wz (lf_F X + 208)); C8 (wz 0xb5594);
   CB 24 j24; C4 (wz cv); CB 4 jd] ++ lftoi_savedB X ++ [C8 (wz 0xb2474)].
Proof.
  intros X jt j24 jd cv L1 L2. destruct (junk3_split jt j24 jd 8 24 L1 L2) as (E1 & E2 & E3 & _).
  unfold site_frameB. rewrite Z.eqb_refl. rewrite E1, E2. change 32%nat with (8 + 24)%nat. rewrite E3. reflexivity.
Qed.
Lemma site_frame_svB_intro : forall X (j0 j8 j28 : list byte) cv, length j0 = 8%nat -> length j8 = 16%nat ->
  site_frameB EL_SITE_SV_B X (j0 ++ j8 ++ j28) cv = [CB 8 j0; CB 16 j8; C4 (wz cv); CB 4 j28] ++ lftoi_savedB X ++ [C8 (wz 0xb2400)].
Proof.
  intros X j0 j8 j28 cv L1 L2. destruct (junk3_split j0 j8 j28 8 16 L1 L2) as (E1 & E2 & E3 & E4).
  unfold site_frameB. cbn [Z.eqb Pos.eqb EL_SITE_END_B EL_SITE_CSTR_B EL_SITE_SV_B orb]. rewrite E1, E2. change 24%nat with (8 + 16)%nat. rewrite E3. reflexivity.
Qed.

Section Sites.
Variable RT : rt_sig.
Variable PMc : Model -> Prop.

Definition throw_siteB (W : Z -> rts RT -> mem -> Prop) (a : Z) (pcs : Z) : Prop :=
  forall (Σ : rts RT) (K : config -> Prop) (X : lfA) (E : aenvA) (sel idx : Z) (jr jos t j : list byte) (cv : Z)
         (ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  In pcs (el_site_pcsB a) ->
  fdfs_only PMc -> mat_stable PMc ->
  lfA_ok X -> aenvA_ok E -> lf_envA X E -> 0 <= sel < 8 -> 0 <= idx < 2^64 ->
  a_live RT Σ E -> rt_frames RT Σ = [(lf_F X, 4%nat)] -> lposA (rt_live RT Σ) ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> mcost EXC_SIZE + 16 <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv bsegs m -> stk bsegs m (lf_lo X) (lf_S1 X - site_fszB pcs) -> lf_lo X + EL_THROW_STACK_A <= lf_S1 X ->
  arm_memA X E a sel idx jr jos t m -> frm0 fc ->
  el_xdataA m -> el_auxvA (lf_usp X) m -> lf_usp X <= rt_sp0 RT Σ <= lf_usp X + FUZZ_SP0GAP ->
  length j = site_jlenB pcs -> site_cvB pcs cv ->
  rw_cells bsegs m (lf_S1 X - site_fszB pcs) (site_frameB pcs X j cv) ->
  site_regsB pcs (lf_S1 X - site_fszB pcs) s0 s2 s3 ->
  (forall (c : Z) (Σ' : rts RT) (m' : mem) (fc' : bv 32) (F' : bvmap 5 word)
          (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' : word),
     lret_postA RT W a c X E sel idx t Σ Σ' m m' fc' ->
     aevt RT PMc Σ' K (lf_st X EL_LRET_A ra' gp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' F' fc' m')) ->
  aevt RT PMc Σ K (MS (mkR ra (wz (lf_S1 X - site_fszB pcs)) gp (wz TPV_A) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 (wz (lf_F X + 96)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (wz pcs) fc None m (seg_rom bsegs)).
End Sites.

Section PostLe.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Local Ltac ul := unfold FUZZ_STACK, PID_STACK in *; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, SHB in *; lia.

Lemma arm_post_below_le : forall (W : Z -> rts RT -> mem -> Prop) (a : Z) (X : lfA) (E : aenvA) (Σ : rts RT) (sel idx : Z) (jr jos t : list byte) (m m1 : mem) (fc1 : bv 32) (k : Z),
  lfA_ok X -> aenvA_ok E -> lf_envA X E -> a_live RT Σ E -> rt_frames RT Σ = [(lf_F X, 4%nat)] -> ART RT Σ m ->
  arm_memA X E a sel idx jr jos t m -> 0 <= k -> lf_lo X + 16 <= lf_S1 X - k ->
  munch [(lf_S1 X - k, lf_S1 X)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 (lf_lo X) (lf_S1 X) -> frm0 fc1 ->
  0 <= arm_costA a (ae_n E) (ae_sn E) (zlength (ae_p1 E)) ->
  arm_postA RT W a false (rt_credit RT Σ) X E sel idx t Σ Σ m m1 fc1.
Proof using AF.
  intros W a X E Σ sel idx jr jos t m m1 fc1 k LK OKE LE AL FRS ARTg AM K0 KLO MU1 WM1 MI1 ST1 FRM1 COST.
  pose proof LK as [(SPR & SPA') (SPT & SPA) (LLO & LOR) (FPOS & F64 & FSEG & FLO) (FSELF & SHB0 & SHT)].
  destruct X as [usp sp' f lo]. cbn [lf_usp lf_S1 lf_F lf_lo] in *.
  destruct LE as (EDOC & EFD & EKD & ELO & EHI). cbn [lf_usp lf_S1 lf_F lf_lo] in EDOC, EFD, EKD, ELO, EHI.
  pose proof AM as (C16 & C100 & C128 & CE & CO & CS & AI & LIB & NL & IOS). cbn [lf_usp lf_S1 lf_F lf_lo] in C16, C100, C128, CE, CO, CS.
  pose proof (af_sp0_range RT AF Σ m ARTg) as SP0R.
  assert (FLO16 : f + 1024 <= sp' - k) by (clear - FLO KLO; lia).
  assert (SLO : shad f + 128 <= sp' - k) by (clear - SHT KLO; lia).
  assert (AG : forall P : Z -> Prop, (forall x, P x -> x < sp' - k \/ sp' <= x) -> agree_on P m m1).
  { intros P HP a' Ha. apply MU1. cbn [outside]. split; [pose proof (HP _ Ha); lia| exact I]. }
  assert (ART1 : ART RT Σ m1).
  { apply (art_client_write RT AF Σ m m1 (sp' - k) ARTg ltac:(clear - SP0R LLO LOR SPR ELO AL KLO; destruct AL as (_ & _ & _ & _ & WLO); ul)); [| exact WM1].
    intros a' Ha. apply MU1. cbn [outside]. split; [| exact I]. intros Hin. apply Ha. left. clear - Hin SPT SPR. ul. }
  assert (STAT : forall x, client_static x -> x < sp' - k) by (intros x Hx; pose proof (client_static_range _ Hx); clear - H LLO KLO; ul).
  unfold arm_postA, artxA. cbn [lf_usp lf_S1 lf_F lf_lo].
  split; [split; [exact ART1| reflexivity]|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact FRM1|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
  split.
  { intros a' Ha _. apply MU1. cbn [outside]. split; [| exact I]. intros Hin.
    destruct Ha as [H|[H|[H|[H|H]]]].
    - clear - H Hin. lia.
    - pose proof (STAT _ H). clear - H0 Hin. lia.
    - destruct H as (p & kk & Hp & Hr). pose proof (af_live_range RT AF Σ m p kk ARTg Hp) as (_ & Y & _). destruct AL as (_ & _ & _ & _ & WLO). clear - Hr Y WLO Hin ELO KLO. ul.
    - destruct H as (f' & k' & Hf & Hr). rewrite FRS in Hf. destruct Hf as [Hf|[]]. injection Hf as <- <-. change (fs_size 4) with 1024 in Hr. clear - Hr Hin FLO16. lia.
    - destruct H as (f' & k' & Hf & Hr). rewrite FRS in Hf. destruct Hf as [Hf|[]]. injection Hf as <- <-.
      replace (shad (f + fs_size 4)) with (shad f + 128) in Hr by (change (fs_size 4) with 1024; unfold shad; clear - F64 FPOS; Z.div_mod_to_equations; lia).
      clear - Hr Hin SLO. lia. }
  split; [| intros X; discriminate X].
  exists jr, jos. unfold arm_memA. cbn [lf_usp lf_S1 lf_F lf_lo].
  split; [eapply rw_cells_agree_nw; [exact C16|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; right; lia|].
  split; [eapply rw_cells_agree_nw; [exact C100|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; right; lia|].
  split; [eapply rw_cells_agree_nw; [exact C128|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; right; lia|].
  split; [eapply rw_cells_agree_nw; [exact CE|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; left; lia|].
  split; [eapply rw_cells_agree_nw; [exact CO|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; left; lia|].
  split; [eapply rw_cells_agree_nw; [exact CS|]; apply AG; intros x Hx; unfold el_shadow_armA in Hx; rewrite el_shadowA_size in Hx; left; lia|].
  split; [apply (AINV_A_agree E m m1 AI); apply AG; intros x Hx; left; pose proof (ainv_rng_lo E x OKE Hx); clear - H ELO KLO; subst; lia|].
  split; [apply (el_libA_agree m m1 LIB); apply AG; intros x Hx; left; exact (STAT _ (proj1 (el_lib_rng_static x Hx)))|].
  split; [apply (libc_nl_agree m m1 NL); apply AG; intros x Hx; left; exact (STAT _ (libc_nl_static _ Hx))|].
  destruct IOS as (g & G1 & G2). exists g. split; [apply (ro_cells_agree bsegs m m1 _ _ G1)| apply (ro_cells_agree bsegs m m1 _ _ G2)]; apply AG; intros x Hx;
    cbn [cells_size csize Nat.add] in Hx; left; clear - Hx LLO KLO; ul.
Qed.

Lemma arm_mem_agree : forall (X : lfA) (E : aenvA) (Σ : rts RT) (a sel idx : Z) (jr jos t : list byte) (m m0 : mem),
  lfA_ok X -> aenvA_ok E -> lf_envA X E -> a_live RT Σ E -> rt_frames RT Σ = [(lf_F X, 4%nat)] -> ART RT Σ m0 ->
  arm_memA X E a sel idx jr jos t m -> el_xdataA m -> el_auxvA (lf_usp X) m ->
  (forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (lf_S1 X) x) -> agree_on P m m0) ->
  arm_memA X E a sel idx jr jos t m0 /\ el_xdataA m0 /\ el_auxvA (lf_usp X) m0.
Proof using AF.
  intros X E Σ a sel idx jr jos t m m0 LK OKE LE AL FRS ART1 AM XD AUX AG.
  pose proof LK as [(SPR & SPA') (SPT & SPA) (LLO & LOR) (FPOS & F64 & FSEG & FLO) (FSELF & SHB0 & SHT)].
  destruct X as [usp sp' f lo]. cbn [lf_usp lf_S1 lf_F lf_lo] in *.
  destruct LE as (EDOC & EFD & EKD & ELO & EHI). cbn [lf_usp lf_S1 lf_F lf_lo] in EDOC, EFD, EKD, ELO, EHI.
  pose proof AM as (C16 & C100 & C128 & CE & CO & CS & AI & LIB & NL & IOS). cbn [lf_usp lf_S1 lf_F lf_lo] in C16, C100, C128, CE, CO, CS.
  assert (INS : forall x, sp' <= x < usp -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp' x) by (intros x Hx; left; clear - Hx SPT; ul).
  assert (INF : forall x, f <= x < f + 1016 -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp' x).
  { intros x Hx. right; right; right; left. exists f, 4%nat. rewrite FRS. split; [left; reflexivity| change (fs_size 4) with 1024; lia]. }
  assert (INSH : forall x, shad f <= x < shad f + 128 -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp' x).
  { intros x Hx. right; right; right; right. exists f, 4%nat. rewrite FRS. split; [left; reflexivity| change (fs_size 4) with 1024; unfold shad in *; Z.div_mod_to_equations; lia]. }
  split.
  { unfold arm_memA. cbn [lf_usp lf_S1 lf_F lf_lo].
    split; [eapply rw_cells_agree_nw; [exact C16|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply INS; lia|].
    split; [eapply rw_cells_agree_nw; [exact C100|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply INS; lia|].
    split; [eapply rw_cells_agree_nw; [exact C128|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply INS; lia|].
    split; [eapply rw_cells_agree_nw; [exact CE|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply INF; lia|].
    split; [eapply rw_cells_agree_nw; [exact CO|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply INF; lia|].
    split; [eapply rw_cells_agree_nw; [exact CS|]; apply AG; intros x Hx; unfold el_shadow_armA in Hx; rewrite el_shadowA_size in Hx; apply INSH; lia|].
    split; [apply (AINV_A_agree E m m0 AI); apply AG; intros x Hx; exact (ainv_rng_aclient RT Σ E sp' x AL OKE Hx)|].
    split; [apply (el_libA_agree m m0 LIB); apply AG; intros x Hx; pose proof (el_lib_rng_static x Hx) as [CSx _]; right; left; exact CSx|].
    split; [apply (libc_nl_agree m m0 NL); apply AG; intros x Hx; pose proof (libc_nl_static _ Hx) as CSx; right; left; exact CSx|].
    destruct IOS as (g & G1 & G2). exists g. split; [exact (proj1 (af_got_lib RT AF Σ m0 ART1))|]. apply (ro_cells_agree bsegs m m0 _ _ G2). apply AG. intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. right; left; apply client_static_intro; lia. }
  split; [apply (el_xdata_agree m m0 XD); apply AG; intros x Hx; right; left; apply client_static_intro; clear - Hx; lia|].
  apply (el_auxv_agree usp m m0 AUX); apply AG; intros x Hx; [right; left; exact (auxc_client_static _ Hx)| left; clear - Hx SPR; lia].
Qed.

Lemma arm_ctx_below : forall (X : lfA) (E : aenvA) (Σ : rts RT) (a sel idx : Z) (jr jos t : list byte) (m m0 : mem) (k : Z),
  lfA_ok X -> aenvA_ok E -> lf_envA X E -> a_live RT Σ E -> rt_frames RT Σ = [(lf_F X, 4%nat)] -> ART RT Σ m ->
  arm_memA X E a sel idx jr jos t m -> 0 <= k -> lf_lo X + 16 <= lf_S1 X - k ->
  el_xdataA m -> el_auxvA (lf_usp X) m ->
  munch [(lf_S1 X - k, lf_S1 X)] m m0 -> wmono bsegs m m0 ->
  ART RT Σ m0 /\ arm_memA X E a sel idx jr jos t m0 /\ el_xdataA m0 /\ el_auxvA (lf_usp X) m0
  /\ (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) (lf_S1 X) x -> ~ (lf_S1 X - k <= x < lf_S1 X))
  /\ (forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (lf_S1 X) x) -> agree_on P m m0).
Proof using AF.
  intros X E Σ a sel idx jr jos t m m0 k LK OKE LE AL FRS ARTg AM K0 KLO XD AUX MU1 WM1.
  pose proof LK as [(SPR & SPA') (SPT & SPA) (LLO & LOR) (FPOS & F64 & FSEG & FLO) (FSELF & SHB0 & SHT)].
  destruct X as [usp sp' f lo]. cbn [lf_usp lf_S1 lf_F lf_lo] in *.
  destruct LE as (EDOC & EFD & EKD & ELO & EHI). cbn [lf_usp lf_S1 lf_F lf_lo] in EDOC, EFD, EKD, ELO, EHI.
  pose proof AM as (C16 & C100 & C128 & CE & CO & CS & AI & LIB & NL & IOS). cbn [lf_usp lf_S1 lf_F lf_lo] in C16, C100, C128, CE, CO, CS.
  pose proof (af_sp0_range RT AF Σ m ARTg) as SP0R.
  assert (FLO16 : f + 1024 <= sp' - k) by (clear - FLO KLO; lia).
  assert (SLO : shad f + 128 <= sp' - k) by (clear - SHT KLO; lia).
  assert (STAT : forall x, client_static x -> x < sp' - k) by (intros x Hx; pose proof (client_static_range _ Hx); clear - H LLO KLO; ul).
  assert (NBELOW : forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) sp' x -> ~ (sp' - k <= x < sp')).
  { intros x [H|[H|[H|[H|H]]]] Hin.
    - clear - H Hin. lia.
    - pose proof (STAT _ H). clear - H0 Hin. lia.
    - destruct H as (p & kk & Hp & Hr). pose proof (af_live_range RT AF Σ m p kk ARTg Hp) as (_ & Y & _). destruct AL as (_ & _ & _ & _ & WLO). clear - Hr Y WLO Hin ELO KLO. ul.
    - destruct H as (f' & k' & Hf & Hr). rewrite FRS in Hf. destruct Hf as [Hf|[]]. injection Hf as <- <-. change (fs_size 4) with 1024 in Hr. clear - Hr Hin FLO16. lia.
    - destruct H as (f' & k' & Hf & Hr). rewrite FRS in Hf. destruct Hf as [Hf|[]]. injection Hf as <- <-.
      replace (shad (f + fs_size 4)) with (shad f + 128) in Hr by (change (fs_size 4) with 1024; unfold shad; clear - F64 FPOS; Z.div_mod_to_equations; lia).
      clear - Hr Hin SLO. lia. }
  assert (AG : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp' x) -> agree_on P m m0).
  { intros P HP a' Ha. apply MU1. cbn [outside]. split; [exact (NBELOW _ (HP _ Ha))| exact I]. }
  assert (ART1 : ART RT Σ m0).
  { apply (art_client_write RT AF Σ m m0 (sp' - k) ARTg ltac:(clear - SP0R LLO LOR SPR ELO AL KLO; destruct AL as (_ & _ & _ & _ & WLO); ul)); [| exact WM1].
    intros a' Ha. apply MU1. cbn [outside]. split; [| exact I]. intros Hin. apply Ha. left. clear - Hin SPT SPR. ul. }
  destruct (arm_mem_agree (mkLF usp sp' f lo) E Σ a sel idx jr jos t m m0 LK OKE (conj EDOC (conj EFD (conj EKD (conj ELO EHI)))) AL FRS ART1 AM XD AUX AG) as (AM0 & XD0 & AUX0).
  cbn [lf_usp lf_S1 lf_F lf_lo] in AM0, AUX0.
  split; [exact ART1|]. split; [exact AM0|]. split; [exact XD0|]. split; [exact AUX0|]. split; [exact NBELOW| exact AG].
Qed.

Lemma arm_post_agree : forall (W : Z -> rts RT -> mem -> Prop) (a : Z) (X : lfA) (E : aenvA) (Σ : rts RT) (sel idx : Z) (jr jos t : list byte) (m m1 : mem) (fc1 : bv 32),
  lfA_ok X -> aenvA_ok E -> lf_envA X E -> a_live RT Σ E -> rt_frames RT Σ = [(lf_F X, 4%nat)] -> ART RT Σ m1 ->
  arm_memA X E a sel idx jr jos t m -> el_xdataA m -> el_auxvA (lf_usp X) m ->
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (lf_S1 X) (bv_unsigned x) -> m1 x = m x) ->
  mem_inv bsegs m1 -> stk bsegs m1 (lf_lo X) (lf_S1 X) -> frm0 fc1 ->
  0 <= arm_costA a (ae_n E) (ae_sn E) (zlength (ae_p1 E)) ->
  arm_postA RT W a false (rt_credit RT Σ) X E sel idx t Σ Σ m m1 fc1.
Proof using AF.
  intros W a X E Σ sel idx jr jos t m m1 fc1 LK OKE LE AL FRS ART1 AM XD AUX PRES MI1 ST1 FRM1 COST.
  assert (AG : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (lf_S1 X) x) -> agree_on P m m1).
  { intros P HP x Px. exact (PRES x (HP _ Px)). }
  destruct (arm_mem_agree X E Σ a sel idx jr jos t m m1 LK OKE LE AL FRS ART1 AM XD AUX AG) as (AM1 & _ & _).
  unfold arm_postA, artxA.
  split; [split; [exact ART1| reflexivity]|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact FRM1|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
  split; [intros x Hx _; exact (PRES x Hx)|].
  split; [exists jr, jos; exact AM1| intros Y; discriminate Y].
Qed.
End PostLe.
