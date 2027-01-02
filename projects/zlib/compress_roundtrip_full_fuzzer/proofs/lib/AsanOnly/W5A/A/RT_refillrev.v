(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* road (c) step 4 (          ,           ): the refill reveal, helpers of refill_ok (RT_refill).
   - the refill allowance pieces X = refill_aw Σ c: exact (page aligned) form, A_wf, bytes, the pages they allow,
     the extents they cover; the fast path has X = [] and keeps the shadow representation;
   - the aw push: rt_wf0 and the allowance;
   - the post-refill shadow representation at the revealed memory (old part by wmono, new part by vis_rep). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells Asan.Lib.ImageA ubsan_halts.Lib.Exec Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.BackingAlgebra.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_fkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freestate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_refillstmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_refillst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_refillwf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rfkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vis.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_l0 := solve [ sp_c1; Zify.zify; xlia Lia.zchecker ].
Local Ltac sp_d1 :=
  first [ sp_l0
        | match goal with
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              lazymatch G with context [B] => lazymatch G with context [D] =>
                solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ] end end
          end
        | match goal with
          | H : _ \/ _ \/ _ |- _ => solve [ let K := fresh "spK" in destruct H as [K|[K|K]]; sp_l0 ]
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              first [ lazymatch G with context [B] => idtac end | lazymatch G with context [D] => idtac end ];
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          | H : _ \/ _ |- _ =>
              lazymatch type of H with _ <= _ \/ _ <= _ => fail | _ => idtac end;
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          end ].
Local Ltac sp_cj :=
  idtac;
  lazymatch goal with
  | |- True => exact I
  | |- _ /\ _ => split; [ sp_d1 | sp_cj ]
  | |- _ => sp_d1
  end.
Local Ltac Lia.lia ::=
  idtac;
  lazymatch goal with
  | |- (_ \/ _) /\ _ => solve [ sp_cj ]
  | |- _ <= _ \/ _ <= _ => solve [ sp_cj ]
  | |- _ => first [ solve [ sp_cj ]
                  | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                  | Zify.zify; xlia Lia.zchecker ]
  end.
Lemma rv_pgd : forall x, x mod 2 ^ 15 = 0 -> 0 <= x -> pg_dn (shad x) = shad x.
Proof. intros x Hx H0. unfold pg_dn, shad, SHB. lia. Qed.

Lemma rv_pgu : forall x, x mod 2 ^ 15 = 0 -> 0 <= x -> pg_up (shad x) = shad x.
Proof. intros x Hx H0. unfold pg_up, shad, SHB. lia. Qed.

Lemma stk_pt : forall (m : mem) lo hi, 0 <= lo -> hi <= 2 ^ 64 ->
  (forall a, lo <= a < hi -> wview asegs m (wa a) <> None /\ exists b, mrd asegs m (wa a) = Some b) -> stk asegs m lo hi.
Proof. intros m lo hi H0 H1 H. unfold stk. split; [exact H0|]. split; [exact H1| exact H]. Qed.

Lemma rtA_allow_push : forall (Σ : rtsA) (X : list (Z * Z)), rtA_allow (aw_push Σ X) = X ++ rtA_allow Σ.
Proof. intros Σ X. unfold rtA_allow, aw_push. cbn [aw lay]. symmetry. apply app_assoc. Qed.

Lemma awp_wf0 : forall (Σ : rtsA) (X : list (Z * Z)), rt_wf0 Σ -> A_wf X ->
  MEMK * (A_bytes X + A_bytes (aw Σ) + rt_pot Σ) + credit Σ <= CREDIT0 -> rt_wf0 (aw_push Σ X).
Proof.
  intros Σ X (HL & HR & HLv & HS & HQ & HF & HB & HD) HX HP.
  destruct HS as (S1 & S2 & S3 & S4 & S5 & S6).
  destruct HB as (B0 & B1 & B2 & B3).
  assert (E1 : rt_pot (aw_push Σ X) = rt_pot Σ) by reflexivity.
  assert (E2 : credit (aw_push Σ X) = credit Σ) by reflexivity.
  assert (E3 : aw (aw_push Σ X) = X ++ aw Σ) by reflexivity.
  split; [exact HL|]. split; [exact HR|]. split; [exact HLv|].
  split.
  { split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [exact S5|].
    rewrite E3. eapply Forall_impl; [|exact S6]. intros s Hs. apply in_or_app. right. exact Hs. }
  split; [exact HQ|]. split; [exact HF|].
  split; [|exact HD].
  split; [rewrite E2; exact B0|]. split; [rewrite E3; apply A_wf_app; assumption|].
  split; [|exact B3].
  unfold pot_ok. rewrite E1, E2, E3, A_bytes_app. unfold MEMK in *. lia.
Qed.

Section Rev.
Variables (Σ : rtsA) (c : Z).
Hypothesis HW0 : rt_wf0 Σ.
Hypothesis Hc : 1 <= c <= 30.
Hypothesis HROOM : refill_room Σ c.
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation r := (pr Σ c).
#[local] Notation r' := (refill_reg (pr Σ c) c).

Lemma rv_c31 : 1 <= c <= 31.
Proof using Hc. lia. Qed.

Lemma rv_wf : reg_wf c r /\ reg_wf c r'.
Proof using Hc HW0 HROOM.
  pose proof (rfw_reg Σ c rv_c31 HW0) as H. split; [exact H|]. exact (rf_reg_wf r c rv_c31 H HROOM).
Qed.

Lemma rv_sb : SB mod 2 ^ 16 = 0 /\ l_PRB (lay Σ) <= SB /\ K_HIGH_SHADOW_hi <= l_PRB (lay Σ)
  /\ SB + 2 ^ 37 + 4096 <= l_ACEIL (lay Σ) /\ l_ACEIL (lay Σ) <= 2 ^ 47.
Proof using Hc HW0.
  pose proof (geo_of_wf0 Σ HW0) as HG.
  pose proof (rz_geo Σ c HG rv_c31) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12).
  pose proof HW0 as (HL & _). unfold layout_ok in HL.
  assert (HSB : l_SB (lay Σ) mod 2 ^ 16 = 0) by tauto.
  split; [exact HSB|]. split; [exact K5|]. split; [exact K3|]. split; lia.
Qed.

Lemma rv_nums :
  0 <= r_muser r <= r_muser r' /\ r_muser r' - r_muser r <= 2 ^ 18 /\ r_muser r' <= kUserCap
  /\ r_muser r mod 2 ^ 18 = 0 /\ r_muser r' mod 2 ^ 18 = 0
  /\ ClassSize c * Z.of_nat (length (r_st r)) <= r_muser r /\ r_muser r + 2 ^ 16 <= USERWIN
  /\ 0 <= faext r <= faext r' /\ faext r' - faext r <= 2 ^ 19 + 40960 /\ faext r' <= kFaCap
  /\ faext r mod 2 ^ 18 = 0 /\ faext r' mod 2 ^ 18 = 0.
Proof using Hc HW0 HROOM.
  destruct rv_wf as (W0 & W1).
  pose proof (rf_char r c rv_c31 W0) as (E & _).
  pose proof (rf_msz_le r c rv_c31 W0) as (M1 & M2).
  pose proof (rf_newc_lt r c rv_c31 W0) as (N1 & N2).
  pose proof (ClassSize_range c rv_c31) as ((C1 & C2) & C3).
  assert (Emu : r_muser r' = rf_mu r c) by (rewrite E; reflexivity).
  assert (Elen : length (r_st r') = (length (r_st r) + Z.to_nat (rf_nc r c))%nat)
    by (rewrite E; cbn [r_st]; rewrite length_app, repeat_length; reflexivity).
  unfold reg_wf in W0, W1.
  assert (U0 : 0 <= r_muser r <= kUserCap) by tauto.
  assert (U2 : r_muser r mod kUMap = 0) by tauto.
  assert (U3 : ClassSize c * Z.of_nat (length (r_st r)) <= r_muser r) by tauto.
  assert (U4 : r_muser r < ClassSize c * Z.of_nat (length (r_st r)) + ClassSize c) by tauto.
  assert (U5 : ClassSize c * Z.of_nat (length (r_st r)) <= 2 ^ 31) by tauto.
  assert (V0 : 0 <= r_muser r' <= kUserCap) by tauto.
  assert (V2 : r_muser r' mod kUMap = 0) by tauto.
  assert (V3 : ClassSize c * Z.of_nat (length (r_st r')) <= r_muser r') by tauto.
  assert (V5 : ClassSize c * Z.of_nat (length (r_st r')) <= 2 ^ 31) by tauto.
  clear W0 W1.
  set (L0 := Z.of_nat (length (r_st r))) in *.
  assert (EL1 : Z.of_nat (length (r_st r')) = L0 + rf_nc r c) by (rewrite Elen, Nat2Z.inj_add, Z2Nat.id by lia; reflexivity).
  rewrite EL1 in V3, V5.
  assert (K0 : 32 * L0 <= ClassSize c * L0) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (K1 : 32 * (L0 + rf_nc r c) <= ClassSize c * (L0 + rf_nc r c)) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (FA0 : faext r = if (length (r_st r) =? 0)%nat then 0 else round_fa (4 * L0) + 262144) by reflexivity.
  assert (FA1 : faext r' = if (length (r_st r') =? 0)%nat then 0 else round_fa (4 * (L0 + rf_nc r c)) + 262144)
    by (unfold faext, famax; rewrite EL1; reflexivity).
  unfold kUserCap, kUMap, USERWIN, kFaCap in *.
  assert (HL0 : 0 <= L0) by lia.
  destruct (Nat.eqb_spec (length (r_st r)) 0) as [Z0|Z0];
  destruct (Nat.eqb_spec (length (r_st r')) 0) as [Z1|Z1]; rewrite FA0, FA1; unfold round_fa;
  (assert (HZ0 : L0 = 0 <-> length (r_st r) = 0%nat) by (unfold L0; lia));
  (assert (HZ1 : L0 + rf_nc r c = 0 <-> length (r_st r') = 0%nat) by (rewrite Elen; lia));
  repeat split; try lia.
Qed.

Lemma rv_aw : refill_aw Σ c = if rf_nf r <? MaxCount c / 2
  then [(shad (rb SB c + r_muser r), shad (rb SB c + r_muser r')); (shad (fa SB c + faext r), shad (fa SB c + faext r'))]
  else [].
Proof using Hc HW0 HROOM.
  pose proof rv_nums as HN. decompose [and] HN. clear HN.
  pose proof rv_sb as HSB. decompose [and] HSB. clear HSB.
  unfold refill_aw, rf_piece, rf_nf. cbv zeta.
  destruct (Z.of_nat (length (r_fl r)) <? MaxCount c / 2); [|reflexivity].
  unfold K_HIGH_SHADOW_hi, kUserCap, kFaCap in *.
  assert (A1 : (rb SB c + r_muser r) mod 2 ^ 15 = 0) by (unfold rb; lia).
  assert (A2 : (rb SB c + r_muser r') mod 2 ^ 15 = 0) by (unfold rb; lia).
  assert (A3 : (fa SB c + faext r) mod 2 ^ 15 = 0) by (unfold fa, rb; lia).
  assert (A4 : (fa SB c + faext r') mod 2 ^ 15 = 0) by (unfold fa, rb; lia).
  assert (B1 : 0 <= rb SB c + r_muser r) by (unfold rb; lia).
  assert (B2 : 0 <= rb SB c + r_muser r') by (unfold rb; lia).
  assert (B3 : 0 <= fa SB c + faext r) by (unfold fa, rb; lia).
  assert (B4 : 0 <= fa SB c + faext r') by (unfold fa, rb; lia).
  rewrite (rv_pgd _ A1 B1), (rv_pgu _ A2 B2), (rv_pgd _ A3 B3), (rv_pgu _ A4 B4).
  reflexivity.
Qed.

Lemma rv_aw_wf : A_wf (refill_aw Σ c).
Proof using Hc HW0 HROOM.
  pose proof rv_nums as HN. decompose [and] HN. clear HN.
  pose proof rv_sb as HSB. decompose [and] HSB. clear HSB.
  rewrite rv_aw. destruct (rf_nf r <? MaxCount c / 2); [|constructor].
  unfold A_wf, page_size. repeat constructor; cbn [fst snd]; unfold shad, SHB, fa, rb, kUserCap, kFaCap in *; lia.
Qed.

Lemma rv_aw_bytes : A_bytes (refill_aw Σ c) <= 2 ^ 19.
Proof using Hc HW0 HROOM.
  pose proof rv_nums as HN. decompose [and] HN. clear HN.
  pose proof rv_sb as HSB. decompose [and] HSB. clear HSB.
  rewrite rv_aw. destruct (rf_nf r <? MaxCount c / 2); [|cbn; lia].
  cbn [A_bytes fst snd]. unfold shad, SHB, fa, rb, kUserCap, kFaCap in *. lia.
Qed.

Lemma rv_aw_in : forall p, page_allowedb (refill_aw Σ c) p = true ->
  shad (rb SB c + r_muser r) <= bv_unsigned p /\ bv_unsigned p + 4096 <= shad (rb SB c + 2 ^ 32).
Proof using Hc HW0 HROOM.
  intros p Hp.
  pose proof rv_nums as HN. decompose [and] HN. clear HN.
  pose proof rv_sb as HSB. decompose [and] HSB. clear HSB.
  rewrite rv_aw in Hp. destruct (rf_nf r <? MaxCount c / 2); [|cbn in Hp; discriminate].
  unfold page_allowedb in Hp. cbn [existsb fst snd] in Hp. unfold page_size in Hp.
  rewrite orb_false_r in Hp. apply orb_true_iff in Hp as [Hp|Hp]; apply andb_true_iff in Hp as [Q1 Q2];
  apply Z.leb_le in Q1; apply Z.leb_le in Q2; unfold shad, SHB, fa, rb, kUserCap, kFaCap, K_HIGH_SHADOW_hi in *; lia.
Qed.

Lemma rv_aw_cov : rf_nf r < MaxCount c / 2 -> forall a, 0 <= a < 2 ^ 64 ->
  (shad (rb SB c + r_muser r) <= a < shad (rb SB c + r_muser r') \/ shad (fa SB c + faext r) <= a < shad (fa SB c + faext r')) ->
  page_allowedb (refill_aw Σ c) (page_base (wa a)) = true.
Proof using Hc HW0 HROOM.
  intros Hs a Ha Hin.
  pose proof rv_nums as HN. decompose [and] HN. clear HN.
  pose proof rv_sb as HSB. decompose [and] HSB. clear HSB.
  rewrite rv_aw. rewrite (proj2 (Z.ltb_lt _ _) Hs).
  pose proof (page_base_le (wa a)) as L1. pose proof (page_base_lt' (wa a)) as L2.
  pose proof (page_base_of_aligned (bv_unsigned (wa a))) as L3.
  change (page_base_of (bv_unsigned (wa a))) with (page_base (wa a)) in L3.
  rewrite (wa_unsigned a Ha) in L1, L2.
  unfold page_allowedb. cbn [existsb fst snd]. unfold page_size in *.
  apply orb_true_iff. destruct Hin as [Hin|Hin]; [left | right; apply orb_true_iff; left];
  apply andb_true_iff; split; apply Z.leb_le; unfold shad, SHB, fa, rb, kUserCap, kFaCap in *; lia.
Qed.

Lemma rv_fast : ~ rf_nf r < MaxCount c / 2 ->
  refill_aw Σ c = [] /\ r_muser r' = r_muser r /\ length (r_st r') = length (r_st r).
Proof using Hc HW0 HROOM.
  intros Hf.
  destruct rv_wf as (W0 & _).
  pose proof (rf_char r c rv_c31 W0) as (E & _).
  assert (Hb : (rf_nf r <? MaxCount c / 2) = false) by (apply Z.ltb_ge; lia).
  split; [rewrite rv_aw, Hb; reflexivity|].
  rewrite E. cbn [r_muser r_st]. unfold rf_mu, rf_nc, rf_slowb. rewrite Hb.
  split; [reflexivity|]. cbn [Z.to_nat repeat]. rewrite app_nil_r. reflexivity.
Qed.

Lemma rv_shw_fast : ~ rf_nf r < MaxCount c / 2 -> forall m, shw_rep SB c r m -> shw_rep SB c r' m.
Proof using Hc HW0 HROOM.
  intros Hf m H. destruct (rv_fast Hf) as (_ & E1 & E2). unfold shw_rep, faext, famax in *. rewrite E1, E2. exact H.
Qed.

Lemma rv_vis_pt : forall (A : list (Z * Z)) (m1 : mem) a, vis_rep (lay Σ) A m1 ->
  page_allowedb A (page_base (wa a)) = true -> shad (rb SB c) <= a < shad (rb SB c + 2 ^ 32) ->
  wview asegs m1 (wa a) <> None /\ exists b, mrd asegs m1 (wa a) = Some b.
Proof using Hc HW0.
  intros A m1 a HV Hp Ha.
  pose proof rv_sb as HSB. decompose [and] HSB. clear HSB.
  pose proof rv_c31 as H31.
  unfold K_HIGH_SHADOW_hi in *.
  assert (Ha' : shad (rb SB c) <= a < shad (rb SB c + 2 ^ 32)) by exact Ha.
  assert (Hwa : bv_unsigned (wa a) = a).
  { apply wa_unsigned. clear HV Hp. unfold shad, SHB, rb in *. lia. }
  assert (Hsh : shreg (bv_unsigned (wa a))).
  { rewrite Hwa. unfold shreg, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi.
    clear HV Hp. unfold shad, SHB, rb in *. lia. }
  assert (Hm : m1 (wa a) <> None).
  { apply HV; [exact Hsh | exact Hp | | right].
    - rewrite Hwa. clear HV Hp. unfold pg_dn, shad, SHB, rb in *. lia.
    - exists c. split; [exact rv_c31|]. rewrite Hwa. exact Ha. }
  split; [rewrite (wview_shreg m1 (wa a) Hsh); exact Hm|].
  unfold mrd. destruct (m1 (wa a)) as [b|]; [exists b; reflexivity | congruence].
Qed.

Lemma rv_shw_slow : rf_nf r < MaxCount c / 2 -> forall (A : list (Z * Z)) (m0 m1 : mem),
  shw_rep SB c r m0 -> wmono asegs m0 m1 -> vis_rep (lay Σ) (refill_aw Σ c ++ A) m1 -> shw_rep SB c r' m1.
Proof using Hc HW0 HROOM.
  intros Hs A m0 m1 HS0 WM HV.
  pose proof rv_nums as HN. decompose [and] HN. clear HN.
  pose proof rv_sb as HSB. decompose [and] HSB. clear HSB.
  pose proof rv_c31 as H31. unfold K_HIGH_SHADOW_hi in *.
  pose proof (shw_rep_wmono m0 m1 SB c r HS0 WM) as (SU & SF).
  destruct SU as (_ & _ & SU). destruct SF as (_ & _ & SF).
  unfold shw_rep.
  assert (EU : Z.min (r_muser r) USERWIN = r_muser r) by (apply Z.min_l; lia).
  assert (EF : Z.min (faext r) kFaCap = faext r) by (apply Z.min_l; lia).
  rewrite EU in SU. rewrite EF in SF.
  pose proof (Z.le_min_l (r_muser r') USERWIN) as MU.
  pose proof (Z.le_min_l (faext r') kFaCap) as MF.
  split; (apply stk_pt; [unfold shad, SHB, fa, rb in *; lia | unfold shad, SHB, fa, rb, kUserCap, kFaCap in *; lia |]); intros a Ha.
  - destruct (Z_lt_ge_dec a (shad (rb SB c + r_muser r))) as [Hlt|Hge]; [apply SU; lia|].
    apply (rv_vis_pt (refill_aw Σ c ++ A) m1 a HV); [| unfold shad, SHB, rb, kUserCap in *; lia].
    apply page_allowedb_app_r. apply (rv_aw_cov Hs a); [unfold shad, SHB, rb, kUserCap in *; lia|].
    left. unfold shad, SHB, rb in *. lia.
  - destruct (Z_lt_ge_dec a (shad (fa SB c + faext r))) as [Hlt|Hge]; [apply SF; lia|].
    apply (rv_vis_pt (refill_aw Σ c ++ A) m1 a HV); [| unfold shad, SHB, fa, rb, kFaCap in *; lia].
    apply page_allowedb_app_r. apply (rv_aw_cov Hs a); [unfold shad, SHB, fa, rb, kFaCap in *; lia|].
    right. unfold shad, SHB, fa, rb in *. lia.
Qed.

End Rev.

Lemma dj_sub1 : forall (W : list ivl) lo hi lo' hi' a k, In (lo, hi) W -> lo <= lo' -> hi' <= hi ->
  disjoint_from W a k -> disjoint_from [(lo', hi')] a k.
Proof.
  induction W as [|[l h] W IH]; intros lo hi lo' hi' a k Hin L1 L2 D; [destruct Hin|].
  cbn [disjoint_from] in D. destruct D as [D1 D2].
  destruct Hin as [E|Hin].
  - inversion E; subst. cbn [disjoint_from]. split; [lia | exact I].
  - exact (IH lo hi lo' hi' a k Hin L1 L2 D2).
Qed.

Lemma outside_sub1 : forall (W : list ivl) lo hi lo' hi' x, In (lo, hi) W -> lo <= lo' -> hi' <= hi ->
  outside W x -> outside [(lo', hi')] x.
Proof.
  induction W as [|[l h] W IH]; intros lo hi lo' hi' x Hin L1 L2 D; [destruct Hin|].
  cbn [outside] in D. destruct D as [D1 D2].
  destruct Hin as [E|Hin].
  - inversion E; subst. cbn [outside]. split; [lia | exact I].
  - exact (IH lo hi lo' hi' x Hin L1 L2 D2).
Qed.

(* the reveal keeps mem_inv: a byte it changes was hidden, so it lies above the image segments and below 2^47 *)
Lemma rv_mem_inv : forall A A' mo (ms0 ms : machine_state), revealed A A' mo ms0 ms ->
  (forall a, HID A mo a = true -> ms_mem ms0 a = None /\ SEGTOP_A <= bv_unsigned a) ->
  (forall a, HID A' mo a = true -> ms_mem ms a = None) ->
  mem_inv asegs (ms_mem ms0) -> mem_inv asegs (ms_mem ms).
Proof.
  intros A A' mo ms0 ms (_ & Hkeep & _) HH0 HH1 MI a.
  destruct (HID A mo a) eqn:EA.
  - destruct (HID A' mo a) eqn:EA'.
    + unfold mem_ok_at. rewrite (HH1 a EA'). destruct (HH0 a EA) as (_ & HS).
      unfold seg_addr. rewrite (find_segment1_none_above asegs SEGTOP_A (bv_unsigned a) asegs_below HS). reflexivity.
    + destruct (HH0 a EA) as (_ & HS).
      assert (H47 : bv_unsigned a < 2 ^ 47).
      { unfold HID in EA'. apply orb_false_iff in EA' as [_ E]. apply Z.leb_gt in E. exact E. }
      unfold mem_ok_at, seg_addr, ro_addr.
      rewrite (find_segment1_none_above asegs SEGTOP_A (bv_unsigned a) asegs_below HS).
      destruct (ms_mem ms a); [|reflexivity]. cbn [negb andb]. apply Z.ltb_lt. unfold UTOP. lia.
  - pose proof (MI a) as MIa. unfold mem_ok_at in MIa |- *. rewrite (Hkeep a EA). exact MIa.
Qed.

(* ART without rt_wf (ARTc), moved across a step whose footprint W avoids every ART cell *)
Lemma ARTc_transport : forall (W : list ivl) (Σ : rtsA) (m m' : mem), rt_wf0 Σ -> ARTc Σ m -> munch W m m' ->
  wmono asegs m m' -> art_avoid W Σ -> ARTc Σ m'.
Proof.
  intros W Σ m m' HW0 (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11) MU WM
         (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & V9 & V10).
  pose proof HW0 as (_ & _ & _ & _ & _ & _ & _ & HD & _).
  apply ARTc_intro.
  - exact (consts_rep_transport W (lay Σ) m m' C1 MU WM V1).
  - intros c Hc. exact (reg_rep_transport W _ c _ m m' (C2 c Hc) MU WM (proj1 (V2 c Hc))).
  - intros c Hc. exact (pclass_rep_transport W _ c _ _ m m' (C3 c Hc) MU WM (proj2 (V2 c Hc))).
  - destruct C4 as (P1 & P2). split.
    + intros c i st Hc Hi. exact (pchunk_transport W _ c i st m m' (P1 c i st Hc Hi) MU WM (V3 c i st Hc Hi)).
    + intros k s Hk. exact (schunk_transport W k s m m' (P2 k s Hk) MU WM (V4 k s Hk)).
  - exact (sec_rep_transport W Σ m m' C5 MU WM V5).
  - exact (quar_rep_transport W Σ m m' C6 MU WM V6).
  - exact (dep_rep_transport W (lay Σ) (dep Σ) m m' C7 HD MU WM V7).
  - exact (fs_rep_transport W Σ m m' C8 MU WM V8).
  - exact (ia_rep_transport W Σ m m' C9 MU WM V9).
  - exact (shadow_rep_transport W (lay Σ) m m' C10 MU WM V10).
  - exact (vis_rep_wmono (rtA_allow Σ) m m' C11 WM).
Qed.

Section Avoid.
Variables (Σ : rtsA) (c usp : Z).
Hypothesis HW0 : rt_wf0 Σ.
Hypothesis Hc : 1 <= c <= 30.
Hypothesis Hsp : l_ACEIL (lay Σ) + 0x400 <= usp.
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation L := (lay Σ).
#[local] Notation r := (pr Σ c).
#[local] Notation W' := [(shad (rb (l_SB (lay Σ)) c + r_muser (pr Σ c)), shad (rb (l_SB (lay Σ)) c + 2 ^ 32))].
#[local] Notation WR := (W_R (l_T (lay Σ)) (l_SB (lay Σ)) c (ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) usp).

Lemma av_c31 : 1 <= c <= 31.
Proof using Hc. lia. Qed.

Lemma av_sub : forall a k, disjoint_from WR a k -> disjoint_from W' a k.
Proof using HW0 Hc.
  intros a k D.
  pose proof (rfw_reg Σ c av_c31 HW0) as RW. unfold reg_wf in RW.
  assert (U3 : ClassSize c * Z.of_nat (length (r_st r)) <= r_muser r) by tauto.
  apply (dj_sub1 WR (shad (rb SB c + ClassSize c * Z.of_nat (length (r_st r)))) (shad (rb SB c + 2 ^ 32))); [| | lia | exact D].
  - unfold W_R. right. right. right. left. reflexivity.
  - unfold shad. lia.
Qed.

Lemma av_hi : K_HIGH_SHADOW_lo <= shad (rb SB c + r_muser r) /\ shad (rb SB c + 2 ^ 32) <= K_HIGH_SHADOW_hi
  /\ shad (rb SB c + 2 ^ 32) <= l_PRB L.
Proof using HW0 Hc.
  pose proof (geo_of_wf0 Σ HW0) as HG.
  pose proof (rz_geo Σ c HG av_c31) as HGEO. decompose [and] HGEO. clear HGEO.
  pose proof (rfw_reg Σ c av_c31 HW0) as RW. unfold reg_wf in RW.
  assert (U0 : 0 <= r_muser r) by tauto.
  unfold K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi, shad, SHB, rb in *. lia.
Qed.

Lemma av_T : forall a n, l_T L <= a -> a + n <= l_T L + 4096 -> disjoint_from [] a n -> disjoint_from W' a n.
Proof using HW0 Hc.
  intros a n H1 H2 _.
  pose proof av_hi as (V1 & V2 & V3).
  pose proof HW0 as (HL & _). unfold layout_ok in HL.
  assert (GT : grant_ok L (l_T L) 4096) by tauto. unfold grant_ok in GT.
  cbn [disjoint_from]. split; [|exact I]. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
Qed.

Lemma av_art : art_avoid W' Σ.
Proof using HW0 Hc Hsp.
  pose proof (geo_of_wf0 Σ HW0) as HG.
  pose proof av_c31 as H31.
  assert (HIm : forall a n, 0x10000 <= a -> a + n <= SEGTOP_A -> disjoint_from [] a n -> disjoint_from W' a n)
    by (intros a n H1 H2 H3; exact (av_sub a n (rz_img Σ c usp HG H31 Hsp a n H1 H2 H3))).
  assert (HGr : forall i b gn a n, nth_error (startup_grants L) i = Some (b, gn) -> (i = 1 \/ i = 3 \/ i = 4 \/ i = 5)%nat ->
                 b <= a -> a + n <= b + gn -> disjoint_from W' a n)
    by (intros i b gn a n H1 H2 H3 H4; exact (av_sub a n (rz_grant Σ c usp HG H31 Hsp i b gn a n H1 H2 H3 H4))).
  assert (HG67 : forall i b gn a n, nth_error (startup_grants L) i = Some (b, gn) -> (i = 6 \/ i = 7)%nat ->
                 b <= a -> a + n <= b + gn -> disjoint_from W' a n)
    by (intros i b gn a n H1 H2 H3 H4; exact (av_sub a n (rz_grant67 Σ c usp HG H31 Hsp i b gn a n H1 H2 H3 H4))).
  assert (HRi : forall c' a n, 1 <= c' <= 31 -> ~ In c' [c] -> rinfo (RIS_of SB) c' <= a -> a + n <= rinfo (RIS_of SB) c' + 120 ->
                 disjoint_from W' a n)
    by (intros c' a n H1 H2 H3 H4; exact (av_sub a n (rz_ris Σ c usp HG H31 Hsp c' a n H1 H2 H3 H4))).
  assert (HFa : forall c' a n, 1 <= c' <= 31 -> ~ In c' [c] -> fa SB c' <= a -> a + n <= fa SB c' + kFaCap -> disjoint_from W' a n)
    by (intros c' a n H1 H2 H3 H4; exact (av_sub a n (rz_fa Σ c usp HG H31 Hsp c' a n H1 H2 H3 H4))).
  assert (HSl : forall c' i st a n, 1 <= c' <= 31 -> nth_error (r_st (pr Σ c')) i = Some st -> ~ In (c', i) [] ->
                 p_abeg SB c' i <= a -> a + n <= p_abeg SB c' i + ClassSize c' -> disjoint_from W' a n)
    by (intros c' i st a n H1 H2 H3 H4 H5; exact (av_sub a n (rz_slot Σ c usp HG H31 Hsp c' i st a n H1 H2 H3 H4 H5))).
  assert (HSs : forall c' i st a n, 1 <= c' <= 31 -> nth_error (r_st (pr Σ c')) i = Some st -> ~ In (c', i) [] ->
                 shad (p_abeg SB c' i) <= a -> a + n <= shad (p_abeg SB c' i + ClassSize c') -> disjoint_from W' a n)
    by (intros c' i st a n H1 H2 H3 H4 H5; exact (av_sub a n (rz_shad_slot Σ c usp HG H31 Hsp c' i st a n H1 H2 H3 H4 H5))).
  assert (HSr : forall c' a n, 1 <= c' <= 31 -> ~ In c' [c] -> shad (rb SB c' + ClassSize c' * Z.of_nat (length (r_st (pr Σ c')))) <= a ->
                 a + n <= shad (rb SB c' + 2 ^ 32) -> disjoint_from W' a n)
    by (intros c' a n H1 H2 H3 H4; exact (av_sub a n (rz_shad_reg Σ c usp HG H31 Hsp c' a n H1 H2 H3 H4))).
  assert (HSa : forall lo hi a n, 0 <= lo -> hi <= 2 ^ 47 -> (hi <= l_PRB L \/ l_PRB L + 0x2000011000 <= lo) ->
                 (forall k s, nth_error (sec Σ) k = Some s -> In k [] -> hi <= s_mb s \/ s_mb s + smsz (s_n s) <= lo) ->
                 shad lo <= a -> a + n <= shad hi -> disjoint_from W' a n)
    by (intros lo hi a n H1 H2 H3 H4 H5 H6; exact (av_sub a n (rz_shad_app Σ c usp HG H31 Hsp lo hi a n H1 H2 H3 H4 H5 H6))).
  assert (HSm : forall k s a n, nth_error (sec Σ) k = Some s -> ~ In k [] -> s_mb s <= a -> a + n <= s_mb s + smsz (s_n s) ->
                 disjoint_from W' a n)
    by (intros k s a n H1 H2 H3 H4; exact (av_sub a n (rz_secmap Σ c usp HG H31 Hsp k s a n H1 H2 H3 H4))).
  assert (FZ : forall (l : list (Z * Z)) (f : Z * Z -> Z), Forall (fun rr => disjoint_from [] (fst rr) (f rr)) l)
    by (intros l f; apply Forall_forall; intros; exact I).
  pose proof HW0 as (_ & _ & _ & _ & HQ & _). destruct HQ as (_ & _ & HQ3 & _).
  unfold art_avoid.
  split.
  { unfold consts_avoid. apply Forall_forall. intros rr Hr.
    destruct (consts_rngs_kind L rr Hr) as [Hl|[(H1 & H2)|[Er|(H1 & H2)]]].
    - assert (Hrng : 0x10000 <= fst rr /\ snd rr <= SEGTOP_A)
        by (unfold CONSTS_LITS in Hl; repeat (destruct Hl as [<-|Hl]; [cbn; unfold SEGTOP_A; lia|]); destruct Hl).
      apply HIm; [lia | lia | exact I].
    - apply av_T; [lia | lia | exact I].
    - rewrite Er. cbn [fst snd]. apply av_T; [lia | lia | exact I].
    - apply (HGr 3%nat (l_TCX L) 0x10000); [reflexivity | lia | lia | lia]. }
  split.
  { intros c' Hc'. split.
    - destruct (Z.eq_dec c' c) as [->|Hne].
      + pose proof (rfw_reg Σ c H31 HW0) as RW. unfold reg_wf in RW.
        assert (U3 : ClassSize c * Z.of_nat (length (r_st r)) <= r_muser r) by tauto.
        pose proof av_hi as (V1 & V2 & V3).
        pose proof (rz_geo Σ c HG H31) as HGEO. decompose [and] HGEO. clear HGEO.
        unfold reg_avoid. cbv zeta. cbn [disjoint_from].
        split; [split; [|exact I]|split; [split; [|exact I]| split; [|exact I]]].
        * right. unfold rinfo, RIS_of in *. lia.
        * right. unfold fa, rb in *. lia.
        * left. assert (0 <= (r_muser r - ClassSize c * Z.of_nat (length (r_st r))) / 8) by (apply Z.div_pos; lia).
          rewrite Z.max_r by lia. unfold shad. lia.
      + apply (kv_reg Σ W' [c] HG HRi HFa HSr c' Hc'). intros [E|[]]. congruence.
    - apply (kv_pclass Σ W' [] av_T c' Hc'). exact I. }
  split.
  { intros c' i st Hc' Hi. exact (kv_pchunk Σ W' [] HG HSl HSs c' i st Hc' Hi (fun H => H)). }
  split.
  { intros k s Hk. exact (kv_schunk Σ W' [] HG HSa HSm k s Hk (fun H => H)). }
  split.
  { exact (kv_sec Σ W' [] HG HIm HGr (FZ _ snd)). }
  split.
  { apply (kv_quar Σ W' [] [] [] HG HIm av_T HSl); [exact I | exact (FZ _ snd) | intros i _ H; exact H | exact HQ3]. }
  split.
  { exact (kv_dep Σ W' [] HIm (FZ _ snd) HG67). }
  split.
  { exact (kv_fs Σ W' [] [] [] HG HIm av_T HGr HSa (FZ _ snd) I). }
  split.
  { exact (kv_ia W' [] HIm (FZ _ snd)). }
  exact (kv_shadow Σ W' [] HG HSa).
Qed.

(* every client byte lies outside the refill walk footprint W_R *)
Lemma av_client : forall x, aclient (live Σ) (frames Σ) usp x -> outside WR x.
Proof using HW0 Hc Hsp.
  pose proof (geo_of_wf0 Σ HW0) as HG.
  pose proof av_c31 as H31.
  pose proof HW0 as (_ & _ & HLv & _). destruct HLv as (_ & _ & HLv & _).
  apply (kv_client Σ WR [] [] [] usp HG
           (fun a n H1 H2 H3 => rz_img Σ c usp HG H31 Hsp a n H1 H2 H3)
           (fun i b gn a n H1 H2 H3 H4 => rz_grant Σ c usp HG H31 Hsp i b gn a n H1 H2 H3 H4)
           (fun c' i st a n H1 H2 H3 H4 H5 => rz_slot Σ c usp HG H31 Hsp c' i st a n H1 H2 H3 H4 H5)
           (fun lo hi a n H1 H2 H3 H4 H5 H6 => rz_shad_app Σ c usp HG H31 Hsp lo hi a n H1 H2 H3 H4 H5 H6)
           (fun k s a n H1 H2 H3 H4 => rz_secmap Σ c usp HG H31 Hsp k s a n H1 H2 H3 H4)
           (fun a n H1 H2 => rz_stack Σ c usp HG H31 Hsp a n H1 H2)).
  - apply Forall_forall. intros. exact I.
  - intros p n Hin. destruct (HLv p n Hin) as [(c' & i & H1 & H2 & H3)|(s & Hs & H1 & H2 & H3)].
    + left. exists c', i. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. intros [].
    + right. destruct (In_nth_error _ _ Hs) as (k & Hk). exists k, s. split; [exact Hk|].
      split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. intros [].
Qed.

Lemma av_outside : forall x, outside WR x -> outside W' x.
Proof using HW0 Hc.
  intros x Hx.
  pose proof (rfw_reg Σ c av_c31 HW0) as RW. unfold reg_wf in RW.
  assert (U3 : ClassSize c * Z.of_nat (length (r_st r)) <= r_muser r) by tauto.
  apply (outside_sub1 WR (shad (rb SB c + ClassSize c * Z.of_nat (length (r_st r)))) (shad (rb SB c + 2 ^ 32))); [| | lia | exact Hx].
  - unfold W_R. right. right. right. left. reflexivity.
  - unfold shad. lia.
Qed.

End Avoid.
