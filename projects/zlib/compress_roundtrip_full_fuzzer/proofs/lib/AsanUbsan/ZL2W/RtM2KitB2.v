(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2KitB2.v from ZL2W/RtM2KitA2.v, stage md5                                  *)
(** * ZL2W.RtM2KitB2 — DRAFT r0 (g-residue,           ;       's ASan composition): the plain composition's cell,
      keep and effect kit (U_rt_plan_chain s1, RtM2Whole, RtM2RunEnd, RtM2Run) on the round-trip ASan image
      (RtImageB), the same statements and proofs with [psegs := RtImageB.rtb_psegs]; plus the shadow transport
      lemmas the ASan re-proofs use (zero shadow runs: sub-runs, addressability, across own writes and calls). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2CoreB
  AsanUbsan.ZL2W.RtM2KitB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM2Kit.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** Cells (U_rt_plan_chain s1) *)
Lemma rwc_app : forall m A cs1 cs2,
  rw_cells psegs m A (cs1 ++ cs2) <->
  rw_cells psegs m A cs1 /\ rw_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] WR].
    pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
    destruct WR as (HA & HN & HW).
    split; [split; [split; assumption|] | split; [split; assumption|]].
    + split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i)%Z with (A + (Z.of_nat (cells_size cs1) + i))%Z by lia. apply HW. lia.
  - intros [[[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)]].
    pose proof (cells_bytes_length cs1 W1) as L1.
    split; [split; [split; assumption|] |].
    + split; [exact B1|]. rewrite L1. exact B2.
    + split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
      * apply HW1. lia.
      * replace (A + i)%Z with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1)))%Z by lia. apply HW2. lia.
Qed.

Lemma roc_app : forall m A cs1 cs2,
  ro_cells psegs m A (cs1 ++ cs2) <->
  ro_cells psegs m A cs1 /\ ro_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold ro_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, bytes_at_app.
  split.
  - intros [[W1 W2] [B1 B2]]. rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros [[W1 B1] [W2 B2]]. rewrite (cells_bytes_length cs1 W1). tauto.
Qed.

Lemma rwc_eq : forall m A B cs, rw_cells psegs m A cs -> A = B -> rw_cells psegs m B cs.
Proof. intros; subst; assumption. Qed.

Lemma roc_eq : forall m A B cs, ro_cells psegs m A cs -> A = B -> ro_cells psegs m B cs.
Proof. intros; subst; assumption. Qed.

Lemma rwc_join : forall m A B cs1 cs2,
  rw_cells psegs m A cs1 -> rw_cells psegs m B cs2 -> B = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegs m A (cs1 ++ cs2).
Proof. intros; subst; apply rwc_app; tauto. Qed.

Lemma rwc_cut : forall m A n bs k j, rw_cells psegs m A [CB n bs] -> (k + j <= n)%nat ->
  rw_cells psegs m (A + Z.of_nat k) [CB j (firstn j (skipn k bs))].
Proof.
  intros m A n bs k j H Hkj.
  assert (L : length bs = n) by (destruct H as [[Hwf _] _]; cbn in Hwf; tauto).
  assert (E : rw_cells psegs m A
                ([CB k (firstn k bs)] ++ [CB j (firstn j (skipn k bs))] ++ [CB (n - k - j) (skipn (k + j) bs)])).
  { destruct H as [[Hwf Hb] Hw]. split; [split|].
    - cbn. rewrite !length_firstn, !length_skipn, L. repeat split; lia.
    - cbn [app cells_bytes cbytes]. rewrite app_nil_r. rewrite CB3_bytes by lia.
      cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. exact Hb.
    - cbn [app cells_size csize]. replace (k + (j + (n - k - j + 0)))%nat with n by lia.
      cbn [cells_size csize] in Hw. rewrite Nat.add_0_r in Hw. exact Hw. }
  apply rwc_app in E. destruct E as [_ E]. apply rwc_app in E. destruct E as [E _].
  cbn [cells_size csize] in E. rewrite Nat.add_0_r in E. exact E.
Qed.

(** ** Keeps (RtM2RunEnd, RtM2Run) *)
Lemma keeps_of_eq : forall V (m m' : mem), (forall x : word, ~ outside V (bv_unsigned x) -> m' x = m x) -> keeps psegs V m m'.
Proof. intros V m m' H x Hx. split; [exact (H x Hx)|]. unfold wview. rewrite (H x Hx). auto. Qed.

Lemma keeps_app : forall V1 V2 (m m' : mem), keeps psegs V1 m m' -> keeps psegs V2 m m' -> keeps psegs (V1 ++ V2) m m'.
Proof.
  intros V1 V2 m m' H1 H2 x Hx.
  destruct (RtM2Kit.outside_dec V1 (bv_unsigned x)) as [Ho1|Hn1]; [| exact (H1 x Hn1)].
  destruct (RtM2Kit.outside_dec V2 (bv_unsigned x)) as [Ho2|Hn2]; [| exact (H2 x Hn2)].
  exfalso. apply Hx. clear - Ho1 Ho2. induction V1 as [|[l h] V1 IH]; cbn in *; [exact Ho2|].
  destruct Ho1 as [A B]. split; [exact A| exact (IH B)].
Qed.

Lemma keeps_trans : forall V (m1 m2 m3 : mem), keeps psegs V m1 m2 -> keeps psegs V m2 m3 -> keeps psegs V m1 m3.
Proof.
  intros V m1 m2 m3 H1 H2 x Hx. destruct (H1 x Hx) as [E1 W1]. destruct (H2 x Hx) as [E2 W2].
  split; [congruence| auto].
Qed.

Lemma keeps_sub : forall V V' (m m' : mem), keeps psegs V m m' -> (forall a, ~ outside V' a -> ~ outside V a) ->
  keeps psegs V' m m'.
Proof. intros V V' m m' H HS x Hx. apply H, HS, Hx. Qed.

Lemma keeps_of_munch : forall W V m m', munch W m m' -> wmono psegs m m' -> apart_iv W V -> keeps psegs V m m'.
Proof.
  intros W V m m' MU WM HA x Hx.
  split; [apply MU; exact (RtM2Run.apart_outside W V _ HA Hx)| apply WM].
Qed.

(** ** The run's relation across the harness's own writes (RtM2Run) *)
Section CoreXport.
Context {St ptr : Type}.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (isown is)) m m' ->
  isr is m' S.

Lemma fp_of_app : forall (O1 O2 : list (ptr * Z)), fp_of addr (O1 ++ O2) = fp_of addr O1 ++ fp_of addr O2.
Proof. intros O1 O2. unfold fp_of. apply map_app. Qed.

Lemma rcellsA_xport : forall r m m' R PL W,
  rcellsA z addr r m R PL -> munch W m m' -> wmono psegs m m' ->
  apart_iv W ((R, R + RT_ES) :: fp_of addr (rown_c z dsown isown r)) -> rcellsA z addr r m' R PL.
Proof.
  intros r m m' R PL W (C0 & (n1 & o1 & a1 & p1 & q1 & C1) & (n2 & o2 & a2 & p2 & q2 & C2 & B2 & FB2 & LU2) & C3 & RG1
                        & RG2 & RG3 & WCB & WOB) MU WM HA.
  change ((R, R + RT_ES) :: fp_of addr (rown_c z dsown isown r))
    with ([(R, R + RT_ES)] ++ fp_of addr (rown_c z dsown isown r)) in HA.
  apply apart_iv_app in HA. destruct HA as [HR HO].
  unfold rown_c in HO. rewrite !fp_of_app in HO. apply apart_iv_app in HO. destruct HO as [_ HO].
  apply apart_iv_app in HO. destruct HO as [_ HO].
  change (fp_of addr [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)])
    with ([(addr (m_cbuf z r), addr (m_cbuf z r) + RT_PIECE_MAX)] ++ [(addr (m_obuf z r), addr (m_obuf z r) + RT_PIECE_MAX)]) in HO.
  apply apart_iv_app in HO. destruct HO as [HC _].
  assert (DJ : forall A n, R <= A -> A + n <= R + RT_ES -> disjoint_from W A n)
    by (intros A n H1 H2; eapply apart_iv_disjoint; [exact HR| exact H1| exact H2]).
  unfold RT_ES in DJ.
  split; [eapply rw_cells_transport; [exact C0| exact MU| exact WM| cbn [cells_size csize]; apply DJ; lia]|].
  split; [exists n1, o1, a1, p1, q1; eapply rw_cells_transport; [exact C1| exact MU| exact WM|];
          unfold zpub; cbn [cells_size csize]; apply DJ; lia|].
  split.
  { exists n2, o2, a2, p2, q2.
    split; [eapply rw_cells_transport; [exact C2| exact MU| exact WM|]; unfold zpub; cbn [cells_size csize]; apply DJ; lia|].
    split; [| split; [exact FB2| exact LU2]].
    destruct LU2 as [[E0 _]|[L2 U2]].
    - rewrite E0 in B2 |- *. destruct B2 as (B0 & B1 & _). split; [exact B0|]. split; [exact B1|].
      intros i Hi. cbn in Hi. lia.
    - eapply bytes_at_transport; [exact B2| exact MU|].
      unfold zbytes. rewrite length_map. eapply apart_iv_disjoint; [exact HC| exact L2|]. unfold rlen in U2. lia. }
  split; [eapply rw_cells_transport; [exact C3| exact MU| exact WM| cbn [cells_size csize]; apply DJ; lia]|].
  split; [exact RG1|]. split; [exact RG2|]. split; [exact RG3|].
  split; [exact (wr_at_transport psegs m m' _ _ WCB WM)| exact (wr_at_transport psegs m m' _ _ WOB WM)].
Qed.

(** r7 (          's RtM2Run.wr_at_keeps_r, mirrored): writability inside a kept interval survives the call *)
Lemma wr_at_keeps_rA : forall K (m m' : mem) a n lo hi, keeps psegs K m m' -> In (lo, hi) K -> lo <= a -> a + n <= hi ->
  wr_at psegs m a n -> wr_at psegs m' a n.
Proof.
  intros K m m' a n lo hi HK Hin H1 H2 (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
  intros i Hi. destruct (HK (wa (a + i))) as [_ HW]; [| apply HW; apply W2; exact Hi].
  rewrite wa_unsigned by lia. clear - Hin H1 H2 Hi. induction K as [|[l h] K IH]; [contradiction|].
  cbn [outside]. intros [Hn Ho]. destruct Hin as [E|Hin]; [injection E as -> ->; apply Hn; lia| exact (IH Hin Ho)].
Qed.

Lemma rcore_cA_xport : forall r s m m' R PL W,
  rcore_cA z addr dsr isr r s m R PL -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  apart_iv W ((R, R + RT_ES) :: fp_of addr (rown_c z dsown isown r)) ->
  rcore_cA z addr dsr isr r s m' R PL.
Proof using St ptr z addr dsr isr dsown isown DSR_K ISR_K.
  intros r s m m' R PL W (RC & DS & IS) MU WM MI HA.
  pose proof HA as HA0.
  change ((R, R + RT_ES) :: fp_of addr (rown_c z dsown isown r))
    with ([(R, R + RT_ES)] ++ fp_of addr (rown_c z dsown isown r)) in HA0.
  apply apart_iv_app in HA0. destruct HA0 as [HR HO].
  unfold rown_c in HO. rewrite !fp_of_app in HO. apply apart_iv_app in HO. destruct HO as [HD HO].
  apply apart_iv_app in HO. destruct HO as [HI _].
  unfold RT_ES in HR.
  split; [eapply rcellsA_xport; [exact RC| exact MU| exact WM| exact HA]|].
  split.
  - eapply DSR_K; [exact DS|]. eapply keeps_of_munch; [exact MU| exact WM|].
    unfold apart_iv in *. eapply Forall_impl; [| apply Forall_and; [exact HR| exact HD]].
    intros iv [H1 H2]. inversion H1 as [|? ? Hx _]; subst. cbn in Hx. constructor; [cbn; lia| exact H2].
  - eapply ISR_K; [exact IS|]. eapply keeps_of_munch; [exact MU| exact WM|].
    unfold apart_iv in *. eapply Forall_impl; [| apply Forall_and; [exact HR| exact HI]].
    intros iv [H1 H2]. inversion H1 as [|? ? Hx _]; subst. cbn in Hx. constructor; [cbn; lia| exact H2].
Qed.

End CoreXport.

(** ** The model's effects, and the frame's carry (RtM2Whole) *)
Section Eff.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.

Lemma implM_bind' : forall {A B} (m : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs m s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (mbind m f) s Q ms.
Proof. intros A B m f s Q ms H. eapply implM_bind; [exact H| intros a s' ms' H'; exact H']. Qed.

Lemma implM_ebind : forall {A B} (m : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs m s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (e_bind e m f) s Q ms.
Proof using St ptr e MON. intros A B m f s Q ms H. destruct MON as (EB & _). rewrite (EB _ _ m f). apply implM_bind'. exact H. Qed.

Lemma implM_eret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (e_ret e a) s Q ms.
Proof using St ptr e MON. intros A a s Q ms H. destruct MON as (_ & ER & _). rewrite ER. apply implM_ret. exact H. Qed.

Lemma implM_eabort : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (e_abort e) s Q ms.
Proof using St ptr e MON. intros A s Q ms. destruct MON as (_ & _ & _ & EA). rewrite EA. apply implM_unr. Qed.

Lemma implM_mchk : forall {B} r (k : @M St B) s Q ms,
  (r = 0 -> implM psegs k s Q ms) -> implM psegs (e_bind e (mchk e r RZ_OK RZ_OK RZ_OK) (fun _ => k)) s Q ms.
Proof using St ptr e MON.
  intros B r k s Q ms H. apply implM_ebind. unfold mchk, RZ_OK.
  destruct (Z.eqb_spec r 0) as [->|NE]; cbn [orb].
  - apply implM_eret. apply evt_done. apply H. reflexivity.
  - apply implM_eabort.
Qed.

Lemma carry : forall c s s' m m' (fp : word) X A cs,
  frame c s s' m m' fp X -> rw_cells psegs m A cs -> bv_unsigned fp <= A ->
  disjoint_from X A (Z.of_nat (cells_size cs)) -> rw_cells psegs m' A cs.
Proof using St ptr Cl addr env frame client LAWS.
  intros c s s' m m' fp X A cs F H HA D. apply (rw_cells_agree psegs m m' A cs H).
  intros x Hx. eapply agree_call; [exact LAWS| exact F| lia| eapply disjoint_outside; [exact D| exact Hx]].
Qed.

(** r3: the run and the plan may lie in a fake frame below lo (UB_rt_entry_plan 1f), where only the client law
    keeps them across a call ([GzEnvLaws.law_client_keep]); [carry_cl] carries cells of a client block, and
    [agree_outK] is RtM2RunInit.agree_out over a kept region [K] (above the callee's sp, or in the run or the plan) *)
Lemma carry_cl : forall c s s' m m' (fp : word) X a n A cs,
  law_client_keep frame client -> frame c s s' m m' fp X -> client c s fp a n -> rw_cells psegs m A cs ->
  a <= A -> A + Z.of_nat (cells_size cs) <= a + n ->
  disjoint_from X A (Z.of_nat (cells_size cs)) -> rw_cells psegs m' A cs.
Proof.
  intros c s s' m m' fp X a n A cs CK F CL H H1 H2 D. apply (rw_cells_agree psegs m m' A cs H).
  intros x Hx. eapply CK; [exact F| exact CL| lia| eapply disjoint_outside; [exact D| exact Hx]].
Qed.

Definition kreg (A R PL x : Z) : Prop := A <= x \/ R <= x < R + 320 \/ PL <= x < PL + 432.

Definition agree_outK (W : list (Z * Z)) (K : Z -> Prop) (m m' : mem) : Prop :=
  forall x : word, K (bv_unsigned x) -> outside W (bv_unsigned x) -> m' x = m x.

Lemma ao_carryK : forall W K m m' B cs, agree_outK W K m m' -> rw_cells psegs m B cs ->
  (forall x, B <= x < B + Z.of_nat (cells_size cs) -> K x) ->
  disjoint_from W B (Z.of_nat (cells_size cs)) -> rw_cells psegs m' B cs.
Proof.
  intros W K m m' B cs AO H HK D. apply (rw_cells_agree psegs m m' B cs H).
  intros x Hx. apply AO; [apply HK; lia| eapply disjoint_outside; [exact D| exact Hx]].
Qed.

Lemma outside_app_invK : forall (W1 W2 : list (Z * Z)) x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x H; cbn in *; [split; [exact I| exact H]|].
  destruct H as [H1 H2]. destruct (IH W2 x H2) as [A B]. split; [split; [exact H1| exact A]| exact B].
Qed.

Lemma ao_munchK : forall W K (m m' : mem), munch W m m' -> agree_outK W K m m'.
Proof. intros W K m m' MU x _ Hx. exact (MU x Hx). Qed.

Lemma ao_transK : forall W1 W2 K m1 m2 m3, agree_outK W1 K m1 m2 -> agree_outK W2 K m2 m3 ->
  agree_outK (W1 ++ W2) K m1 m3.
Proof.
  intros W1 W2 K m1 m2 m3 H1 H2 x HA Ho. destruct (outside_app_invK W1 W2 _ Ho) as [O1 O2].
  rewrite (H2 x HA O2). exact (H1 x HA O1).
Qed.

Lemma ao_frameK : forall c s s' m m' (fp : word) X R PL,
  law_client_keep frame client -> frame c s s' m m' fp X -> client c s fp R 320 -> client c s fp PL 432 ->
  agree_outK X (kreg (bv_unsigned fp) R PL) m m'.
Proof using St ptr Cl addr env frame client LAWS.
  intros c s s' m m' fp X R PL CK F CR CP x HK Ho. destruct HK as [H|[H|H]].
  - eapply agree_call; [exact LAWS| exact F| exact H| exact Ho].
  - eapply CK; [exact F| exact CR| exact H| exact Ho].
  - eapply CK; [exact F| exact CP| exact H| exact Ho].
Qed.

(** *** Shadow runs *)
(** a sub-run of a zero shadow run *)
Lemma zshR_sub : forall (m : mem) A (k i j : nat), A mod 8 = 0 -> 0 <= A -> zshR psegs m A k -> (i + j <= k)%nat ->
  zshR psegs m (A + 8 * Z.of_nat i) j.
Proof.
  intros m A k i j HA HA0 H Hij. unfold zshR in *.
  rewrite (shad_aligned_add A (8 * Z.of_nat i) HA ltac:(lia)).
  replace (8 * Z.of_nat i / 8) with (Z.of_nat i) by (rewrite (Z.mul_comm 8 (Z.of_nat i)), Z.div_mul; lia).
  replace k with (i + (j + (k - i - j)))%nat in H by lia.
  rewrite !repeat_app in H. apply bytes_at_app in H. destruct H as [_ H]. rewrite repeat_length in H.
  apply bytes_at_app in H. exact (proj1 H).
Qed.

(** a zero shadow run makes its bytes addressable *)
Lemma acc_of_zshR : forall (m : mem) A (k : nat) a n, A mod 8 = 0 -> 0 <= A -> zshR psegs m A k ->
  A <= a -> a + n <= A + 8 * Z.of_nat k -> acc psegs m a n.
Proof.
  intros m A k a n HA HA0 H H1 H2. eapply acc_sub; [| exact H1| exact H2]. apply acc_zero_run; assumption.
Qed.

(** a zero shadow run survives a write that leaves its shadow bytes alone *)
Lemma zshR_munch : forall W (m m' : mem) A k, zshR psegs m A k -> munch W m m' ->
  disjoint_from W (shad A) (Z.of_nat k) -> zshR psegs m' A k.
Proof.
  intros W m m' A k H MU D. unfold zshR in *.
  apply (bytes_at_transport psegs W m m' (shad A) (repeat z8 k)); [exact H| exact MU| rewrite repeat_length; exact D].
Qed.

(** a zero shadow run of client memory survives a call that keeps the block's shadow (r3: RtM2ShB.sha_keep) *)
Lemma zshR_keep : forall (m m' : mem) A k a n,
  (forall x, a <= x < a + n -> m' (wa (shad x)) = m (wa (shad x))) -> A mod 8 = 0 ->
  a <= A -> A + 8 * Z.of_nat k <= a + n -> zshR psegs m A k -> zshR psegs m' A k.
Proof.
  intros m m' A k a n LF HA H1 H2 H. unfold zshR in *.
  eapply bytes_at_agree; [exact H|]. rewrite repeat_length. intros x Hx.
  set (y := A + 8 * (bv_unsigned x - shad A)).
  assert (E : shad y = bv_unsigned x) by (unfold y, shad in *; rewrite (Z.mul_comm 8), Z.div_add by lia; lia).
  rewrite <- (Z_to_bv_bv_unsigned x). rewrite <- E.
  exact (LF y ltac:(unfold y; lia)).
Qed.

End Eff.
