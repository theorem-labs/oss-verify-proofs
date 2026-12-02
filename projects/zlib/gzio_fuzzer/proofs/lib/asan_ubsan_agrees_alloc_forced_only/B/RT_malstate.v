(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_malstate.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 39 of its 206 lines of code are new or changed and 245 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/RT_malstate.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_depot_defs R_fs_defs RT_state RT_rep RT_facts0 RT_sep RT_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition upd_reg (r : regst) (i : nat) (st : ckst) : regst := mkReg (r_muser r) (r_mfa r) (upd (r_st r) i st) (r_fl r).

Definition mal_hit (Σ : rtsA) (c n : Z) (D' : depot) (kc : Z) : rtsA :=
  let i := Z.to_nat (last (ca Σ c) 0) in
  mkRtsA (lay Σ) (fun c' => if c' =? c then upd_reg (pr Σ c) i (CkAlloc n) else pr Σ c')
    (fun c' => if c' =? c then removelast (ca Σ c) else ca Σ c') (ca_init Σ) (sec Σ) (sec_nres Σ) (aw Σ) (ql Σ) (qg Σ) D'
    (fs0 Σ) (fs2 Σ) (fs4 Σ) (ia_init Σ) (credit Σ - kc) ((p_ubeg (l_SB (lay Σ)) c i n, n) :: live Σ) (frames Σ).

Lemma nth_error_upd_ck : forall (l : list ckst) i j x, nth_error (upd l i x) j = if Nat.eqb i j then (if Nat.ltb j (length l) then Some x else None) else nth_error l j.
Proof.
  intros l i j x. destruct (Nat.eqb_spec i j) as [->|Hne].
  - destruct (Nat.ltb_spec j (length l)) as [L|L]; [apply nth_error_upd_same; exact L|]. apply nth_error_None. rewrite upd_length. lia.
  - apply nth_error_upd_other. exact Hne.
Qed.

Lemma removelast_incl : forall {X} (l : list X) x, In x (removelast l) -> In x l.
Proof.
  intros X l. induction l as [|y l IH]; intros x H; [exact H|]. destruct l as [|z l]; [destruct H|].
  cbn [removelast] in H. destruct H as [<-|H]; [left; reflexivity | right; exact (IH x H)].
Qed.

Lemma app_removelast_last : forall {X} (l : list X) d, l <> [] -> l = removelast l ++ [last l d].
Proof. intros X l d H. apply app_removelast_last. exact H. Qed.

Lemma nodup_last_not_removelast : forall (l : list Z) d, List.NoDup l -> l <> [] -> ~ In (last l d) (removelast l).
Proof.
  intros l d Hnd Hne Hin. rewrite (app_removelast_last l d Hne) in Hnd. apply List.NoDup_remove_2 in Hnd. rewrite app_nil_r in Hnd.
  exact (Hnd Hin).
Qed.

Lemma sum_cls_ext : forall f g k, (forall j, (j <= k)%nat -> f (Z.of_nat j) = g (Z.of_nat j)) -> sum_cls f k = sum_cls g k.
Proof. intros f g k H. induction k as [|k IH]; [reflexivity|]. cbn [sum_cls]. rewrite H by lia. rewrite IH by (intros j Hj; apply H; lia). reflexivity. Qed.

Lemma dep_inv_bounds : forall D, dep_inv D -> d_n D <= 337 /\ d_tot D <= 2022.
Proof.
  intros D (Hnd & Hin & H1 & H2).
  assert (Hl : (length (d_hs D) <= length (hash_of (d_hs D) 1 :: map depot_hash T_MAIN))%nat).
  { apply List.NoDup_incl_length; [exact Hnd|]. intros h Hh. destruct (Hin h Hh) as [->|X]; [left; reflexivity | right; exact X]. }
  cbn [length] in Hl. rewrite length_map in Hl. change (length T_MAIN) with 336%nat in Hl. unfold d_n in *. lia.
Qed.

Lemma mal_hit_eager : forall Σ c n D' kc, rt_eager (mal_hit Σ c n D' kc) = rt_eager Σ.
Proof.
  intros Σ c n D' kc. unfold rt_eager, mal_hit. cbn [pr sec sec_nres]. f_equal. f_equal. apply sum_cls_ext. intros k _. cbv beta.
  destruct (Z.eqb_spec (Z.of_nat k) c) as [Ek|Ek]; [rewrite Ek; reflexivity | reflexivity].
Qed.

Lemma mal_hit_pot : forall Σ c n D' kc, rt_pot (mal_hit Σ c n D' kc) = rt_pot Σ + MCOST_PRIM.
Proof.
  intros Σ c n D' kc.
  assert (E : sum_cls (fun c0 => r_muser (pr (mal_hit Σ c n D' kc) c0) + famax (pr (mal_hit Σ c n D' kc) c0)) 31
              = sum_cls (fun c0 => r_muser (pr Σ c0) + famax (pr Σ c0)) 31).
  { apply scl_ext. intros c0 _. cbv beta. unfold mal_hit. cbn [pr].
    destruct (Z.eqb_spec c0 c) as [->|_]; [|reflexivity].
    unfold upd_reg, famax. cbn [r_muser r_st]. rewrite upd_length. reflexivity. }
  unfold rt_pot, secsum. rewrite E. unfold mal_hit. cbn [sec sec_nres live length]. rewrite Nat2Z.inj_succ. unfold Z.succ. ring.
Qed.

Section Hit.
Variables (Σ : rtsA) (m : mem) (c n : Z) (D' : depot) (kc : Z).
Hypothesis HA : ART_A Σ m.
Hypothesis Hc : 1 <= c <= 31.
Hypothesis Hne : ca Σ c <> [].
Hypothesis Hn : 1 <= n.
Hypothesis Hfit : rz_size n + n <= ClassSize c.
Hypothesis Hcls : c = ClassID (needed n).
Hypothesis Hlive : Z.of_nat (length (live Σ)) < LIVE_MAX.
Hypothesis Hcr : MEMK * MCOST_PRIM <= kc <= credit Σ.
Hypothesis HDok : depot_ok D' (l_DNB (lay Σ)) (l_SSB (lay Σ)) (l_ACEIL (lay Σ)).
Hypothesis HDinv : dep_inv D'.
#[local] Notation L := (lay Σ).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation i := (Z.to_nat (last (ca Σ c) 0)).

Lemma hit_entry : 0 <= last (ca Σ c) 0 < Z.of_nat (length (r_st (pr Σ c))) /\ nth_error (r_st (pr Σ c)) i = Some CkIdle
  /\ ~ In (last (ca Σ c) 0) (r_fl (pr Σ c)) /\ ~ In (last (ca Σ c) 0) (removelast (ca Σ c)).
Proof.
  pose proof (ART_wf Σ m HA) as (_ & HR & _). destruct HR as (_ & _ & HC & _). destruct (HC c Hc) as (_ & Hnd & Hall).
  assert (Hin : In (last (ca Σ c) 0) (ca Σ c)) by (rewrite (app_removelast_last (ca Σ c) 0 Hne) at 2; apply in_or_app; right; left; reflexivity).
  destruct (proj1 (Forall_forall _ _) Hall _ Hin) as (H1 & H2). split; [exact H1|]. split; [exact H2|].
  apply NoDup_ListNoDup in Hnd. split.
  - intros Hf. rewrite (app_removelast_last (ca Σ c) 0 Hne) in Hnd. rewrite <- app_assoc in Hnd. cbn [app] in Hnd.
    apply List.NoDup_remove_2 in Hnd. apply Hnd. apply in_or_app. right. exact Hf.
  - apply nodup_last_not_removelast; [|exact Hne]. apply (List.NoDup_app_remove_r _ _ Hnd).
Qed.

Lemma hit_reg_wf : reg_wf c (upd_reg (pr Σ c) i (CkAlloc n)).
Proof.
  pose proof (ART_wf Σ m HA) as (_ & HR & _). destruct HR as (HR & _). pose proof (HR c Hc) as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11).
  destruct hit_entry as (E1 & E2 & E3 & _).
  unfold upd_reg, reg_wf. cbn [r_muser r_mfa r_st r_fl]. rewrite upd_length.
  split; [exact W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|]. split; [exact W5|]. split; [exact W6|].
  split; [exact W7|]. split; [exact W8|]. split.
  - apply Forall_forall. intros j Hj. destruct (proj1 (Forall_forall _ _) W9 j Hj) as (J1 & J2). split; [exact J1|].
    rewrite nth_error_upd_ck. destruct (Nat.eqb_spec i (Z.to_nat j)) as [E|E]; [|exact J2].
    exfalso. apply E3. assert (last (ca Σ c) 0 = j) by (apply Z2Nat.inj; lia). subst j. exact Hj.
  - split; [|exact W11]. apply Forall_forall. intros st Hst. apply (In_nth_error _ _) in Hst as (k & Hk). rewrite nth_error_upd_ck in Hk.
    destruct (Nat.eqb_spec i k) as [E|E].
    + destruct (Nat.ltb_spec k (length (r_st (pr Σ c)))); [injection Hk as <-; refine (conj _ (conj _ Hcls)); lia | discriminate].
    + exact (proj1 (Forall_forall _ _) W10 st (nth_error_In _ _ Hk)).
Qed.

Lemma hit_nth_cases : forall c' i' st, nth_error (r_st (pr (mal_hit Σ c n D' kc) c')) i' = Some st ->
  (c' = c /\ i' = i /\ st = CkAlloc n) \/ (nth_error (r_st (pr Σ c')) i' = Some st /\ (c' <> c \/ i' <> i)).
Proof.
  intros c' i' st H. unfold mal_hit in H. cbn [pr] in H. destruct (Z.eqb_spec c' c) as [->|Hcc].
  - unfold upd_reg in H. cbn [r_st] in H. rewrite nth_error_upd_ck in H. destruct (Nat.eqb_spec i i') as [<-|Hii].
    + destruct (Nat.ltb_spec i (length (r_st (pr Σ c)))); [injection H as <-; left; tauto | discriminate].
    + right. split; [exact H | right; intros E; apply Hii; symmetry; exact E].
  - right. split; [exact H | left; exact Hcc].
Qed.

Lemma hit_nth_keep : forall c' i' st, nth_error (r_st (pr Σ c')) i' = Some st -> st <> CkIdle ->
  nth_error (r_st (pr (mal_hit Σ c n D' kc) c')) i' = Some st.
Proof.
  intros c' i' st H Hst. destruct hit_entry as (_ & E2 & _). unfold mal_hit. cbn [pr]. destruct (Z.eqb_spec c' c) as [->|Hcc]; [|exact H].
  unfold upd_reg. cbn [r_st]. rewrite nth_error_upd_ck. destruct (Nat.eqb_spec i i') as [<-|Hii]; [|exact H].
  rewrite E2 in H. injection H as <-. exfalso. exact (Hst eq_refl).
Qed.

Lemma hit_qent_ok : forall e, qent_ok Σ e -> qent_ok (mal_hit Σ c n D' kc) e.
Proof.
  intros e [(c' & i' & Hc' & Hq & He)|X]; [left | right; exact X].
  exists c', i'. split; [exact Hc'|]. split; [|exact He]. apply hit_nth_keep; [exact Hq | discriminate].
Qed.

Theorem mal_hit_wf : rt_wf (mal_hit Σ c n D' kc).
Proof using HA Hc Hne Hn Hfit Hcls Hlive Hcr HDok HDinv.
  pose proof (ART_wf Σ m HA) as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12).
  destruct hit_entry as (E1 & E2 & E3 & E4). pose proof (dep_inv_bounds D' HDinv) as (B1 & B2).
  assert (Hk0 : 0 <= kc) by (unfold MEMK, MCOST_PRIM in Hcr; lia).
  assert (HB : budget_wf (mal_hit Σ c n D' kc)).
  { destruct W7 as (G1 & G2 & G3 & G4).
    pose proof (mal_hit_pot Σ c n D' kc) as EP.
    unfold budget_wf. split; [cbn [credit mal_hit]; lia|]. split; [exact G2|]. split.
    - unfold pot_ok in *. change (aw (mal_hit Σ c n D' kc)) with (aw Σ). change (credit (mal_hit Σ c n D' kc)) with (credit Σ - kc).
      rewrite EP. unfold MEMK, MCOST_PRIM in *. lia.
    - apply (fa_ok_ext Σ); [|exact G4]. intros c' Hc'. unfold mal_hit. cbn [pr]. destruct (Z.eqb_spec c' c) as [->|Hcc].
      + unfold upd_reg. cbn [r_mfa r_st]. rewrite upd_length. split; [apply Z.le_refl | reflexivity].
      + split; [apply Z.le_refl | reflexivity]. }
  unfold rt_wf, mal_hit. cbn [lay pr ca ca_init sec sec_nres aw ql qg dep fs0 fs2 fs4 ia_init credit live frames].
  split; [exact W1|]. split.
  { (* primary: the slot's chunk is CkAlloc n, the cache loses its last index *)
    unfold regs_wf. cbn [pr ca ca_init]. destruct W2 as (R1 & R2 & R3 & R4 & R5 & R6). split; [intros c' Hc'; destruct (Z.eqb_spec c' c) as [->|Hcc]; [exact hit_reg_wf | exact (R1 c' Hc')]|].
    split; [intros c' Hc'; destruct (Z.eqb_spec c' c) as [->|Hcc]; [lia | exact (R2 c' Hc')]|].
    split; [|split; [intros Hi c'; destruct (Z.eqb_spec c' c) as [->|Hcc]; [rewrite (R4 Hi c); reflexivity | exact (R4 Hi c')]|split]].
    3:{ intros Hf. exfalso. apply Hne. exact (R4 Hf c). }
    2:{ intros c' i' Hc' Hi'. destruct (Z.eqb_spec c' c) as [->|Hcc].
      - unfold upd_reg in Hi'. cbn [r_st r_fl] in Hi' |- *. rewrite nth_error_upd_ck in Hi'. destruct (Nat.eqb_spec i i') as [<-|Hii].
        + destruct (Nat.ltb_spec i (length (r_st (pr Σ c)))); discriminate.
        + pose proof (R5 c i' Hc Hi') as X. rewrite (app_removelast_last (ca Σ c) 0 Hne) in X. rewrite <- app_assoc in X.
          apply in_app_or in X as [X|X]; [apply in_or_app; left; exact X|]. cbn [app In] in X. destruct X as [X|X]; [|apply in_or_app; right; exact X].
          exfalso. apply Hii. rewrite X. apply Nat2Z.id.
      - exact (R5 c' i' Hc' Hi'). }
    intros c' Hc'. destruct (Z.eqb_spec c' c) as [->|Hcc]; [|exact (R3 c' Hc')].
    destruct (R3 c Hc) as (C1 & C2 & C3). unfold upd_reg. cbn [r_st r_fl]. rewrite upd_length.
    assert (Hlr : length (ca Σ c) = (length (removelast (ca Σ c)) + 1)%nat) by (rewrite (app_removelast_last (ca Σ c) 0 Hne) at 1; rewrite length_app; reflexivity).
    split; [lia|]. split.
    - apply NoDup_ListNoDup in C2. apply NoDup_ListNoDup. rewrite (app_removelast_last (ca Σ c) 0 Hne) in C2.
      rewrite <- app_assoc in C2. cbn [app] in C2. apply List.NoDup_remove_1 in C2. exact C2.
    - apply Forall_forall. intros j Hj. destruct (proj1 (Forall_forall _ _) C3 j (removelast_incl _ _ Hj)) as (J1 & J2).
      split; [exact J1|]. rewrite nth_error_upd_ck. destruct (Nat.eqb_spec i (Z.to_nat j)) as [E|E]; [|exact J2].
      exfalso. apply E4. assert (last (ca Σ c) 0 = j) by (apply Z2Nat.inj; lia). subst j. exact Hj. }
  split.
  { (* live: the new chunk's user begin heads the list *)
    unfold live_wf. cbn [pr live lay sec]. destruct W3 as (V1 & V2 & V3 & V4 & V5). split; [cbn [length]; lia|]. split.
    - apply NoDup_ListNoDup. apply NoDup_ListNoDup in V2. cbn [map fst]. constructor; [|exact V2].
      intros Hin. apply in_map_iff in Hin as ([p' n'] & Hp' & Hin). cbn [fst] in Hp'.
      destruct (geo_live Σ m HA p' n' Hin) as [(c' & i' & Hc' & Hn' & Ep & X1 & X2 & X3 & X4 & X5)|(s & Hs & _ & Hn' & Ep & X1 & X5)].
      + destruct (Z.eq_dec c' c) as [->|Hcc]; [destruct (Nat.eq_dec i' i) as [->|Hii]|].
        * rewrite E2 in Hn'. discriminate.
        * destruct (slot_apart Σ m HA c i c i' _ _ Hc Hc' E2 Hn' (or_intror (fun E => Hii (eq_sym E)))) as [Y|Y];
            unfold p_ubeg in *; pose proof (rz_facts n) as (_ & R); lia.
        * destruct (slot_apart Σ m HA c i c' i' _ _ Hc Hc' E2 Hn' (or_introl (fun E => Hcc (eq_sym E)))) as [Y|Y];
            unfold p_ubeg in *; pose proof (rz_facts n) as (_ & R); lia.
      + pose proof (geo_wf Σ m HA) as (_ & _ & _ & HS & _). destruct HS as (_ & _ & _ & HSF & _).
        pose proof (proj1 (Forall_forall _ _) HSF s Hs) as (_ & _ & Ha & _).
        pose proof (slot_geo Σ m HA c i _ Hc E2) as (S1 & S2 & S3 & _). pose proof (geo_prb Σ m HA) as (P1 & P2 & _).
        unfold apart, s_ubeg, p_ubeg, rb, kUserCap in *. pose proof (rz_facts n) as (_ & R). rewrite <- Hn' in X1.
        assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
    - split; [|split; [|intros s Hs Hq; right; exact (V5 s Hs Hq)]].
      + intros p' n' [E|Hin].
        * injection E as <- <-. left. exists c, i. split; [exact Hc|]. split; [|reflexivity]. rewrite Z.eqb_refl. unfold upd_reg. cbn [r_st].
          rewrite nth_error_upd_ck, Nat.eqb_refl. destruct (Nat.ltb_spec i (length (r_st (pr Σ c)))); [reflexivity | lia].
        * destruct (V3 p' n' Hin) as [(c' & i' & Hc' & Hn' & Ep)|X]; [left|right; exact X]. exists c', i'. split; [exact Hc'|]. split; [|exact Ep].
          destruct (Z.eqb_spec c' c) as [->|Hcc]; [|exact Hn']. unfold upd_reg. cbn [r_st]. rewrite nth_error_upd_ck.
          destruct (Nat.eqb_spec i i') as [<-|Hii]; [rewrite E2 in Hn'; discriminate | exact Hn'].
      + intros c' i' n' Hc' Hn'. destruct (Z.eqb_spec c' c) as [->|Hcc].
        * unfold upd_reg in Hn'. cbn [r_st] in Hn'. rewrite nth_error_upd_ck in Hn'. destruct (Nat.eqb_spec i i') as [<-|Hii].
          -- destruct (Nat.ltb_spec i (length (r_st (pr Σ c)))); [|discriminate]. injection Hn' as <-. left. reflexivity.
          -- right. exact (V4 c i' n' Hc' Hn').
        * right. exact (V4 c' i' n' Hc' Hn'). }
  split; [exact W4|]. split.
  { (* quarantine: no batch is the new chunk, every entry keeps its chunk *)
    unfold quar_wf. cbn [ql qg pr lay]. destruct W5 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8). split; [exact Q1|]. split; [exact Q2|].
    split.
    { apply Forall_forall. intros b Hb. destruct (proj1 (Forall_forall _ _) Q3 b Hb) as (i' & Hi' & Eb). exists i'. split; [|exact Eb].
      destruct (Z.eqb_spec 24 c) as [Ec|Hcc]; [|exact Hi']. rewrite Ec in Hi'. unfold upd_reg. cbn [r_st]. rewrite nth_error_upd_ck.
      destruct (Nat.eqb_spec i i') as [Ei|Hii]; [rewrite <- Ei, E2 in Hi'; discriminate | exact Hi']. }
    split; [exact Q4|]. split; [exact Q5|].
    split; [apply Forall_forall; intros e He; exact (hit_qent_ok e (proj1 (Forall_forall _ _) Q6 e He))|]. split; [exact Q7|].
    intros c' i' Hc' Hb. destruct (hit_nth_cases c' i' CkBatch Hb) as [(_ & _ & X)|(X & _)]; [discriminate X | exact (Q8 c' i' Hc' X)]. }
  split.
  { (* fake stack: unchanged; the hint bound only grows with the spent credit *)
    destruct W6 as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|]. split; [exact F6|].
    split; [exact F7|]. intros k Hk. pose proof (F8 k Hk) as X.
    destruct Hk as [ -> | [ -> | -> ] ]; cbn [fs_of fs0 fs2 fs4 credit] in X |- *; lia. }
  split; [exact HB|].
  split; [exact HDok|]. split; [lia|]. split; [lia|]. split; [exact HDinv|].
  destruct W12 as (K1 & K2). split; [|exact K2].
  intros c' i' n' Hc' Hq. destruct (hit_nth_cases c' i' (CkQuar n') Hq) as [(_ & _ & X)|(X & _)]; [discriminate X | exact (K1 c' i' n' Hc' X)].
Qed.

End Hit.
